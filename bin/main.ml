type game_outcome = 
  | Win
  | Loss
  | Draw
  | Heuristic of float

let flatten game_outcome = 
  match game_outcome with 
  | Win -> 1.0
  | Loss -> -1.0
  | Draw -> 0.0
  | Heuristic value -> value

let wrap raw_game_outcome =
  if raw_game_outcome >= 1.0 then
    Win
  else if raw_game_outcome <= -1.0 then
    Loss
  else 
    Heuristic raw_game_outcome

let is_game_over game_outcome = 
  match game_outcome with
  | Heuristic _ -> false
  | _ -> true

module type Game = sig
  type state
  val eval_winner : state -> game_outcome
  val child_states : state -> state list
  val equals : state -> state -> bool
end

module type MiniMax = sig
  type state 
  type state_tree
  val tree_of_state : state -> state_tree
  val state_of_tree : state_tree -> state
  val child_states : state_tree -> state_tree list option

  val recalc_scores : state_tree -> unit
  val eval_all : state_tree -> unit
  val eval_to_depth : int -> state_tree -> unit
  val get_score : state_tree -> game_outcome
  val ideal_child : state_tree -> state_tree option
  val get_child : state_tree -> state -> state_tree option
end

module AutoMiniMax(State: Game) : MiniMax with type state = State.state = struct
  type state = State.state
  type state_tree = {
    state : state;
    mutable score : game_outcome;
    mutable children : state_tree list option;
  }

  let tree_of_state state = { state = state ; score = State.eval_winner state ; children = None }
  let state_of_tree tree = tree.state
  let child_states tree = tree.children

  let rec recalc_scores tree =
    tree.score <- match tree.children with
    | Some [] | None -> tree.score;
    | Some (x :: suffix) -> 
      List.iter recalc_scores (x :: suffix);
      wrap ( -. (List.fold_left (fun min -> fun contender -> 
        if min <= flatten contender.score then
          min
        else
          flatten contender.score
      ) (flatten x.score) suffix))

  let rec eval_all tree = 
    if Option.is_none tree.children then 
      tree.children <- Some (List.map (tree_of_state) (State.child_states tree.state));
    List.iter (fun child -> eval_all child) (Option.get tree.children)

  let rec eval_to_depth depth tree = 
    if Option.is_none tree.children then 
      tree.children <- Some (List.map (tree_of_state) (State.child_states tree.state));
    if depth > 0 then List.iter (fun child -> eval_to_depth (depth -1) child) (Option.get tree.children)

  let get_score tree = tree.score

  let ideal_child tree = 
    match tree.children with 
    | None -> None
    | Some [] -> None
    | Some (x :: suffix) -> 
      Some (List.fold_left (fun old_min -> fun contender -> 
        if old_min.score >= contender.score then
          old_min
        else
          contender
      ) x suffix)

  let get_child tree state = 
    match tree.children with 
    | None -> None
    | Some children -> 
      List.fold_left (fun accum -> fun child -> 
        match accum with
        | Some _ -> accum
        | None -> 
          if State.equals state (state_of_tree child) then
            Some child
          else 
            None
      ) None children
end

type cell = 
  | Empty
  | X
  | O

let line cell1 cell2 cell3 = 
  match (cell1, cell2, cell3) with
  | (X, X, X) -> X
  | (O, O, O) -> O
  | _ -> Empty

let merge_line line1 line2 =
  match (line1, line2) with
  | (X, O) | (O, X) -> failwith "conflicting lines"
  | (Empty, line) | (line, _) -> line

type player = 
  | X
  | O

let cell_of_player : player -> cell = fun player ->
  match player with
  | X -> X
  | O -> O

let opponent player =
  match player with
  | X -> O
  | O -> X

type tic_tac_toe = {
  board :
    (cell * cell * cell) *
    (cell * cell * cell) *
    (cell * cell * cell) ;
  player : player;
}

module TicTacToeGame = struct
  type state = tic_tac_toe

  let eval_winner state = 
    match state.board with ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)) -> 
      let winning_line = List.fold_left merge_line Empty [
        line a1 a2 a3;
        line b1 b2 b3;
        line c1 c2 c3;
        line a1 b1 c1;
        line a2 b2 c2;
        line a3 b3 c3;
        line a1 b2 c3;
        line a3 b2 c1;
      ] in
      match winning_line with
      | Empty -> 
        let is_full = List.fold_left (fun accum -> fun x -> accum && match x with Empty -> false | _ -> true ) true [a1; a2; a3; b1; b2; b3; c1; c2; c3] in
        if is_full then
          Draw
        else
          Heuristic 0.0
      | winning_line ->
        if winning_line = (cell_of_player state.player) then
          Win
        else 
          Loss
  let child_states state = 
    match (eval_winner state) with 
    | Heuristic _ -> 
    let list_of_board = match state.board with ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)) -> 
      a1 :: a2 :: a3 :: b1 :: b2 :: b3 :: c1 :: c2 :: c3 :: [] in
    let rec permutations prefix remaining accum = 
      match remaining with
      | [] -> accum
      | target :: suffix ->
        let new_accum = match target with 
        | Empty -> 
          (prefix @ ((cell_of_player state.player) :: suffix)) :: accum
        | _ -> accum; 
        in
        permutations (prefix @ [target]) suffix new_accum
    in 
    let child_board_lists = permutations [] list_of_board [] in
    let tuples_of_boards = List.map (fun list -> match list with
    | a1 :: a2 :: a3 :: b1 :: b2 :: b3 :: c1 :: c2 :: c3 :: [] -> (
      (a1, a2, a3),
      (b1, b2, b3),
      (c1, c2, c3)
    )
    | _ -> failwith "invalid length list turned into a board"
    ) child_board_lists in
    List.map (fun tuple -> {
      board = tuple;
      player = opponent state.player;
    }) tuples_of_boards
    | _ -> []
  let equals state1 state2 = state1 = state2
end

module TicTacToeMiniMax = AutoMiniMax(TicTacToeGame)

let string_of_cell cell = 
  match cell with
  | Empty -> " "
  | X -> "X"
  | O -> "O"

let list_of_board board = 
  match board with ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)) ->
    a1 :: a2 :: a3 :: b1 :: b2 :: b3 :: c1 :: c2 :: c3 :: []

let tuple_of_list_board board = 
  match board with
  | a1 :: a2 :: a3 :: b1 :: b2 :: b3 :: c1 :: c2 :: c3 :: [] -> (
    (a1, a2, a3),
    (b1, b2, b3),
    (c1, c2, c3)
  )
  | _ -> failwith "invalid length list turned into a board"

let print_tic_tac_toe game = 
  match game.board with ((a1, a2, a3), (b1, b2, b3), (c1, c2, c3)) ->
  print_endline ((string_of_cell a1) ^ " | " ^ (string_of_cell a2) ^ " | " ^ (string_of_cell a3));
  print_endline "--+---+--";
  print_endline ((string_of_cell b1) ^ " | " ^ (string_of_cell b2) ^ " | " ^ (string_of_cell b3));
  print_endline "--+---+--";
  print_endline ((string_of_cell c1) ^ " | " ^ (string_of_cell c2) ^ " | " ^ (string_of_cell c3))

let print_tabs num = 
  for _ = 1 to num do
    print_string "\t"
  done

let () =
    let tic_tac_toe_state = {
      board = ((Empty, Empty, Empty), (Empty, Empty, Empty), (Empty, Empty, Empty));
      player = O;
    } in
    let tic_tac_toe_mini_max = TicTacToeMiniMax.tree_of_state tic_tac_toe_state in 
    let eval = fun x -> 
      TicTacToeMiniMax.eval_all x;
      TicTacToeMiniMax.recalc_scores x
    in 
    eval tic_tac_toe_mini_max;
    let rec player_turn player_mini_max =
      let state = TicTacToeMiniMax.state_of_tree player_mini_max in
      print_endline "your move";
      print_endline "";
      print_tic_tac_toe state;
      print_endline "";
      match TicTacToeGame.eval_winner state with
      | Win -> print_endline "GG, you win"
      | Loss -> print_endline "L loss, better luck next time"
      | Draw -> print_endline "Tis a draw, a battle of equal combatants"
      | Heuristic _ -> 
      print_endline "Enter row:";
      let row = read_int () in
      print_endline "Enter col:";
      let col = read_int () in
      let board = list_of_board state.board in
      let rec set prefix suffix idx =
        match suffix with
        | [] -> prefix
        | x :: new_suffix ->
          let new_elem = match idx with 
          | 0 -> 
            if x <> Empty then
              failwith "can't overwrite cell"
            else
              cell_of_player state.player
          | _ ->
            x
          in
          set (prefix @ [new_elem]) new_suffix (idx -1)
      in
      let new_board = tuple_of_list_board (set [] board (3 * row + col)) in
      let new_state = {
        board = new_board;
        player = opponent state.player;
      } in
      computer_turn @@ Option.get @@ TicTacToeMiniMax.get_child player_mini_max new_state
    and computer_turn opp_mini_max =
      print_endline "computer move";
      print_endline "";
      print_tic_tac_toe ( TicTacToeMiniMax.state_of_tree opp_mini_max );
      print_endline "";
      match TicTacToeGame.eval_winner ( TicTacToeMiniMax.state_of_tree opp_mini_max ) with
      | Loss -> print_endline "GG, you win"
      | Win -> print_endline "L loss, better luck next time"
      | Draw -> print_endline "Tis a draw, a battle of equal combatants"
      | Heuristic _ -> 
        eval opp_mini_max;
        let rec print tree num_tabs = 
          match TicTacToeMiniMax.child_states tree with
          | None -> ();
          | Some children -> List.iter (fun x ->
            print_tabs num_tabs;
            print_float (flatten (TicTacToeMiniMax.get_score x));
            print_endline "";
            (* print x (num_tabs + 1); *)
            ) children
          in print opp_mini_max 0;
        TicTacToeMiniMax.ideal_child opp_mini_max |> Option.get |> player_turn
    in
    computer_turn tic_tac_toe_mini_max;
    print_endline " --- GAME OVER --- "
