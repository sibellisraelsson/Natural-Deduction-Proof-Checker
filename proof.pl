% Reads the file.
verify(InputFileName) :-
    see(InputFileName),
    read(Prems),
    read(Goal),
    read(Proof),
    seen,
    valid_proof(Prems, Goal, Proof).

valid_proof(Prems, Goal, Proof) :-
    last(Proof, [_, Goal, _]),
    check_rowNumber(Proof, [], _),
    go_through_rows(Proof, Prems, []).


% Recursively checks that row numbers doesn't appear twise and that row numbers appears is in ascending order.
check_rowNumber([], Seen, Seen).

check_rowNumber([[Number, _, _]|T], [], AllSeen) :-
    integer(Number),
    check_rowNumber(T, [Number], AllSeen).

check_rowNumber([[Number, _, _]|T], [PreviousNumber|RestSeen], AllSeen) :-
    integer(Number),                                                         % Ensures that Number is a row number and not a list (box).
    Number > PreviousNumber,
    check_rowNumber(T, [Number, PreviousNumber|RestSeen], AllSeen).

% Checks row numbers inside a box.
check_rowNumber([Box|T], Seen, AllSeen) :-
    Box = [[_, _, assumption]|_],
    check_rowNumber(Box, Seen, SeenIncludingBox),
    check_rowNumber(T, SeenIncludingBox, AllSeen).


% Base case for going through rows.
go_through_rows([], _, _).

% Goes through a box.
go_through_rows([[[X,A, assumption]|BoxRest]|Rest], Prems, Previous) :-
    Box = [[X, A, assumption]|BoxRest],
    go_through_rows(BoxRest, Prems, [[X, A, assumption]| Previous]),
    go_through_rows(Rest, Prems, [Box| Previous]).

% Goes through rows that aren't a box
go_through_rows([Row|T], Prems, Previous) :-
    Row = [Number, _, _],
    integer(Number),
    controlRule(Row, Prems, Previous),
    go_through_rows(T, Prems, [Row|Previous]).


% Checks if the formula is a premise.
controlRule([_, Formula, premise], Prems, _) :- 
    member(Formula, Prems). 


% CHECKS ALL NATURAL DEDUCTION RULES

% Copy
controlRule([_, A, copy(X)], _, Previous) :-
    member([X, A, _], Previous).

% AND introduction
controlRule([_, and(A,B), andint(X,Y)], _, Previous) :-
    member([X, A, _], Previous),
    member([Y, B, _], Previous).

% AND elimination - Version 1
controlRule([_, A, andel1(X)], _, Previous) :-
    member([X, and(A, _), _], Previous).

% AND elimination - Version 2
controlRule([_, B, andel2(X)], _, Previous) :-
    member([X, and(_, B), _], Previous).

% OR introduction - Version 1
controlRule([_, or(A, _), orint1(X)], _, Previous) :-
    member([X, A, _], Previous).

% OR introduction - Version 2
controlRule([_, or(_, B), orint2(X)], _, Previous) :-
    member([X, B, _], Previous).

% OR elimination
controlRule([_, C, orel(X, Y, U, V, W)], _, Previous) :-
    member([X, or(A, B), _], Previous),
    member(Box1, Previous),
    Box1 = [[Y, A, assumption]|_],
    last(Box1, [U, C, _]), 

    member(Box2, Previous), 
    Box2 = [[V, B, assumption]| _],
    last(Box2, [W, C, _]),
    Box1 \== Box2.

% Implication introduction
controlRule([_, imp(A, B), impint(X, Y)], _, Previous) :-
    member(Box, Previous),
    Box = [[X, A, assumption]| _],
    last(Box, [Y, B, _]).

% Implication elimination
controlRule([_, B, impel(X, Y)], _, Previous) :-
    member([X, A, _], Previous),
    member([Y, imp(A, B), _], Previous).

% Negation introduction
controlRule([_, neg(A), negint(X, Y)], _, Previous) :-
    member(Box, Previous),
    Box = [[X, A, assumption]| _],
    last(Box, [Y, cont, _]).

% Negation elimination
controlRule([_, cont, negel(X, Y)], _, Previous) :-
    member([X, A, _], Previous),
    member([Y, neg(A), _], Previous).

% Contradiction eliminations 
controlRule([_, _, contel(X)], _, Previous) :-
    member([X, cont, _], Previous).

% Double negation introduction
controlRule([_, neg(neg(A)), negnegint(X)], _, Previous) :-
    member([X, A, _], Previous).

% Double negation elemination
controlRule([_, A, negnegel(X)], _, Previous) :-
    member([X, neg(neg(A)), _], Previous).

% Modus Tollens
controlRule([_, neg(A), mt(X, Y)], _, Previous) :-
    member([X, imp(A, B), _], Previous),
    member([Y, neg(B), _], Previous).

% Proof by Contradiction
controlRule([_, A, pbc(X, Y)], _, Previous) :-
    member(Box, Previous),
    Box = [[X, neg(A), assumption]| _],
    last(Box, [Y, cont, _]).

% LEM
controlRule([_, or(A, neg(A)), lem], _, _).