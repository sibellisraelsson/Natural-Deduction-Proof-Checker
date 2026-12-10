/*
 * Natural Deduction Proof Checker
 * Author: Sibell Israelsson
 *
 * Verifies natural deduction proofs in propositional logic
 * using a defined set of formal inference rules.
 *
 * Supports recursive proof validation, nested subproofs,
 * scope management and row number validation.
 */

% Reads the premises, goal and proof from the input file
% and initiates the verification process.
verify(InputFileName) :-
    see(InputFileName),
    read(Prems),
    read(Goal),
    read(Proof),
    seen,
    valid_proof(Prems, Goal, Proof).


% Verifies that the proof ends with the specified goal,
% has valid row numbering and follows the inference rules.
valid_proof(Prems, Goal, Proof) :-
    last(Proof, [_, Goal, _]),
    check_rowNumber(Proof, [], _),
    go_through_rows(Proof, Prems, []).


% ROW NUMBER VALIDATION

% Base case: all row numbers have been checked.
check_rowNumber([], Seen, Seen).

% Checks the first row number and initializes the list
% of previously encountered row numbers.
check_rowNumber([[Number, _, _]|T], [], AllSeen) :-
    integer(Number),
    check_rowNumber(T, [Number], AllSeen).

% Ensures that row numbers are integers and appear in
% strictly ascending order, preventing duplicate numbers.
check_rowNumber([[Number, _, _]|T], [PreviousNumber|RestSeen], AllSeen) :-
    integer(Number),
    Number > PreviousNumber,
    check_rowNumber(T, [Number, PreviousNumber|RestSeen], AllSeen).

% Recursively validates row numbers inside a subproof
% before continuing with the remaining proof.
check_rowNumber([Box|T], Seen, AllSeen) :-
    Box = [[_, _, assumption]|_],
    check_rowNumber(Box, Seen, SeenIncludingBox),
    check_rowNumber(T, SeenIncludingBox, AllSeen).


% PROOF VALIDATION

% Base case: all proof rows have been verified.
go_through_rows([], _, _).

% Validates a subproof beginning with an assumption.
% Previous rows remain accessible inside the subproof.
% Once completed, the subproof is stored as a single box,
% preventing direct access to its internal rows from outside.
go_through_rows([[[X,A, assumption]|BoxRest]|Rest], Prems, Previous) :-
    Box = [[X, A, assumption]|BoxRest],
    go_through_rows(BoxRest, Prems, [[X, A, assumption]| Previous]),
    go_through_rows(Rest, Prems, [Box| Previous]).

% Validates an individual proof row and adds it to the
% list of accessible rows before continuing recursively.
go_through_rows([Row|T], Prems, Previous) :-
    Row = [Number, _, _],
    integer(Number),
    controlRule(Row, Prems, Previous),
    go_through_rows(T, Prems, [Row|Previous]).


% NATURAL DEDUCTION RULES

% Premise: checks that the formula belongs to the given premises.
controlRule([_, Formula, premise], Prems, _) :-
    member(Formula, Prems).


% Copy: reuses a formula from an accessible previous row.
controlRule([_, A, copy(X)], _, Previous) :-
    member([X, A, _], Previous).


% Conjunction introduction: derives A AND B from A and B.
controlRule([_, and(A,B), andint(X,Y)], _, Previous) :-
    member([X, A, _], Previous),
    member([Y, B, _], Previous).

% Conjunction elimination: derives the left operand.
controlRule([_, A, andel1(X)], _, Previous) :-
    member([X, and(A, _), _], Previous).

% Conjunction elimination: derives the right operand.
controlRule([_, B, andel2(X)], _, Previous) :-
    member([X, and(_, B), _], Previous).


% Disjunction introduction: introduces a disjunction from A.
controlRule([_, or(A, _), orint1(X)], _, Previous) :-
    member([X, A, _], Previous).

% Disjunction introduction: introduces a disjunction from B.
controlRule([_, or(_, B), orint2(X)], _, Previous) :-
    member([X, B, _], Previous).

% Disjunction elimination: derives C from A OR B if two
% distinct subproofs derive C from assumptions A and B.
controlRule([_, C, orel(X, Y, U, V, W)], _, Previous) :-
    member([X, or(A, B), _], Previous),
    member(Box1, Previous),
    Box1 = [[Y, A, assumption]|_],
    last(Box1, [U, C, _]),

    member(Box2, Previous),
    Box2 = [[V, B, assumption]| _],
    last(Box2, [W, C, _]),
    Box1 \== Box2.


% Implication introduction: derives A -> B from a
% subproof that assumes A and concludes B.
controlRule([_, imp(A, B), impint(X, Y)], _, Previous) :-
    member(Box, Previous),
    Box = [[X, A, assumption]| _],
    last(Box, [Y, B, _]).

% Implication elimination (Modus Ponens):
% derives B from A and A -> B.
controlRule([_, B, impel(X, Y)], _, Previous) :-
    member([X, A, _], Previous),
    member([Y, imp(A, B), _], Previous).


% Negation introduction: derives NOT A if assuming A
% leads to a contradiction.
controlRule([_, neg(A), negint(X, Y)], _, Previous) :-
    member(Box, Previous),
    Box = [[X, A, assumption]| _],
    last(Box, [Y, cont, _]).

% Negation elimination: derives a contradiction
% from a formula and its negation.
controlRule([_, cont, negel(X, Y)], _, Previous) :-
    member([X, A, _], Previous),
    member([Y, neg(A), _], Previous).


% Contradiction elimination: derives any formula
% from an established contradiction.
controlRule([_, _, contel(X)], _, Previous) :-
    member([X, cont, _], Previous).


% Double negation introduction: derives NOT NOT A from A.
controlRule([_, neg(neg(A)), negnegint(X)], _, Previous) :-
    member([X, A, _], Previous).

% Double negation elimination: derives A from NOT NOT A.
controlRule([_, A, negnegel(X)], _, Previous) :-
    member([X, neg(neg(A)), _], Previous).


% Modus Tollens: derives NOT A from A -> B and NOT B.
controlRule([_, neg(A), mt(X, Y)], _, Previous) :-
    member([X, imp(A, B), _], Previous),
    member([Y, neg(B), _], Previous).


% Proof by Contradiction: derives A if assuming NOT A
% leads to a contradiction.
controlRule([_, A, pbc(X, Y)], _, Previous) :-
    member(Box, Previous),
    Box = [[X, neg(A), assumption]| _],
    last(Box, [Y, cont, _]).


% Law of Excluded Middle: derives A OR NOT A
% without requiring any previous proof rows.
controlRule([_, or(A, neg(A)), lem], _, _).