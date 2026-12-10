# Natural Deduction Proof Checker

## About the Project

A proof verification tool implemented in Prolog that validates natural deduction proofs in propositional logic using a defined set of formal inference rules.

The program reads a set of premises, a goal and a structured proof from an input file. It recursively verifies each proof step and ensures that the conclusion follows from the premises according to the supported inference rules.

## Features

- Recursive verification of natural deduction proofs.
- Validation of introduction and elimination rules.
- Support for assumptions and nested subproofs.
- Verification of line numbering and references to previous proof steps.
- Scope management to prevent references to inaccessible proof lines.
- Validation of the final conclusion against the specified goal.

## Supported Inference Rules

| Rule | Prolog representation |
|---|---|
| Premise | `premise` |
| Assumption | `assumption` |
| Copy | `copy(X)` |
| Conjunction introduction | `andint(X,Y)` |
| Conjunction elimination | `andel1(X)`, `andel2(X)` |
| Disjunction introduction | `orint1(X)`, `orint2(X)` |
| Disjunction elimination | `orel(X,Y,U,V,W)` |
| Implication introduction | `impint(X,Y)` |
| Implication elimination | `impel(X,Y)` |
| Negation introduction | `negint(X,Y)` |
| Negation elimination | `negel(X,Y)` |
| Contradiction elimination | `contel(X)` |
| Double negation introduction | `negnegint(X)` |
| Double negation elimination | `negnegel(X)` |
| Modus Tollens | `mt(X,Y)` |
| Proof by Contradiction | `pbc(X,Y)` |
| Law of Excluded Middle | `lem` |

## Requirements

- [SWI-Prolog](https://www.swi-prolog.org/Download.html)

No additional external libraries are required.

## Input File Format

The input file must contain three Prolog terms in the following order:

1. A list of premises.
2. The goal formula.
3. A list representing the proof.

Each term must end with a period.

Each proof line follows this structure:

```prolog
[LineNumber, Formula, Rule]
```

Subproofs are represented as nested lists beginning with an assumption.

Propositional variables are represented using lowercase atoms.

### Logical Operators

| Logical operator | Prolog representation |
|---|---|
| Conjunction | `and(a,b)` |
| Disjunction | `or(a,b)` |
| Implication | `imp(a,b)` |
| Negation | `neg(a)` |
| Contradiction | `cont` |

### Example Proof

The following example proves `a → b` from the premise `b`.

Save the proof as `example.txt`:

```prolog
[b].
imp(a,b).
[
    [1, b, premise],
    [
        [2, a, assumption],
        [3, b, copy(1)]
    ],
    [4, imp(a,b), impint(2,3)]
].
```

## How to Run

1. Install SWI-Prolog.

2. Open a terminal in the project directory.

3. Load the proof checker:

```bash
swipl proof_checker.pl
```

4. Verify the input file:

```prolog
verify('example.txt').
```

Expected result for a valid proof:

```prolog
true.
```

For a well-formed but invalid proof, the program returns:

```prolog
false.
```

## Implementation

The verification process is divided into four main predicates:

- `verify/1`: Reads the input file and initiates verification.
- `valid_proof/3`: Checks the final conclusion and initiates proof validation.
- `check_rowNumber/3`: Recursively validates proof line numbering.
- `go_through_rows/3`: Traverses proof lines and nested subproofs, maintaining accessible proof references.
- `controlRule/3`: Validates individual proof steps against their corresponding inference rules.

The implementation relies on recursive list processing, pattern matching and unification in Prolog.

## Author

Sibell Israelsson