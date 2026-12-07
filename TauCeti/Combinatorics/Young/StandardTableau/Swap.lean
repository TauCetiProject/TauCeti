/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Combinatorics.Young.StandardTableau.Content
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.Combinatorics.Young.RowStandardTableau.Dominance

/-!
# Exchanging consecutive labels connects the standard tableaux of a shape

Exchanging the labels `k` and `k + 1` of a standard Young tableau gives a standard tableau when the
two labels lie neither next to each other in one row nor next to each other in one column
(`TauCeti.StandardYoungTableau.swap`). These exchanges connect all the standard tableaux of a
shape: every standard tableau is joined to the row-superstandard tableau by a chain of them
(`TauCeti.StandardYoungTableau.reflTransGen_swap_rowSuperstandard`). Since an exchange can be
undone, any two standard tableaux of one shape are joined by such a chain. In Young's seminormal
form a generator sends the vector of a tableau to a combination of it and the vector of the
exchanged tableau, so connectedness, together with nonzero exchange coefficients and Jucys–Murphy
eigenvalues that separate the tableaux, makes the seminormal representations irreducible.

The chain comes from the induction along exchanges for the dominance order on standard tableaux
(`TauCeti.StandardYoungTableau.induction_swap`): every standard tableau other than the
row-superstandard one has two consecutive labels `k`, `k + 1` with `k + 1` in a higher row, and
exchanging them gives a strictly larger tableau, so repeated exchanges reach the greatest tableau,
the row-superstandard one.

## Main results

* `TauCeti.StandardYoungTableau.reflTransGen_swap_rowSuperstandard`: every standard tableau is
  joined to the row-superstandard tableau by exchanges of consecutive labels.

## References

* A. Okounkov and A. Vershik, *A new approach to representation theory of symmetric groups*,
  Selecta Math. (N.S.) 2 (1996), 581–605, for the admissible transpositions of standard tableaux.
-/

public section

namespace TauCeti.StandardYoungTableau

variable {μ : YoungDiagram}

/-- **Exchanges of consecutive labels connect the standard tableaux of a shape**: every standard
Young tableau is joined to the row-superstandard tableau by a chain of exchanges of labels `k` and
`k + 1` lying neither next to each other in a row nor next to each other in a column. -/
theorem reflTransGen_swap_rowSuperstandard (T : StandardYoungTableau μ) :
    Relation.ReflTransGen (fun U V : StandardYoungTableau μ => ∃ k hk h, V = U.swap k hk h) T
      (rowSuperstandard μ) :=
  induction_swap (P := fun U => Relation.ReflTransGen _ U (rowSuperstandard μ)) .refl
    (fun _ k hk _ ih => .head ⟨k, hk, _, rfl⟩ ih) T

end TauCeti.StandardYoungTableau
