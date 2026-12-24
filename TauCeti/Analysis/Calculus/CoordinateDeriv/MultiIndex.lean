/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.Analysis.Calculus.CoordinateDeriv

/-!
# Coordinate derivatives depend only on the multi-index of the word

Reordering a word of length `k` does not change the coordinate derivative along it at a point where
the function is `C^k` (`List.Perm.coordinateDeriv_eq_of_contDiffAt`).

A word `r : Fin k → Fin n` of indices is a permutation of the ordered word
`TauCeti.multiIndexWord (TauCeti.wordMultiIndex r)` of its multi-index
(`TauCeti.ofFn_perm_ofFn_multiIndexWord`), so at a point where a function is `C^k`, its coordinate
derivative along `r` is the partial derivative `∂^γ` for the multi-index `γ` of `r`
(`TauCeti.coordinateDeriv_ofFn_eq_coordinateDeriv_multiIndexWord`). The latter is
`TauCeti.ofFn_perm_ofFn_multiIndexWord` combined with the invariance of coordinate derivatives of a
`C^k` function under reordering a word of length `k` (`List.Perm.coordinateDeriv_eq_of_contDiffAt`).
-/

public section

namespace TauCeti

variable {n k : ℕ}

/-- At a point where `f` is `C^k`, reordering a word of length `k` does not change the coordinate
derivative along it. -/
theorem _root_.List.Perm.coordinateDeriv_eq_of_contDiffAt {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {α β : List (Fin n)} (h : α.Perm β) {f : CoordinateSpace n → A}
    {x : CoordinateSpace n} (hf : ContDiffAt ℝ α.length f x) :
    coordinateDeriv α f x = coordinateDeriv β f x := by
  rw [coordinateDeriv_eq_iteratedFDerivAlong, coordinateDeriv_eq_iteratedFDerivAlong]
  exact (h.map _).iteratedFDerivAlong_eq_of_contDiffAt hf (by simp)

/-- At a point where `f` is `C^k`, a coordinate derivative along a word of length `k` depends only
on the multi-index of the word. -/
theorem coordinateDeriv_ofFn_eq_coordinateDeriv_multiIndexWord {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : CoordinateSpace n → A} {x : CoordinateSpace n}
    (hf : ContDiffAt ℝ k f x) (r : Fin k → Fin n) :
    coordinateDeriv (List.ofFn r) f x =
      coordinateDeriv (List.ofFn (multiIndexWord (wordMultiIndex r))) f x :=
  (ofFn_perm_ofFn_multiIndexWord r).coordinateDeriv_eq_of_contDiffAt (by simpa using hf)

end TauCeti
