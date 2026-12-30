/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.NonnegNotSumSq.Hilbert
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.BinaryForm
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Quadratic

/-!
# Nonnegative forms that are sums of squares

Hilbert showed in 1888 that a nonnegative real form of degree `2d` in `n` variables is a sum of
squares in exactly three cases: `n ≤ 2`, `d ≤ 1`, and ternary quartics (`n = 3`, `d = 2`). This file
proves the first two cases over every ordered real closed field `R` and, with the negative half of
Hilbert's theorem (`TauCeti.exists_nonneg_isHomogeneous_not_isSumSq`), the classification over `R`
away from ternary quartics.

A form in at most two variables that is nonnegative is a sum of squares
(`MvPolynomial.IsHomogeneous.isSumSq_of_nonneg_of_card_le_two`): renaming its variables into two
makes it a nonnegative binary form, which is a sum of two squares
(`MvPolynomial.IsHomogeneous.exists_eq_sq_add_sq_of_nonneg`). A nonnegative quadratic form is a
sum of squares because it has total degree at most `2`
(`MvPolynomial.isSumSq_of_totalDegree_le_two`).

For `(n, d) ≠ (3, 2)`, every nonnegative form of degree `2d` in `n` variables over `R` is a sum of
squares if and only if `n ≤ 2` or `d ≤ 1` (`TauCeti.forall_nonneg_isHomogeneous_isSumSq_iff`).
Hilbert's theorem on ternary quartics, the remaining case, is not proved here.

## Main results

All results are over an ordered real closed field.

* `MvPolynomial.IsHomogeneous.isSumSq_of_nonneg_of_card_le_two`: a nonnegative form in at most two
  variables is a sum of squares.
* `TauCeti.isSumSq_of_nonneg_of_isHomogeneous`: if `n ≤ 2` or `d ≤ 1`, a nonnegative form of
  degree `2d` in `n` variables is a sum of squares.
* `TauCeti.forall_nonneg_isHomogeneous_isSumSq_iff`: Hilbert's classification away from ternary
  quartics.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 6.3.7,
  p. 114.
* D. Hilbert, *Über die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32
  (1888), 342–350.
* B. Reznick, *Some concrete aspects of Hilbert's 17th problem*, in *Real algebraic geometry and
  ordered structures*, Contemp. Math. 253 (2000), 251–272, §3a.
-/

public section

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

namespace MvPolynomial

/-- **Nonnegative forms in at most two variables are sums of squares.** A form of degree
`2 * d` in at most two variables over an ordered real closed field that is nonnegative everywhere is
a sum of squares (Bochnak–Coste–Roy, Theorem 6.3.7). -/
theorem IsHomogeneous.isSumSq_of_nonneg_of_card_le_two {σ : Type*} [Fintype σ]
    (hσ : Fintype.card σ ≤ 2) {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous (2 * d))
    (hnn : ∀ x, 0 ≤ eval x f) : IsSumSq f := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (hσ.trans (Fintype.card_fin 2).ge)
  rw [← isSumSq_rename_iff g.injective]
  obtain ⟨a, b, -, -, hab⟩ := hf.rename_isHomogeneous.exists_eq_sq_add_sq_of_nonneg
    fun x ↦ by simpa only [eval_rename] using hnn (x ∘ g)
  rw [hab]
  exact (IsSquare.sq a).isSumSq.add (IsSquare.sq b).isSumSq

end MvPolynomial

namespace TauCeti

open MvPolynomial

/-- **Hilbert's 1888 theorem, the positive half without ternary quartics.** If `n ≤ 2` or `d ≤ 1`,
every form of degree `2d` in `n` variables over an ordered real closed field that is nonnegative
everywhere is a sum of squares (Bochnak–Coste–Roy, Theorem 6.3.7; Hilbert 1888 over `ℝ`). -/
theorem isSumSq_of_nonneg_of_isHomogeneous {n d : ℕ} (h : n ≤ 2 ∨ d ≤ 1)
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous (2 * d)) (hnn : ∀ x, 0 ≤ eval x f) :
    IsSumSq f := by
  rcases h with hn | hd
  · exact hf.isSumSq_of_nonneg_of_card_le_two (by simpa using hn) hnn
  · exact isSumSq_of_totalDegree_le_two (hf.totalDegree_le.trans (by omega)) hnn

/-- **Hilbert's classification of nonnegative forms, away from ternary quartics.** For
`(n, d) ≠ (3, 2)`, every form of degree `2d` in `n` variables over an ordered real closed field that
is nonnegative everywhere is a sum of squares if and only if `n ≤ 2` or `d ≤ 1` (Bochnak–Coste–Roy,
Theorem 6.3.7; Hilbert 1888 over `ℝ`). -/
theorem forall_nonneg_isHomogeneous_isSumSq_iff {n d : ℕ} (hnd : (n, d) ≠ (3, 2)) :
    (∀ f : MvPolynomial (Fin n) R, f.IsHomogeneous (2 * d) → (∀ x, 0 ≤ eval x f) → IsSumSq f) ↔
      n ≤ 2 ∨ d ≤ 1 := by
  refine ⟨fun H ↦ ?_, fun h f ↦ isSumSq_of_nonneg_of_isHomogeneous h⟩
  by_contra! hlt
  have h : (3 ≤ n ∧ 3 ≤ d) ∨ (4 ≤ n ∧ 2 ≤ d) := by
    by_contra! h'
    exact hnd (Prod.ext (by grind) (by grind))
  obtain ⟨f, hf, hnn, hns⟩ := exists_nonneg_isHomogeneous_not_isSumSq (R := R) h
  exact hns (H f hf hnn)

end TauCeti
