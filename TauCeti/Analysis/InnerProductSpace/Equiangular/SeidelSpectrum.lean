/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Rank
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Integrality
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Eigenspace.Quadratic

/-!
# Seidel spectrum of equiangular families with essentially idempotent Gram matrix

Let `x` be a real equiangular family of `n` unit vectors with nonzero angle `α`, spanning a
subspace of dimension `r`, and suppose its Gram matrix `G = I + α S` is essentially idempotent:
`G * G = c • G` for some real scalar `c`. Taking traces and using `rank G = r` gives `c = n / r`
whenever `n > 0` (`Matrix.eq_card_div_finrank_span_of_gram_mul_gram`). Rewriting
`G * (G - c I) = 0` in terms of the Seidel matrix `S` of the sign graph yields the quadratic
relation `(S - ρ I)(S + α⁻¹ I) = 0` with `ρ = (n - r) / (α r)`.

Since the eigenspace of `-α⁻¹` has dimension `n - r`
(`TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`), the complementary eigenspace at `ρ` has
dimension `r` (so `ρ` is an eigenvalue whenever the family is nonempty). When `n ≠ 2 r`, the two
multiplicities differ, so any eigenvalue among `ρ` and `-α⁻¹` with multiplicity at least `2` is an
odd integer. The ambient inner product space need not be finite-dimensional.

## Main results

* `TauCeti.IsEquiangular.seidelMatrix_sub_mul_add_inv_eq_zero_of_gram_mul_gram`:
  `(S - ((n - r) / (α * r)) • 1) * (S + α⁻¹ • 1) = 0`.
* `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix_of_gram_mul_gram`:
  the eigenspace of `S` at `(n - r) / (α * r)` has dimension `r` (so it is an eigenvalue when the
  family is nonempty).
* `TauCeti.IsEquiangular.exists_odd_intCast_eq_div_of_gram_mul_gram`: when `r ≥ 2` and `n ≠ 2 r`,
  `(n - r) / (α * r)` is an odd integer.
* `TauCeti.IsEquiangular.exists_odd_intCast_eq_neg_inv_of_gram_mul_gram`: when `r + 1 < n` and
  `n ≠ 2 r`, `-1 / α` is an odd integer.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Proposition 10.6.4, p. 158.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Matrix Module

namespace TauCeti

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {α : ℝ}

section Seidel

variable [DecidableEq ι] [DecidableRel (signGraph x).Adj]

/-- If the Gram matrix of a real equiangular family of `n` unit vectors with nonzero angle `α`,
spanning a subspace of dimension `r`, satisfies `G * G = c • G`, then the Seidel matrix `S` of its
sign graph satisfies `(S - ((n - r) / (α * r)) • 1) * (S + α⁻¹ • 1) = 0`. -/
theorem IsEquiangular.seidelMatrix_sub_mul_add_inv_eq_zero_of_gram_mul_gram
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) {c : ℝ}
    (hG : gram ℝ x * gram ℝ x = c • gram ℝ x) :
    ((signGraph x).seidelMatrix ℝ -
        (((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x)))) • 1) *
      ((signGraph x).seidelMatrix ℝ + α⁻¹ • 1) = 0 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : x i ≠ 0 := fun h ↦ by simpa [h] using hx.norm_eq_one i
  have hr : (finrank ℝ (Submodule.span ℝ (Set.range x)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_span_range_pos_of_ne_zero hne).ne'
  have hc := eq_card_div_finrank_span_of_gram_mul_gram hx.norm_eq_one hG
  have hρ : ((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
      (α * finrank ℝ (Submodule.span ℝ (Set.range x))) = (c - 1) / α := by
    rw [hc]
    field_simp [hα, hr]
  have h1 : (signGraph x).seidelMatrix ℝ - ((c - 1) / α) • 1 = α⁻¹ • (gram ℝ x - c • 1) := by
    rw [hx.seidelMatrix_sub_smul_one_eq hα ((c - 1) / α),
      show 1 + α * ((c - 1) / α) = c by field_simp [hα]; ring]
  rw [hρ, h1, hx.seidelMatrix_add_inv_smul_one_eq hα, smul_mul_smul_comm]
  simp [sub_mul, hG]

private theorem IsEquiangular.seidelMatrix_sub_mul_sub_neg_inv_eq_zero_of_gram_mul_gram
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) {c : ℝ}
    (hG : gram ℝ x * gram ℝ x = c • gram ℝ x) :
    ((signGraph x).seidelMatrix ℝ -
        (((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x)))) • 1) *
      ((signGraph x).seidelMatrix ℝ - (-α⁻¹) • 1) = 0 := by
  simpa [sub_neg_eq_add] using hx.seidelMatrix_sub_mul_add_inv_eq_zero_of_gram_mul_gram hα hG

/-- If the Gram matrix of a real equiangular family of `n` unit vectors with nonzero angle `α`,
spanning a subspace of dimension `r`, satisfies `G * G = c • G`, then the eigenspace of the Seidel
matrix of its sign graph at `(n - r) / (α * r)` has dimension `r` (so `(n - r) / (α * r)` is an
eigenvalue whenever the family is nonempty). -/
theorem IsEquiangular.finrank_eigenspace_seidelMatrix_of_gram_mul_gram
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) {c : ℝ}
    (hG : gram ℝ x * gram ℝ x = c • gram ℝ x) :
    finrank ℝ (End.eigenspace ((signGraph x).seidelMatrix ℝ).mulVecLin
        (((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x))))) =
      finrank ℝ (Submodule.span ℝ (Set.range x)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot, finrank_eq_zero_of_subsingleton]
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : x i ≠ 0 := fun h ↦ by simpa [h] using hx.norm_eq_one i
  have hr : (finrank ℝ (Submodule.span ℝ (Set.range x)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_span_range_pos_of_ne_zero hne).ne'
  have hne : ((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
      (α * finrank ℝ (Submodule.span ℝ (Set.range x))) ≠ -α⁻¹ := by
    intro heq
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hzero : (Fintype.card ι : ℝ) / (α * finrank ℝ (Submodule.span ℝ (Set.range x))) = 0 := by
      have hadd := congrArg (· + α⁻¹) heq
      rw [neg_add_cancel] at hadd
      rwa [show ((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x))) + α⁻¹ =
          (Fintype.card ι : ℝ) / (α * finrank ℝ (Submodule.span ℝ (Set.range x))) by
        field_simp [hα, hr]; ring] at hadd
    exact div_ne_zero hcard (mul_ne_zero hα hr) hzero
  have hsum := (signGraph x).finrank_eigenspace_seidelMatrix_add_finrank_eigenspace
    (hx.seidelMatrix_sub_mul_sub_neg_inv_eq_zero_of_gram_mul_gram hα hG) hne
  rw [hx.finrank_eigenspace_seidelMatrix hα] at hsum
  have hle : finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ Fintype.card ι := finrank_range_le_card x
  omega

end Seidel

/-- If the Gram matrix of a real equiangular family of `n` unit vectors with nonzero angle `α`,
spanning a subspace of dimension `r ≥ 2` with `n ≠ 2 r`, satisfies `G * G = c • G`, then
`(n - r) / (α * r)` is an odd integer. -/
theorem IsEquiangular.exists_odd_intCast_eq_div_of_gram_mul_gram
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) {c : ℝ}
    (hG : gram ℝ x * gram ℝ x = c • gram ℝ x)
    (hr : 1 < finrank ℝ (Submodule.span ℝ (Set.range x)))
    (hne : Fintype.card ι ≠ 2 * finrank ℝ (Submodule.span ℝ (Set.range x))) :
    ∃ k : ℤ, Odd k ∧
      ((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
        (α * finrank ℝ (Submodule.span ℝ (Set.range x))) = k := by
  classical
  have hm₁ := hx.finrank_eigenspace_seidelMatrix_of_gram_mul_gram hα hG
  have hm₂ := hx.finrank_eigenspace_seidelMatrix hα
  have hle : finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ Fintype.card ι := finrank_range_le_card x
  exact (signGraph x).exists_odd_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero
    (hx.seidelMatrix_sub_mul_sub_neg_inv_eq_zero_of_gram_mul_gram hα hG)
    (by rwa [hm₁]) (by rw [hm₁, hm₂]; omega)

/-- If the Gram matrix of a real equiangular family of `n` unit vectors spanning a subspace of
dimension `r` with `r + 1 < n` and `n ≠ 2 r` satisfies `G * G = c • G`, then `-1 / α` is an odd
integer. -/
theorem IsEquiangular.exists_odd_intCast_eq_neg_inv_of_gram_mul_gram
    (hx : IsEquiangular ℝ x α) {c : ℝ}
    (hG : gram ℝ x * gram ℝ x = c • gram ℝ x)
    (hn : finrank ℝ (Submodule.span ℝ (Set.range x)) + 1 < Fintype.card ι)
    (hne : Fintype.card ι ≠ 2 * finrank ℝ (Submodule.span ℝ (Set.range x))) :
    ∃ k : ℤ, Odd k ∧ -α⁻¹ = k := by
  classical
  have hα : α ≠ 0 := hx.ne_zero_of_finrank_span_lt_card (by omega)
  have hquad := hx.seidelMatrix_sub_mul_sub_neg_inv_eq_zero_of_gram_mul_gram hα hG
  rw [sub_smul_one_mul_sub_smul_one_comm] at hquad
  have hm₁ := hx.finrank_eigenspace_seidelMatrix_of_gram_mul_gram hα hG
  have hm₂ := hx.finrank_eigenspace_seidelMatrix hα
  exact (signGraph x).exists_odd_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero hquad
    (by rw [hm₂]; omega) (by rw [hm₂, hm₁]; omega)

end TauCeti
