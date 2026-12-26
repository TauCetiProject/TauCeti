/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.InnerProductSpace.Gram.Rank
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.Integrality
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Seidel spectrum of equiangular families with essentially idempotent Gram matrix

Let `x` be a real equiangular family of `n` unit vectors with nonzero angle `α`, spanning a
subspace of dimension `r`, and suppose its Gram matrix `G = I + α S` is essentially idempotent:
`G * G = c • G` for some real scalar `c`. Taking traces and using `rank G = r` gives `c = n / r`
whenever `n > 0`. Rewriting `G * (G - c I) = 0` in terms of the Seidel matrix `S` of the sign
graph yields the quadratic relation `(S - ρ I)(S + α⁻¹ I) = 0` with `ρ = (n - r) / (α r)`.

Since `-α⁻¹` has multiplicity `n - r` (`TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`),
the complementary eigenspace at `ρ` has multiplicity `r`. When `n ≠ 2 r`, the two multiplicities
differ, so any eigenvalue among `ρ` and `-α⁻¹` with multiplicity at least `2` is an odd integer.
The ambient inner product space need not be finite-dimensional.

## Main results

* `TauCeti.IsEquiangular.seidelMatrix_sub_mul_add_inv_eq_zero_of_gram_mul_gram`:
  `(S - ((n - r) / (α * r)) • 1) * (S + α⁻¹ • 1) = 0`.
* `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix_of_gram_mul_gram`:
  `(n - r) / (α * r)` has multiplicity `r` as a Seidel eigenvalue.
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

section Helpers

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {α : ℝ}

/-- A nonempty equiangular family spans a subspace of positive dimension, since its members are unit
vectors. -/
private theorem IsEquiangular.finrank_span_pos [Finite ι] [Nonempty ι] (hx : IsEquiangular ℝ x α) :
    0 < finrank ℝ (Submodule.span ℝ (Set.range x)) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range x)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : x i ≠ 0 := by simp [← norm_ne_zero_iff, hx.norm_eq_one i]
  exact finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- If the Gram matrix of a nonempty real equiangular family of `n` unit vectors spanning a
subspace of dimension `r` satisfies `G * G = c • G`, then `c = n / r`. -/
private theorem IsEquiangular.eq_card_div_finrank_span_of_gram_mul_gram [Fintype ι] [Nonempty ι]
    (hx : IsEquiangular ℝ x α) {c : ℝ} (hG : gram ℝ x * gram ℝ x = c • gram ℝ x) :
    c = (Fintype.card ι : ℝ) / finrank ℝ (Submodule.span ℝ (Set.range x)) := by
  classical
  have hr : (finrank ℝ (Submodule.span ℝ (Set.range x)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hx.finrank_span_pos.ne'
  have htr := LinearMap.trace_eq_mul_finrank_range (f := (gram ℝ x).mulVecLin) (a := c) (by
    rw [End.mul_eq_comp, ← mulVecLin_mul, hG]
    exact map_smul (mulVecBilin ℝ ℝ) c (gram ℝ x))
  rw [trace_mulVecLin_eq, finrank_range_mulVecLin, rank_gram, hx.trace_gram] at htr
  exact eq_div_of_mul_eq hr htr.symm

end Helpers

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
  have hr : (finrank ℝ (Submodule.span ℝ (Set.range x)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hx.finrank_span_pos.ne'
  have hc := hx.eq_card_div_finrank_span_of_gram_mul_gram hG
  have hρ : ((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
      (α * finrank ℝ (Submodule.span ℝ (Set.range x))) = (c - 1) / α := by
    rw [hc]
    field_simp [hα, hr]
  have h1 : (signGraph x).seidelMatrix ℝ - ((c - 1) / α) • 1 = α⁻¹ • (gram ℝ x - c • 1) := by
    rw [hx.gram_eq]
    match_scalars <;> field_simp [hα]
    ring
  have h2 : (signGraph x).seidelMatrix ℝ + α⁻¹ • 1 = α⁻¹ • gram ℝ x := by
    rw [hx.gram_eq]
    match_scalars <;> field_simp [hα]
  rw [hρ, h1, h2, smul_mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, hG, sub_self, smul_zero]

/-- If the Gram matrix of a real equiangular family of `n` unit vectors with nonzero angle `α`,
spanning a subspace of dimension `r`, satisfies `G * G = c • G`, then the Seidel matrix of its sign
graph has `(n - r) / (α * r)` as an eigenvalue of multiplicity `r`. -/
theorem IsEquiangular.finrank_eigenspace_seidelMatrix_of_gram_mul_gram
    (hx : IsEquiangular ℝ x α) (hα : α ≠ 0) {c : ℝ}
    (hG : gram ℝ x * gram ℝ x = c • gram ℝ x) :
    finrank ℝ (End.eigenspace ((signGraph x).seidelMatrix ℝ).mulVecLin
        (((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x))))) =
      finrank ℝ (Submodule.span ℝ (Set.range x)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot, finrank_eq_zero_of_subsingleton]
  have hr : (finrank ℝ (Submodule.span ℝ (Set.range x)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hx.finrank_span_pos.ne'
  have hquad : ((signGraph x).seidelMatrix ℝ -
        (((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x)))) • 1) *
      ((signGraph x).seidelMatrix ℝ - (-α⁻¹) • 1) = 0 := by
    simpa [sub_neg_eq_add] using hx.seidelMatrix_sub_mul_add_inv_eq_zero_of_gram_mul_gram hα hG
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
  have hsum := (signGraph x).finrank_eigenspace_seidelMatrix_add_finrank_eigenspace hquad hne
  rw [hx.finrank_eigenspace_seidelMatrix hα] at hsum
  have hle : finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ Fintype.card ι := by
    rw [← rank_gram (𝕜 := ℝ) x]
    exact (gram ℝ x).rank_le_card_width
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
  have hquad : ((signGraph x).seidelMatrix ℝ -
        (((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x)))) • 1) *
      ((signGraph x).seidelMatrix ℝ - (-α⁻¹) • 1) = 0 := by
    simpa [sub_neg_eq_add] using hx.seidelMatrix_sub_mul_add_inv_eq_zero_of_gram_mul_gram hα hG
  have hm₁ := hx.finrank_eigenspace_seidelMatrix_of_gram_mul_gram hα hG
  have hm₂ := hx.finrank_eigenspace_seidelMatrix hα
  have hle : finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ Fintype.card ι := by
    rw [← rank_gram (𝕜 := ℝ) x]
    exact (gram ℝ x).rank_le_card_width
  exact (signGraph x).exists_odd_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero hquad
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
  have hquad : ((signGraph x).seidelMatrix ℝ - (-α⁻¹) • 1) *
      ((signGraph x).seidelMatrix ℝ -
        (((Fintype.card ι : ℝ) - finrank ℝ (Submodule.span ℝ (Set.range x))) /
          (α * finrank ℝ (Submodule.span ℝ (Set.range x)))) • 1) = 0 := by
    rw [sub_smul_one_mul_sub_smul_one_comm]
    simpa [sub_neg_eq_add] using hx.seidelMatrix_sub_mul_add_inv_eq_zero_of_gram_mul_gram hα hG
  have hm₁ := hx.finrank_eigenspace_seidelMatrix_of_gram_mul_gram hα hG
  have hm₂ := hx.finrank_eigenspace_seidelMatrix hα
  exact (signGraph x).exists_odd_intCast_eq_of_seidelMatrix_sub_smul_one_mul_eq_zero hquad
    (by rw [hm₂]; omega) (by rw [hm₂, hm₁]; omega)

end TauCeti
