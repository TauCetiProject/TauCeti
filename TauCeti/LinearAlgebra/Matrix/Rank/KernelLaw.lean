/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.FiniteFieldCount

/-!
# Right kernels of uniform rectangular matrices

`TauCeti.matrixKernelLaw F m n j` gives the probability of nullity `j` over a finite
field `F`. The rank count `TauCeti.natCast_card_matrix_rank_eq_prod_div` yields a product
formula. Comparing the products for two successive widths gives the Koymans–Pagano
rank identity by summing the law for a matrix with one more column than rows.

The definition and normalization follow the conventions of
`TauCeti.symmetricKernelLaw` and `TauCeti.sum_symmetricKernelLaw`.

## References

* P. Koymans and C. Pagano, *On Stevenhagen's conjecture*, §8, arXiv:2201.13424v1.
* P. Koymans and C. Pagano, *Higher Rédei reciprocity and integral points on conics*,
  §6 and Appendix A.1, arXiv:2005.14157v2.
-/

public section

namespace TauCeti

open Finset Matrix

variable (F : Type*) [Field F]

/-- Over a finite field, the probability that a uniform `m × n` matrix has right kernel
of dimension `j`. -/
noncomputable def matrixKernelLaw (m n j : ℕ) : ℚ :=
  Nat.card {M : Matrix (Fin m) (Fin n) F // Module.finrank F (LinearMap.ker M.mulVecLin) = j} /
    (Nat.card F : ℚ) ^ (m * n)

theorem matrixKernelLaw_def (m n j : ℕ) :
    matrixKernelLaw F m n j =
      Nat.card {M : Matrix (Fin m) (Fin n) F //
        Module.finrank F (LinearMap.ker M.mulVecLin) = j} / (Nat.card F : ℚ) ^ (m * n) :=
  (rfl)

/-- For `j ≤ n`, nullity `j` is equivalent to rank `n - j`. -/
theorem matrixKernelLaw_eq_natCard_rank (m : ℕ) {n j : ℕ} (h : j ≤ n) :
    matrixKernelLaw F m n j =
      Nat.card {M : Matrix (Fin m) (Fin n) F // M.rank = n - j} /
        (Nat.card F : ℚ) ^ (m * n) := by
  rw [matrixKernelLaw_def]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun M ↦ ?_)
  rw [finrank_ker_mulVecLin, Fintype.card_fin]
  have := M.rank_le_width
  omega

/-- Rank–nullity confines the kernel dimension to `[n - m, n]`. -/
theorem matrixKernelLaw_eq_zero {m n j : ℕ} (h : j < n - m ∨ n < j) :
    matrixKernelLaw F m n j = 0 := by
  rw [matrixKernelLaw_def, div_eq_zero_iff, Nat.cast_eq_zero, Nat.card_eq_zero]
  refine Or.inl (Or.inl ⟨fun ⟨M, hM⟩ ↦ ?_⟩)
  rw [finrank_ker_mulVecLin, Fintype.card_fin] at hM
  have := M.rank_le_height
  omega

/-- The mass at each nullity is nonnegative. -/
theorem matrixKernelLaw_nonneg (m n j : ℕ) : 0 ≤ matrixKernelLaw F m n j := by
  rw [matrixKernelLaw_def]
  positivity

variable [Finite F]

/-- The nullities from zero through the number of columns exhaust all matrices. -/
theorem sum_matrixKernelLaw (m n : ℕ) :
    ∑ j ∈ range (n + 1), matrixKernelLaw F m n j = 1 := by
  classical
  let := Fintype.ofFinite F
  have hq : 0 < Nat.card F := Nat.card_pos
  simp_rw [matrixKernelLaw_def, ← sum_div,
    div_eq_one_iff_eq (pow_ne_zero (m * n) (Nat.cast_ne_zero (R := ℚ).mpr hq.ne')),
    ← Nat.cast_sum, ← Nat.cast_pow, Nat.cast_inj]
  have hc : Nat.card (Matrix (Fin m) (Fin n) F) = Nat.card F ^ (m * n) := by
    rw [card_matrix, Nat.card_fin, Nat.card_fin, mul_comm]
  rw [← hc]
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (card_eq_sum_card_fiberwise
    (f := fun M : Matrix (Fin m) (Fin n) F ↦ Module.finrank F (LinearMap.ker M.mulVecLin))
    (s := univ) (t := range (n + 1)) fun M _ ↦
      mem_range.2 (Nat.lt_succ_of_le (M.finrank_ker_mulVecLin_le_card.trans_eq
        (Fintype.card_fin n)))).symm.trans card_univ

/-- The mass of trivial kernels in the square case is the proportion of invertible matrices. -/
@[simp]
theorem matrixKernelLaw_self_zero (n : ℕ) :
    matrixKernelLaw F n n 0 =
      (Nat.card (GL (Fin n) F) : ℚ) / (Nat.card F : ℚ) ^ (n ^ 2) := by
  let := Fintype.ofFinite F
  rw [matrixKernelLaw_eq_natCard_rank F n (Nat.zero_le n), Nat.sub_zero,
    natCard_matrix_rank_eq_gaussianBinomial_mul_prod, card_GL_field]
  simp [Nat.card_eq_fintype_card, sq]

/-- The rectangular nullity distribution as a product of rational factors. -/
theorem matrixKernelLaw_eq_prod (m : ℕ) {n j : ℕ} (h : j ≤ n) :
    matrixKernelLaw F m n j =
      (∏ i ∈ range (n - j), (((Nat.card F : ℚ) ^ m - (Nat.card F : ℚ) ^ i) *
        ((Nat.card F : ℚ) ^ n - (Nat.card F : ℚ) ^ i) /
        ((Nat.card F : ℚ) ^ (n - j) - (Nat.card F : ℚ) ^ i))) /
        (Nat.card F : ℚ) ^ (m * n) := by
  rw [matrixKernelLaw_eq_natCard_rank F m h, natCast_card_matrix_rank_eq_prod_div]
  simp only [Nat.card_fin]
  rw [← Fin.prod_univ_eq_prod_range]

/-- Adding one column while keeping the rank fixed increases the nullity by one.
The new mass is a scalar multiple of the old one, even when both vanish. -/
theorem matrixKernelLaw_succ_succ (m : ℕ) (n j : ℕ) :
    matrixKernelLaw F m (n + 1) (j + 1) =
      matrixKernelLaw F m n j / ((Nat.card F : ℚ) ^ m * ((Nat.card F : ℚ) ^ (j + 1) - 1)) *
        ((Nat.card F : ℚ) ^ (n + 1) - 1) := by
  by_cases h : j ≤ n
  swap
  · rw [matrixKernelLaw_eq_zero F (Or.inr (by omega)),
      matrixKernelLaw_eq_zero F (Or.inr (by omega)), zero_div, zero_mul]
  let q : ℚ := Nat.card F
  have hq : 1 < q := by unfold q; exact_mod_cast Finite.one_lt_card (α := F)
  have hj : q ^ (j + 1) - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero j)).ne'
  -- Telescope the factors that depend on the number of columns.
  have shift (r : ℕ) (hr : r ≤ n) :
      (∏ i ∈ range r, (q ^ (n + 1) - q ^ i)) * (q ^ (n - r + 1) - 1) =
        (∏ i ∈ range r, (q ^ n - q ^ i)) * (q ^ (n + 1) - 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have step : (q ^ (n + 1) - q ^ r) * (q ^ (n - (r + 1) + 1) - 1) =
          (q ^ (n - r + 1) - 1) * (q ^ n - q ^ r) := by
        rw [show n - (r + 1) + 1 = n - r by omega]
        have e : q ^ n = q ^ r * q ^ (n - r) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [pow_succ, e, pow_succ]
        ring
      rw [prod_range_succ, prod_range_succ, mul_assoc, step, ← mul_assoc, ih (by omega)]
      ring
  have hs := shift (n - j) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self h] at hs
  rw [matrixKernelLaw_eq_prod F m (Nat.succ_le_succ h), matrixKernelLaw_eq_prod F m h,
    Nat.succ_sub_succ_eq_sub, Nat.mul_succ, pow_add]
  simp only [prod_div_distrib, prod_mul_distrib]
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero m (by positivity)) hj)]
  rw [← div_div, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  simp only [div_mul_eq_mul_div, mul_assoc]
  rw [hs]

/-- **Koymans–Pagano rank identity** for a finite field and at least as many columns as
rows. The square case over the field of two elements gives the binary rank identity. -/
theorem koymansPaganoRankIdentity {m n : ℕ} (h : m ≤ n) :
    ∑ j ∈ range (n + 1), matrixKernelLaw F m n j /
        ((Nat.card F : ℚ) ^ m * ((Nat.card F : ℚ) ^ (j + 1) - 1)) =
      1 / ((Nat.card F : ℚ) ^ (n + 1) - 1) := by
  have hq : 1 < (Nat.card F : ℚ) := by exact_mod_cast Finite.one_lt_card (α := F)
  rw [eq_div_iff (sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero n)).ne'), sum_mul]
  conv_rhs => rw [← sum_matrixKernelLaw F m (n + 1)]
  rw [sum_range_succ' (matrixKernelLaw F m (n + 1)),
    matrixKernelLaw_eq_zero F (Or.inl (by omega)), add_zero]
  exact sum_congr rfl fun j _ ↦ (matrixKernelLaw_succ_succ F m n j).symm

end TauCeti
