/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.SumNormInnerSq
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tight frames

A finite family `x : ι → E` in an inner product space over `𝕜` (`ℝ` or `ℂ`) is a *tight frame*
when its frame operator `y ↦ ∑ i, ⟪x i, y⟫ • x i` is a nonzero scalar multiple of the identity. The
condition is written here, as elsewhere in the library, as `frameOperator 𝕜 x = c • LinearMap.id`.
Let `d = finrank 𝕜 E`, the dimension of the space if it is finite and `0` otherwise. Taking traces
gives `c d = ∑ i, ‖x i‖²` (`TauCeti.mul_finrank_eq_sum_norm_sq_of_frameOperator_eq_smul_id`).

In finite dimension `(∑ i, ‖x i‖²)² ≤ d ∑ i, ∑ j, ‖⟪x i, x j⟫‖²`
(`TauCeti.sq_sum_norm_sq_le_finrank_mul_sum_sum_norm_inner_sq`). In every dimension the two sides
are equal exactly when the frame operator is a multiple of the identity. So in finite dimension a
nonempty family of `n` unit vectors with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` that attains the Welch bound
`n ≤ d (1 + (n - 1) α²)`, which is the relative bound when `d α² < 1`, is a tight frame.

## Main statements

* `TauCeti.exists_frameOperator_eq_smul_id_iff`: the frame operator is a multiple of the identity
  exactly when `(∑ i, ‖x i‖²)² = d ∑ i, ∑ j, ‖⟪x i, x j⟫‖²`.
  `TauCeti.frameOperator_eq_smul_id_iff_sq_sum_norm_sq_eq` is the same with the scalar
  `(∑ i, ‖x i‖²) / d`.
* `TauCeti.frameOperator_eq_smul_id_of_card_mul_eq`: `n` unit vectors with `‖⟪x i, x j⟫‖ ≤ α` for
  `i ≠ j` and `n (1 - d α²) = d (1 - α²)` have frame operator `(n / d) I`.

## References

* J. J. Benedetto, M. Fickus, *Finite normalized tight frames*, Adv. Comput. Math. 18 (2003),
  357–385, for the frame potential `∑ i, ∑ j, ‖⟪x i, x j⟫‖²` and its minimizers.
* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.6.
-/

public section

open Module

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
  {x : ι → E}

/-- For `d = finrank 𝕜 E`, which is `0` for an infinite-dimensional space, the frame operator of a
family is `(∑ i, ‖x i‖²) / d` times the identity exactly when
`(∑ i, ‖x i‖²)² = d ∑ i, ∑ j, ‖⟪x i, x j⟫‖²`. No other multiple of the identity is possible in
positive finite dimension, see `mul_finrank_eq_sum_norm_sq_of_frameOperator_eq_smul_id`. -/
theorem frameOperator_eq_smul_id_iff_sq_sum_norm_sq_eq (x : ι → E) :
    frameOperator 𝕜 x = (((∑ i, ‖x i‖ ^ 2) / finrank 𝕜 E : ℝ) : 𝕜) • LinearMap.id ↔
      (∑ i, ‖x i‖ ^ 2) ^ 2 = finrank 𝕜 E * ∑ i, ∑ j, ‖⟪x i, x j⟫_𝕜‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with hd | hd
  · -- Both sides say that the family is zero.
    simp [hd, funext_iff, Finset.sum_sq_eq_zero_iff]
  have := FiniteDimensional.of_finrank_pos hd
  set b := stdOrthonormalBasis 𝕜 E
  set c : ℝ := (∑ i, ‖x i‖ ^ 2) / finrank 𝕜 E with hc
  -- For the matrix `A` of the family in the basis `b`, the squared entries of `A Aᴴ - c I` sum to
  -- the defect divided by `d`.
  have hsum := (b.toBasis.toMatrix x).sum_sum_norm_mul_conjTranspose_sub_smul_one_sq c
  simp only [b.designCol_toBasis_toMatrix, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.inner_map_map, Fintype.card_fin] at hsum
  rw [b.frameOperator_eq_smul_id_iff_toMatrix_mul_conjTranspose, ← RCLike.real_smul_eq_coe_smul,
    ← sub_eq_zero, ← Matrix.re_trace_mul_conjTranspose_self_eq_zero_iff,
    Matrix.re_trace_mul_conjTranspose_self, hsum, hc]
  field_simp
  constructor <;> intro h <;> linear_combination -h

/-- For `d = finrank 𝕜 E`, which is `0` for an infinite-dimensional space, the frame operator of a
family is a multiple of the identity exactly when
`(∑ i, ‖x i‖²)² = d ∑ i, ∑ j, ‖⟪x i, x j⟫‖²`. -/
theorem exists_frameOperator_eq_smul_id_iff (x : ι → E) :
    (∃ c : 𝕜, frameOperator 𝕜 x = c • LinearMap.id) ↔
      (∑ i, ‖x i‖ ^ 2) ^ 2 = finrank 𝕜 E * ∑ i, ∑ j, ‖⟪x i, x j⟫_𝕜‖ ^ 2 := by
  rw [← frameOperator_eq_smul_id_iff_sq_sum_norm_sq_eq]
  refine ⟨fun ⟨c, h⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
  have hc := mul_finrank_eq_sum_norm_sq_of_frameOperator_eq_smul_id h
  rcases eq_or_ne (finrank 𝕜 E : 𝕜) 0 with hd | hd
  · rw [hd, mul_zero, eq_comm, RCLike.ofReal_eq_zero, Finset.sum_sq_eq_zero_iff] at hc
    have hx : x = 0 := funext fun i ↦ by simpa using hc i (Finset.mem_univ i)
    simp [hx]
  · rw [RCLike.ofReal_div, ← hc, RCLike.ofReal_natCast, mul_div_cancel_right₀ _ hd, h]

/-- **Equality in the relative bound.** Let `d = finrank 𝕜 E`, which is `0` for an
infinite-dimensional space. If `n` unit vectors with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` satisfy
`n (1 - d α²) = d (1 - α²)`, then their frame operator is `n / d` times the identity. -/
theorem frameOperator_eq_smul_id_of_card_mul_eq (hx : ∀ i, ‖x i‖ = 1) {α : ℝ}
    (hxα : ∀ i j, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ ≤ α)
    (hn : (Fintype.card ι : ℝ) * (1 - finrank 𝕜 E * α ^ 2) = finrank 𝕜 E * (1 - α ^ 2)) :
    frameOperator 𝕜 x = ((Fintype.card ι : 𝕜) / finrank 𝕜 E) • LinearMap.id := by
  rcases Nat.eq_zero_or_pos (finrank 𝕜 E) with hd | hd
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by simpa [hd] using hn)
    simp [hd, Subsingleton.elim x 0]
  have := FiniteDimensional.of_finrank_pos hd
  have hle := sq_sum_norm_sq_le_finrank_mul_sum_sum_norm_inner_sq (𝕜 := 𝕜) x
  have hge := mul_le_mul_of_nonneg_left
    (sum_sum_norm_inner_sq_le_of_norm_inner_le (fun i ↦ (hx i).le) hxα)
    (Nat.cast_nonneg (α := ℝ) (finrank 𝕜 E))
  have h := (frameOperator_eq_smul_id_iff_sq_sum_norm_sq_eq (𝕜 := 𝕜) x).2 <|
    hle.antisymm <| hge.trans_eq <| by
      simp only [hx, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linear_combination -(Fintype.card ι : ℝ) * hn
  simpa [hx] using h

/-- **Equality in the relative bound implies spanning.** A nonempty finite family of `n` unit
vectors with `‖⟪x i, x j⟫‖ ≤ α` for `i ≠ j` satisfying `n (1 - d α²) = d (1 - α²)` (where
`d = finrank 𝕜 E`) spans the ambient space `E`. -/
theorem span_range_eq_top_of_card_mul_eq [Nonempty ι] (hx : ∀ i, ‖x i‖ = 1) {α : ℝ}
    (hxα : ∀ i j, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ ≤ α)
    (hn : (Fintype.card ι : ℝ) * (1 - finrank 𝕜 E * α ^ 2) = finrank 𝕜 E * (1 - α ^ 2)) :
    Submodule.span 𝕜 (Set.range x) = ⊤ := by
  have hd : finrank 𝕜 E ≠ 0 := by
    rintro hd
    simp [hd] at hn
  exact span_range_eq_top_of_frameOperator_eq_smul_id
    (div_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 hd))
    (frameOperator_eq_smul_id_of_card_mul_eq hx hxα hn)

end TauCeti
