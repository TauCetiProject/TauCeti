/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup

/-!
# The weighted max norm

For weights `ξ : ι → ℝ` on a finite set of coordinates `ι`, the **weighted max norm**
`TauCeti.weightedMaxNorm ξ x = max_i |x i| / |ξ i|` of `x : ι → ℝ` is the sup norm of the vector
`x / ξ`. It is a seminorm, and a norm when no weight is `0`. For `ξ = 1` it is the sup norm, in
which the Bellman operators of discounted problems contract.

## Main definitions

* `TauCeti.weightedMaxNorm`: the weighted max norm `max_i |x i| / |ξ i|`.

## Main results

* `TauCeti.weightedMaxNorm_add_le`, `TauCeti.weightedMaxNorm_smul_right`,
  `TauCeti.weightedMaxNorm_zero`, `TauCeti.weightedMaxNorm_neg`: the weighted max norm is a
  seminorm.
* `TauCeti.weightedMaxNorm_eq_zero_iff`: for weights with no zero entry, it is a norm.
* `TauCeti.weightedMaxNorm_le_iff`, `TauCeti.abs_apply_le_mul_weightedMaxNorm`: the weighted max
  norm bounds the coordinates.
* `TauCeti.weightedMaxNorm_le_mul_norm`, `TauCeti.norm_le_weightedMaxNorm_mul`: comparison with
  the sup norm.
* `TauCeti.weightedMaxNorm_eq_weightedSup`: for positive weights, the weighted max norm is the
  seminorm `Seminorm.weightedSup` of the coordinate projections.
-/

public section

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The **weighted max norm** `max_i |x i| / |ξ i|` of `x : ι → ℝ` for the weights `ξ`: the sup
norm of the vector `x / ξ`. It is a norm when no weight is `0`; for `ξ = 1` it is the sup
norm. -/
noncomputable def weightedMaxNorm (ξ x : ι → ℝ) : ℝ :=
  ‖x / ξ‖

/-- The weighted max norm is the sup norm of `x / ξ`. -/
theorem weightedMaxNorm_def (ξ x : ι → ℝ) : weightedMaxNorm ξ x = ‖x / ξ‖ :=
  (rfl)

/-- The weighted max norm is nonnegative. -/
@[simp]
theorem weightedMaxNorm_nonneg (ξ x : ι → ℝ) : 0 ≤ weightedMaxNorm ξ x :=
  norm_nonneg _

/-- For `ξ = 1` the weighted max norm is the sup norm. -/
@[simp]
theorem weightedMaxNorm_one (x : ι → ℝ) : weightedMaxNorm 1 x = ‖x‖ := by
  rw [weightedMaxNorm_def, div_one]

/-- The weighted max norm of `0` is `0`. -/
@[simp]
theorem weightedMaxNorm_zero (ξ : ι → ℝ) : weightedMaxNorm ξ 0 = 0 := by
  rw [weightedMaxNorm_def, show (0 : ι → ℝ) / ξ = 0 from funext fun i ↦ zero_div (ξ i), norm_zero]

/-- The weighted max norm is invariant under negation. -/
@[simp]
theorem weightedMaxNorm_neg (ξ x : ι → ℝ) : weightedMaxNorm ξ (-x) = weightedMaxNorm ξ x := by
  rw [weightedMaxNorm_def, weightedMaxNorm_def, neg_div, norm_neg]

/-- The weighted max norm of a difference is symmetric. -/
theorem weightedMaxNorm_sub_comm (ξ x y : ι → ℝ) :
    weightedMaxNorm ξ (x - y) = weightedMaxNorm ξ (y - x) := by
  rw [← neg_sub, weightedMaxNorm_neg]

/-- For weights with no zero entry, the weighted max norm is a norm: it vanishes only at `0`. -/
theorem weightedMaxNorm_eq_zero_iff {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) {x : ι → ℝ} :
    weightedMaxNorm ξ x = 0 ↔ x = 0 := by
  rw [weightedMaxNorm_def, norm_eq_zero, funext_iff, funext_iff]
  exact forall_congr' fun i ↦ div_eq_zero_iff.trans (or_iff_left (hξ i))

/-- Scaling the weights by `c` divides the weighted max norm by `|c|`. -/
theorem weightedMaxNorm_smul_left (c : ℝ) (ξ x : ι → ℝ) :
    weightedMaxNorm (c • ξ) x = weightedMaxNorm ξ x / |c| := by
  have h : x / c • ξ = c⁻¹ • (x / ξ) := funext fun i ↦ by
    simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [weightedMaxNorm_def, weightedMaxNorm_def, h, norm_smul, Real.norm_eq_abs, abs_inv,
    inv_mul_eq_div]

/-- The weighted max norm is homogeneous. -/
theorem weightedMaxNorm_smul_right (ξ : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    weightedMaxNorm ξ (c • x) = |c| * weightedMaxNorm ξ x := by
  rw [weightedMaxNorm_def, weightedMaxNorm_def, smul_div_assoc, norm_smul, Real.norm_eq_abs]

/-- The triangle inequality for the weighted max norm. -/
theorem weightedMaxNorm_add_le (ξ x y : ι → ℝ) :
    weightedMaxNorm ξ (x + y) ≤ weightedMaxNorm ξ x + weightedMaxNorm ξ y := by
  have h : (x + y) / ξ = x / ξ + y / ξ := funext fun i ↦ add_div (x i) (y i) (ξ i)
  rw [weightedMaxNorm_def, weightedMaxNorm_def, weightedMaxNorm_def, h]
  exact norm_add_le _ _

/-- For weights with no zero entry, `weightedMaxNorm ξ x ≤ D` with `0 ≤ D` exactly when
`|x i| ≤ |ξ i| * D` for every coordinate `i`. -/
theorem weightedMaxNorm_le_iff {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) {x : ι → ℝ} {D : ℝ}
    (hD : 0 ≤ D) : weightedMaxNorm ξ x ≤ D ↔ ∀ i, |x i| ≤ |ξ i| * D := by
  rw [weightedMaxNorm_def, pi_norm_le_iff_of_nonneg hD]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.div_apply, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 (hξ i)), mul_comm]

/-- A coordinate is bounded by its weight times the weighted max norm. -/
theorem abs_apply_le_mul_weightedMaxNorm {ξ : ι → ℝ} {i : ι} (hξ : ξ i ≠ 0) (x : ι → ℝ) :
    |x i| ≤ |ξ i| * weightedMaxNorm ξ x := by
  have h := norm_le_pi_norm (x / ξ) i
  rw [Pi.div_apply, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 hξ)] at h
  rw [weightedMaxNorm_def, mul_comm]
  exact h

/-- The weighted max norm of the weights themselves is `1`. -/
theorem weightedMaxNorm_self [Nonempty ι] {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) :
    weightedMaxNorm ξ ξ = 1 := by
  have h : ξ / ξ = 1 := funext fun i ↦ div_self (hξ i)
  rw [weightedMaxNorm_def, h, norm_one]

/-- The weighted max norm is at most the sup norm times the sup norm of the inverse weights. -/
theorem weightedMaxNorm_le_mul_norm (ξ x : ι → ℝ) : weightedMaxNorm ξ x ≤ ‖x‖ * ‖ξ⁻¹‖ := by
  rw [weightedMaxNorm_def, div_eq_mul_inv]
  exact norm_mul_le _ _

/-- For weights with no zero entry, the sup norm is at most the weighted max norm times the sup
norm of the weights. -/
theorem norm_le_weightedMaxNorm_mul {ξ : ι → ℝ} (hξ : ∀ i, ξ i ≠ 0) (x : ι → ℝ) :
    ‖x‖ ≤ weightedMaxNorm ξ x * ‖ξ‖ := by
  have h : x = x / ξ * ξ := funext fun i ↦ (div_mul_cancel₀ (x i) (hξ i)).symm
  conv_lhs => rw [h]
  exact norm_mul_le _ _

/-- For positive weights, the weighted max norm is the seminorm `Seminorm.weightedSup` of the
coordinate projections: the best constant `C ≥ 0` in the estimates `|x i| ≤ C * ξ i`. -/
theorem weightedMaxNorm_eq_weightedSup {ξ : ι → ℝ} (hξ : ∀ i, 0 < ξ i) (x : ι → ℝ) :
    weightedMaxNorm ξ x = Seminorm.weightedSup (fun i ↦ LinearMap.proj (R := ℝ) i) ξ hξ x := by
  have hle (y : ι → ℝ) (i : ι) : ‖LinearMap.proj (R := ℝ) i y‖ ≤ weightedMaxNorm ξ y * ξ i := by
    rw [LinearMap.proj_apply, Real.norm_eq_abs, mul_comm, ← abs_of_pos (hξ i)]
    exact abs_apply_le_mul_weightedMaxNorm (hξ i).ne' y
  refine le_antisymm ((weightedMaxNorm_le_iff (fun i ↦ (hξ i).ne') (apply_nonneg _ _)).2
    fun i ↦ ?_) (Seminorm.weightedSup_le _ _ _ (weightedMaxNorm_nonneg _ _) (hle x))
  have h := Seminorm.norm_le_weightedSup _ ξ hξ (fun y ↦ ⟨_, hle y⟩) x i
  rwa [LinearMap.proj_apply, Real.norm_eq_abs, mul_comm, ← abs_of_pos (hξ i)] at h

end TauCeti
