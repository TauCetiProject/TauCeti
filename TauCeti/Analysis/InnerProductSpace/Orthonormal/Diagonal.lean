/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Subspace
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Diagonal operators between orthonormal families

For orthonormal families `e` and `g` and bounded coefficients `mᵢ`, the series
`∑ mᵢ ⟪gᵢ, y⟫ eᵢ` defines a bounded operator into a complete inner product space.
Its norm is the least nonnegative upper bound of the `‖mᵢ‖`, hence zero for an empty family.

* `Orthonormal.exists_hasSum_mul_inner_smul`: for bounded coefficients `m`, the series
  `∑ mᵢ ⟪gᵢ, y⟫ eᵢ` defines a bounded operator.
* `Orthonormal.norm_le_opNorm_of_hasSum`: each `‖mᵢ‖` is at most the norm of this operator.
-/

public section

open scoped InnerProductSpace

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X]
  [SeminormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] {e : ι → X} {g : ι → Y}

section

variable [InnerProductSpace 𝕜 X]

/-- **Operators of diagonal type.** Let `e` and `g` be orthonormal families and let `m` be
coefficients with `‖mᵢ‖ ≤ c`, where `c ≥ 0`. Then the series `∑ mᵢ ⟪gᵢ, y⟫ eᵢ` converges for every
`y`, and its sum is a bounded operator of `y` of norm at most `c`. -/
theorem Orthonormal.exists_hasSum_mul_inner_smul [CompleteSpace X] (he : Orthonormal 𝕜 e)
    (hg : Orthonormal 𝕜 g) {m : ι → 𝕜} {c : ℝ} (hc : 0 ≤ c) (hm : ∀ i, ‖m i‖ ≤ c) :
    ∃ R : Y →L[𝕜] X, (∀ y, HasSum (fun i ↦ (m i * ⟪g i, y⟫_𝕜) • e i) (R y)) ∧ ‖R‖ ≤ c := by
  have hle (y : Y) (i : ι) : ‖m i * ⟪g i, y⟫_𝕜‖ ^ 2 ≤ c ^ 2 * ‖⟪g i, y⟫_𝕜‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    gcongr
    exact hm i
  have hbessel (y : Y) := (hg.inner_products_summable y).mul_left (c ^ 2)
  have hsum (y : Y) : Summable fun i ↦ (m i * ⟪g i, y⟫_𝕜) • e i :=
    (he.orthogonalFamily.summable_iff_norm_sq_summable fun i ↦ m i * ⟪g i, y⟫_𝕜).2 <|
      (hbessel y).of_nonneg_of_le (fun _ ↦ sq_nonneg _) (hle y)
  let L : Y →ₗ[𝕜] X :=
    { toFun y := ∑' i, (m i * ⟪g i, y⟫_𝕜) • e i
      map_add' y z := by
        rw [← (hsum y).tsum_add (hsum z)]
        exact tsum_congr fun i ↦ by rw [inner_add_right, mul_add, add_smul]
      map_smul' a y := by
        rw [RingHom.id_apply, ← tsum_const_smul'' a]
        exact tsum_congr fun i ↦ by rw [inner_smul_right, smul_smul, mul_left_comm] }
  have hL (y : Y) : ‖L y‖ ≤ c * ‖y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hnorm := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero
      (TauCeti.pairwise_inner_smul_eq_zero he.2 fun i ↦ m i * ⟪g i, y⟫_𝕜) (hsum y).hasSum
    simp only [norm_smul, he.1, mul_one] at hnorm
    calc ‖L y‖ ^ 2 ≤ ∑' i, c ^ 2 * ‖⟪g i, y⟫_𝕜‖ ^ 2 := hasSum_le (hle y) hnorm (hbessel y).hasSum
      _ = c ^ 2 * ∑' i, ‖⟪g i, y⟫_𝕜‖ ^ 2 := tsum_mul_left
      _ ≤ c ^ 2 * ‖y‖ ^ 2 := by gcongr; exact hg.tsum_inner_products_le y
      _ = (c * ‖y‖) ^ 2 := (mul_pow _ _ _).symm
  exact ⟨L.mkContinuous c hL, fun y ↦ (hsum y).hasSum, L.mkContinuous_norm_le hc hL⟩

end

variable [NormedSpace 𝕜 X]

/-- Let `g` be an orthonormal family. The norm of an operator `R y = ∑ mⱼ ⟪gⱼ, y⟫ eⱼ` is at least
`‖mᵢ‖` for every `i` with `‖eᵢ‖ = 1`, since `R gᵢ = mᵢ eᵢ`. -/
theorem Orthonormal.norm_le_opNorm_of_hasSum (hg : Orthonormal 𝕜 g) {m : ι → 𝕜} {R : Y →L[𝕜] X}
    (hR : ∀ y, HasSum (fun i ↦ (m i * ⟪g i, y⟫_𝕜) • e i) (R y)) {i : ι} (he : ‖e i‖ = 1) :
    ‖m i‖ ≤ ‖R‖ := by
  have hi : R (g i) = m i • e i := by
    refine (hR (g i)).unique ?_
    convert hasSum_single i fun j hj ↦ ?_ using 1
    · rw [inner_self_eq_norm_sq_to_K, hg.1]
      simp
    · rw [hg.2 hj, mul_zero, zero_smul]
  simpa [hi, norm_smul, he, hg.1] using R.le_opNorm (g i)
