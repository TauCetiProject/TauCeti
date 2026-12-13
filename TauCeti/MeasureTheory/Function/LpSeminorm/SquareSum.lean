/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Minkowski's inequality for square sums

For `2 ≤ p` and a countable family of functions `fᵢ` with values in `[0, ∞]`, the `Lᵖ` seminorm of
the pointwise `ℓ²` norm is at most the `ℓ²` norm of the `Lᵖ` seminorms:

`‖(∑ᵢ fᵢ²)^{1/2}‖_p ≤ (∑ᵢ ‖fᵢ‖_p²)^{1/2}`

(`MeasureTheory.eLpNorm_tsum_sq_rpow_le`). This is Minkowski's inequality for series
(`MeasureTheory.eLpNorm_tsum_le`) in `L^{p/2}`, applied to the squares `fᵢ²`, since
`‖g^{1/2}‖_p = ‖g‖_{p/2}^{1/2}` (`MeasureTheory.eLpNorm_rpow_inv_two`) and
`‖fᵢ²‖_{p/2} = ‖fᵢ‖_p²` (`MeasureTheory.eLpNorm_sq_div_two`). The restriction `2 ≤ p` is what
makes `p/2 ≥ 1`, so that the triangle inequality holds in `L^{p/2}`. At `p = 2` the inequality is
an equality (`MeasureTheory.eLpNorm_two_tsum_sq_rpow`): then `p/2 = 1`, and in `L¹` Tonelli's
theorem exchanges the sum with the integral, so `‖(∑ᵢ fᵢ²)^{1/2}‖₂² = ∑ᵢ ‖fᵢ‖₂²`.

The inequality interchanges a square sum with an `Lᵖ` norm. It is how square function estimates,
such as the Littlewood–Paley inequality, combine with estimates for the individual pieces.
A constant factor comes out of such a square sum (`ENNReal.tsum_mul_sq_rpow_inv_two`, and
`ENNReal.sum_mul_sq_rpow_inv_two` for finite sums), and the tails of a finite square sum tend to
`0` (`ENNReal.tendsto_tsum_indicator_compl_sq_rpow`).
-/

public section

open scoped ENNReal

namespace ENNReal

/-- A constant factor comes out of an `ℓ²` norm in `[0, ∞]`:
`(∑ᵢ (c zᵢ)²)^{1/2} = c (∑ᵢ zᵢ²)^{1/2}`. -/
theorem tsum_mul_sq_rpow_inv_two {ι : Type*} (c : ℝ≥0∞) (z : ι → ℝ≥0∞) :
    (∑' i, (c * z i) ^ 2) ^ (2⁻¹ : ℝ) = c * (∑' i, z i ^ 2) ^ (2⁻¹ : ℝ) := by
  simp_rw [mul_pow c, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero c

/-- A constant factor comes out of a finite `ℓ²` norm in `[0, ∞]`:
`(∑_{i ∈ s} (c zᵢ)²)^{1/2} = c (∑_{i ∈ s} zᵢ²)^{1/2}`. -/
theorem sum_mul_sq_rpow_inv_two {ι : Type*} (s : Finset ι) (c : ℝ≥0∞) (z : ι → ℝ≥0∞) :
    (∑ i ∈ s, (c * z i) ^ 2) ^ (2⁻¹ : ℝ) = c * (∑ i ∈ s, z i ^ 2) ^ (2⁻¹ : ℝ) := by
  rw [← Finset.tsum_subtype, ← Finset.tsum_subtype]
  exact tsum_mul_sq_rpow_inv_two c fun i : s ↦ z i

open Filter Topology in
/-- The tail `(∑_{i ∉ s} aᵢ²)^{1/2}` of the `ℓ²` norm of a square-summable family in `[0, ∞]` tends
to `0` as the finite set `s` grows. -/
theorem tendsto_tsum_indicator_compl_sq_rpow {ι : Type*} {a : ι → ℝ≥0∞}
    (ha : ∑' i, a i ^ 2 ≠ ∞) :
    Tendsto (fun s : Finset ι ↦ (∑' i, ((s : Set ι)ᶜ).indicator a i ^ 2) ^ (2⁻¹ : ℝ)) atTop
      (𝓝 0) := by
  have hind (A : Set ι) (i : ι) : A.indicator a i ^ 2 = A.indicator (fun i ↦ a i ^ 2) i := by
    by_cases h : i ∈ A <;> simp [h]
  have h0 : Tendsto (fun s : Finset ι ↦ ∑' i, ((s : Set ι)ᶜ).indicator a i ^ 2) atTop (𝓝 0) :=
    (ENNReal.tendsto_tsum_compl_atTop_zero ha).congr fun s ↦ by
      simp_rw [hind]
      exact tsum_subtype ((s : Set ι)ᶜ) fun i ↦ a i ^ 2
  have h := ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0).comp h0
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

end ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The `Lᵖ` seminorm of a square root is the square root of the `L^{p/2}` seminorm. -/
theorem eLpNorm_rpow_inv_two {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ g x ^ (2⁻¹ : ℝ)) p μ = eLpNorm g (p / 2) μ ^ (2⁻¹ : ℝ) := by
  have h := eLpNorm_eNorm_rpow g (p := p) hg.aestronglyMeasurable (by norm_num : (0 : ℝ) < 2⁻¹)
  simp only [eNorm_eq_self] at h
  rw [h, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← div_eq_mul_inv]

/-- The `L^{p/2}` seminorm of a square is the square of the `Lᵖ` seminorm. -/
theorem eLpNorm_sq_div_two {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ g x ^ 2) (p / 2) μ = eLpNorm g p μ ^ 2 := by
  have h := eLpNorm_eNorm_rpow g (p := p / 2) hg.aestronglyMeasurable two_pos
  simp only [eNorm_eq_self, ENNReal.rpow_two] at h
  rw [h, ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel (by simp) (by simp)]

/-- **Minkowski's inequality for square sums.** For `2 ≤ p`, the `Lᵖ` seminorm of the pointwise
`ℓ²` norm `(∑ᵢ fᵢ²)^{1/2}` of a countable family of almost everywhere measurable functions with
values in `[0, ∞]` is at most the `ℓ²` norm of their `Lᵖ` seminorms. -/
theorem eLpNorm_tsum_sq_rpow_le {ι : Type*} [Countable ι] {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) {p : ℝ≥0∞} (hp : 2 ≤ p) :
    eLpNorm (fun x ↦ (∑' i, f i x ^ 2) ^ (2⁻¹ : ℝ)) p μ ≤
      (∑' i, eLpNorm (f i) p μ ^ 2) ^ (2⁻¹ : ℝ) := by
  have hf2 (i : ι) : AEMeasurable (fun x ↦ f i x ^ 2) μ := (hf i).pow_const 2
  have hp2 : 1 ≤ p / 2 := by
    rwa [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
  rw [eLpNorm_rpow_inv_two (AEMeasurable.tsum hf2)]
  gcongr
  calc eLpNorm (fun x ↦ ∑' i, f i x ^ 2) (p / 2) μ
      ≤ ∑' i, eLpNorm (fun x ↦ f i x ^ 2) (p / 2) μ := eLpNorm_tsum_le hf2 hp2
    _ = ∑' i, eLpNorm (f i) p μ ^ 2 := by simp_rw [eLpNorm_sq_div_two (hf _)]

/-- **Square sums in `L²`.** At `p = 2` Minkowski's inequality for square sums is an equality: the
`L²` seminorm of the pointwise `ℓ²` norm `(∑ᵢ fᵢ²)^{1/2}` of a countable family of almost
everywhere measurable functions with values in `[0, ∞]` is the `ℓ²` norm of their `L²`
seminorms. -/
theorem eLpNorm_two_tsum_sq_rpow {ι : Type*} [Countable ι] {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) :
    eLpNorm (fun x ↦ (∑' i, f i x ^ 2) ^ (2⁻¹ : ℝ)) 2 μ =
      (∑' i, eLpNorm (f i) 2 μ ^ 2) ^ (2⁻¹ : ℝ) := by
  have hf2 (i : ι) : AEMeasurable (fun x ↦ f i x ^ 2) μ := (hf i).pow_const 2
  have h21 : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top
  -- The `L¹` seminorm of a function with values in `[0, ∞]` is its integral, and Tonelli's
  -- theorem exchanges the integral with the sum.
  have h1 {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) : eLpNorm g 1 μ = ∫⁻ x, g x ∂μ := by
    simp [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  rw [eLpNorm_rpow_inv_two (AEMeasurable.tsum hf2), h21, h1 (AEMeasurable.tsum hf2),
    lintegral_tsum hf2]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [← h1 (hf2 i), ← h21, eLpNorm_sq_div_two (hf i)]

namespace Lp

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Countable ι]

/-- **Square functions in `L²`.** The `L²` norm of the pointwise `ℓ²` norm `(∑ᵢ ‖gᵢ‖²)^{1/2}` of a
countable family of `L²` functions is the `ℓ²` norm `(∑ᵢ ‖gᵢ‖₂²)^{1/2}` of their `L²` norms. -/
theorem eLpNorm_two_tsum_eNorm_sq_rpow (g : ι → Lp E 2 μ) :
    eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2 μ = (∑' i, ‖g i‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  rw [eLpNorm_two_tsum_sq_rpow fun i ↦ (Lp.aestronglyMeasurable (g i)).eNorm]
  simp_rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), Lp.eNorm_def]

/-- **Square functions in `L²` with a given square sum.** If the squared `L²` norms of a countable
family of `L²` functions sum to `a`, the pointwise `ℓ²` norm `(∑ᵢ ‖gᵢ‖²)^{1/2}` has `L²` norm
`a^{1/2}`. -/
theorem eLpNorm_two_tsum_eNorm_sq_rpow_of_hasSum {g : ι → Lp E 2 μ} {a : ℝ}
    (h : HasSum (fun i ↦ ‖g i‖ ^ 2) a) :
    eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2 μ = ENNReal.ofReal a ^ (2⁻¹ : ℝ) := by
  rw [eLpNorm_two_tsum_eNorm_sq_rpow, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Square functions in `L²`, real form.** The square of the `L²` norm of the pointwise `ℓ²` norm
`(∑ᵢ ‖gᵢ‖²)^{1/2}` of a countable family of `L²` functions is `∑ᵢ ‖gᵢ‖₂²`. When the sum diverges
both sides are `0`. -/
theorem toReal_eLpNorm_two_tsum_eNorm_sq_rpow_sq (g : ι → Lp E 2 μ) :
    (eLpNorm (fun x ↦ (∑' i, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) 2 μ).toReal ^ 2 = ∑' i, ‖g i‖ ^ 2 := by
  rw [eLpNorm_two_tsum_eNorm_sq_rpow, ← ENNReal.toReal_rpow,
    ENNReal.tsum_toReal_eq fun i ↦ ENNReal.pow_ne_top eNorm_ne_top]
  simp only [ENNReal.toReal_pow, toReal_eNorm]
  exact_mod_cast Real.rpow_inv_natCast_pow (tsum_nonneg fun i ↦ sq_nonneg ‖g i‖) two_ne_zero

end Lp

end MeasureTheory
