/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Scalar multiplication as a change of measure in Lᵖ

For a finite exponent, multiplying a function by a measurable scalar coefficient
is equivalent in Lᵖ seminorm to weighting the measure by the coefficient's extended norm
to that exponent. This permits approximation in weighted spaces without dividing
by a coefficient, including on its zero set.

Let `0 < p < ∞`, let `w` be an almost everywhere measurable weight with values in `ℝ≥0∞`, and let
`f` be almost everywhere strongly measurable for the measure with density `w`. Then the `p`-th power
of the weighted seminorm of `f` is the integral of `‖f‖ₑ ^ p * w`
(`MeasureTheory.lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow`). So, for weights and
functions with these properties, a bound between two weighted seminorms, possibly on different
spaces, is a bound between two such integrals
(`MeasureTheory.eLpNorm_withDensity_le_mul_iff_lintegral_rpow`). For finitely many functions `f i`
and coefficients `c i` in `ℝ≥0∞`, the integral of `(∑ i, c i * ‖f i‖ₑ ^ p) * w` is the corresponding
combination of the `p`-th powers of the weighted seminorms
(`MeasureTheory.lintegral_finsetSum_rpow_enorm_mul_eq`). So bounds between the weighted seminorms of
single functions give the bound between the integrals of such sums
(`MeasureTheory.lintegral_finsetSum_rpow_enorm_mul_le`).

For `p = 1`, the seminorm for the image by a map `g` of a measure with density `w` is the integral
`∫⁻ x, w x * ‖f (g x)‖ₑ ∂μ` (`MeasureTheory.eLpNorm_one_map_withDensity`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α 𝕜 ε : Type*} [MeasurableSpace α]
  [TopologicalSpace 𝕜] [ContinuousENorm 𝕜] [TopologicalSpace ε] [ContinuousENorm ε]
  [SMul 𝕜 ε] [ContinuousSMul 𝕜 ε] [ENormSMulClass 𝕜 ε]
  {μ : Measure α} {p : ℝ≥0∞}

/-- Scalar multiplication by a coefficient `w` is a change of measure with density `‖w‖ₑ^p`.
The coefficient may vanish; neither function needs finite Lᵖ norm. For multiplication in a
normed division ring, take `ε = 𝕜` and rewrite `w • f` with `smul_eq_mul`. -/
theorem eLpNorm_smul_eq_eLpNorm_withDensity {w : α → 𝕜} {f : α → ε}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f μ) (hp : p ≠ ∞) :
    eLpNorm (w • f) p μ =
      eLpNorm f p (μ.withDensity fun x ↦ ‖w x‖ₑ ^ p.toReal) := by
  have hfw := hf.mono_ac (withDensity_absolutelyContinuous μ fun x ↦ ‖w x‖ₑ ^ p.toReal)
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero (hw.smul hf), eLpNorm_exponent_zero hfw]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (hw.smul hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp hfw,
    lintegral_withDensity_eq_lintegral_mul₀ (hw.eNorm.pow_const _) (hf.eNorm.pow_const _)]
  congr 1
  apply lintegral_congr
  intro x
  simp [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]

/-- The `L¹` seminorm of `f` for the image by `g` of the measure with density `w` is the integral of
`w * ‖f ∘ g‖ₑ`. -/
theorem eLpNorm_one_map_withDensity {β : Type*} [MeasurableSpace β] {w : α → ℝ≥0∞} {g : α → β}
    {f : β → ε} (hw : AEMeasurable w μ) (hg : AEMeasurable g (μ.withDensity w))
    (hf : AEStronglyMeasurable f ((μ.withDensity w).map g)) :
    eLpNorm f 1 ((μ.withDensity w).map g) = ∫⁻ x, w x * ‖f (g x)‖ₑ ∂μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf, lintegral_map' hf.eNorm hg]
  exact lintegral_withDensity_eq_lintegral_mul₀' hw (hf.comp_aemeasurable hg).eNorm

/-- For `0 < r < ∞` and an a.e.-measurable weight `w`, the integral of `‖f‖ₑ ^ r * w` is the `r`-th
power of the `Lʳ` seminorm of the a.e. strongly measurable function `f` for `μ.withDensity w`. -/
theorem lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow {w : α → ℝ≥0∞} {f : α → ε} {r : ℝ}
    (hw : AEMeasurable w μ) (hf : AEStronglyMeasurable f (μ.withDensity w)) (hr : 0 < r) :
    ∫⁻ x, ‖f x‖ₑ ^ r * w x ∂μ = eLpNorm f (.ofReal r) (μ.withDensity w) ^ r := by
  have h := lintegral_rpow_enorm_eq_eLpNorm_rpow (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hf
  rw [ENNReal.toReal_ofReal hr.le] at h
  rw [← h, lintegral_withDensity_eq_lintegral_mul₀' hw (hf.eNorm.pow_const r)]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- Let `0 < r < ∞`, let `v` and `w` be almost everywhere measurable weights, and let `f` and `g` be
almost everywhere strongly measurable for the measures with densities `v` and `w`. Then a bound with
constant `C` between the `Lʳ` seminorms of `g` and `f` for these weighted measures is a bound with
constant `C ^ r` between the integrals of the `r`-th powers of their extended norms against the
weights. -/
theorem eLpNorm_withDensity_le_mul_iff_lintegral_rpow {β ε' : Type*} [MeasurableSpace β]
    [TopologicalSpace ε'] [ContinuousENorm ε'] {ν : Measure β} {v : α → ℝ≥0∞} {w : β → ℝ≥0∞}
    {f : α → ε} {g : β → ε'} {r : ℝ} {C : ℝ≥0∞} (hv : AEMeasurable v μ) (hw : AEMeasurable w ν)
    (hf : AEStronglyMeasurable f (μ.withDensity v)) (hg : AEStronglyMeasurable g (ν.withDensity w))
    (hr : 0 < r) :
    eLpNorm g (.ofReal r) (ν.withDensity w) ≤ C * eLpNorm f (.ofReal r) (μ.withDensity v) ↔
      ∫⁻ y, ‖g y‖ₑ ^ r * w y ∂ν ≤ C ^ r * ∫⁻ x, ‖f x‖ₑ ^ r * v x ∂μ := by
  rw [lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hw hg hr,
    lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hv hf hr,
    ← ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.rpow_le_rpow_iff hr]

/-- For `0 < r < ∞`, an almost everywhere measurable weight `v` and functions `f i` that are almost
everywhere strongly measurable for `μ.withDensity v`, the integral of `(∑ i ∈ t, c i * ‖f i‖ₑ ^ r)`
against `v` is the combination with coefficients `c i` of the `r`-th powers of the `Lʳ` seminorms of
the `f i` for `μ.withDensity v`. The coefficients may be infinite. -/
theorem lintegral_finsetSum_rpow_enorm_mul_eq {ι : Type*} (t : Finset ι) (c : ι → ℝ≥0∞)
    {v : α → ℝ≥0∞} {f : ι → α → ε} {r : ℝ} (hv : AEMeasurable v μ)
    (hf : ∀ i ∈ t, AEStronglyMeasurable (f i) (μ.withDensity v)) (hr : 0 < r) :
    ∫⁻ x, (∑ i ∈ t, c i * ‖f i x‖ₑ ^ r) * v x ∂μ =
      ∑ i ∈ t, c i * eLpNorm (f i) (.ofReal r) (μ.withDensity v) ^ r := by
  have hm (i : ι) (hi : i ∈ t) : AEMeasurable (fun x ↦ ‖f i x‖ₑ ^ r) (μ.withDensity v) :=
    (hf i hi).eNorm.pow_const r
  calc ∫⁻ x, (∑ i ∈ t, c i * ‖f i x‖ₑ ^ r) * v x ∂μ
      = ∫⁻ x, ∑ i ∈ t, c i * ‖f i x‖ₑ ^ r ∂(μ.withDensity v) := by
        rw [lintegral_withDensity_eq_lintegral_mul₀' hv
          (Finset.aemeasurable_fun_sum t fun i hi ↦ (hm i hi).const_mul _)]
        exact lintegral_congr fun x ↦ mul_comm _ _
    _ = ∑ i ∈ t, c i * ∫⁻ x, ‖f i x‖ₑ ^ r ∂(μ.withDensity v) := by
        rw [lintegral_finsetSum' t fun i hi ↦ (hm i hi).const_mul _]
        exact Finset.sum_congr rfl fun i hi ↦ lintegral_const_mul'' _ (hm i hi)
    _ = _ := Finset.sum_congr rfl fun i hi ↦ by
        simpa only [ENNReal.toReal_ofReal hr.le] using congrArg (c i * ·)
          (lintegral_rpow_enorm_eq_eLpNorm_rpow (ENNReal.ofReal_pos.2 hr).ne'
            ENNReal.ofReal_ne_top (hf i hi))

/-- **From single weighted estimates to finite sums.** Let `0 < r < ∞`, let `v` and `w` be almost
everywhere measurable weights, and let `f i` and `g i` be almost everywhere strongly measurable for
the measures with densities `v` and `w`. If `‖g i‖_{Lʳ(w dν)} ≤ C ‖f i‖_{Lʳ(v dμ)}` for all `i ∈ t`
with `c i ≠ 0`, then the integral of `∑ i ∈ t, c i * ‖g i‖ₑ ^ r` against `w` is at most `C ^ r`
times the integral of `∑ i ∈ t, c i * ‖f i‖ₑ ^ r` against `v`. -/
theorem lintegral_finsetSum_rpow_enorm_mul_le {β ε' ι : Type*} [MeasurableSpace β]
    [TopologicalSpace ε'] [ContinuousENorm ε'] {ν : Measure β} {v : α → ℝ≥0∞} {w : β → ℝ≥0∞}
    {t : Finset ι} {c : ι → ℝ≥0∞} {f : ι → α → ε} {g : ι → β → ε'} {r : ℝ} {C : ℝ≥0∞}
    (hv : AEMeasurable v μ) (hw : AEMeasurable w ν)
    (hf : ∀ i ∈ t, AEStronglyMeasurable (f i) (μ.withDensity v))
    (hg : ∀ i ∈ t, AEStronglyMeasurable (g i) (ν.withDensity w)) (hr : 0 < r)
    (H : ∀ i ∈ t, c i ≠ 0 → eLpNorm (g i) (.ofReal r) (ν.withDensity w) ≤
      C * eLpNorm (f i) (.ofReal r) (μ.withDensity v)) :
    ∫⁻ y, (∑ i ∈ t, c i * ‖g i y‖ₑ ^ r) * w y ∂ν ≤
      C ^ r * ∫⁻ x, (∑ i ∈ t, c i * ‖f i x‖ₑ ^ r) * v x ∂μ := by
  rw [lintegral_finsetSum_rpow_enorm_mul_eq t c hw hg hr,
    lintegral_finsetSum_rpow_enorm_mul_eq t c hv hf hr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases eq_or_ne (c i) 0 with hci | hci
  · simp [hci]
  rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  gcongr
  exact H i hi hci

end MeasureTheory
