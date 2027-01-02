/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.Sobolev.BesselPotential.PrescribedFourier

/-!
# The indicator of an interval in the Sobolev spaces `H^s(ℝ)`

The indicator `1_{[a, b]}` of a compact interval with `a < b` lies in the Bessel-potential space
`H^s(ℝ)` exactly when `s < 1 / 2` (`TauCeti.memSobolev_indicator_Icc_iff`). In particular it is
not in `H^{1,2}(ℝ)`, matching the absence of a weak derivative in `L²`: its distributional
derivative is `δ_a - δ_b`. For `s > 1 / 2` the exclusion also follows from the embedding of
`H^s(ℝ)` in the continuous functions; the Fourier computation below also reaches the border case
`s = 1 / 2`, where that embedding fails.

Both halves are read off the Fourier transform. A tempered distribution `u` lies in `H^s` when
`⟨ξ⟩ ^ s 𝓕 u` is square integrable, `⟨ξ⟩ = (1 + |ξ| ^ 2) ^ (1 / 2)`, and the Fourier transform of
`1_{[a, b]}` has modulus `(b - a) |sinc (π (b - a) ξ)|`, which decays like `1 / |ξ|`.

* **Below `1 / 2`.** A translation by `h` changes `1_{[a, b]}` by at most `2 |h|` in `L¹`, since
  its total variation is the perimeter `2` of the interval
  (`TauCeti.lintegral_enorm_comp_add_sub_le_mul_totalVariationOn`, `TauCeti.Real.perimeter_Ioo`).
  This `L¹` modulus of continuity places it in `H^s` for every `s < 1 - 1 / 2`
  (`TemperedDistribution.memSobolev_toL1_of_integral_norm_sub_le`).
* **At `1 / 2`.** The square of `⟨ξ⟩ ^ (1 / 2)` times the Fourier transform is at least
  `|ξ| (b - a) ^ 2 sinc² (π (b - a) ξ)`, which is not integrable
  (`TauCeti.not_integrable_abs_mul_norm_fourier_indicator_Icc_sq`). So
  `1_{[a, b]} ∉ H^{1 / 2}(ℝ)`, and the spaces `H^s` decrease in `s`.

## References

* G. B. Folland, *Real Analysis*, 2nd ed., §9.3 (the spaces `H_s` through the Fourier
  transform).
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real SchwartzMap FourierTransform

namespace TauCeti

/-- The `L²` class of the real indicator of `[a, b]`, read in `ℂ`, is the tempered distribution of
the integrable complex indicator. -/
private theorem toTemperedDistribution_ofRealCLM_compLp_indicatorConstLp_Icc {a b : ℝ}
    (hf : Integrable ((Icc a b).indicator (1 : ℝ → ℂ))) :
    (Complex.ofRealCLM.compLp (indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b))
      measure_Icc_lt_top.ne (1 : ℝ) : Lp ℝ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
      ((hf.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  rw [Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (indicatorConstLp 2
      (measurableSet_Icc (a := a) (b := b)) measure_Icc_lt_top.ne (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := measurableSet_Icc (a := a) (b := b))
      (hμs := measure_Icc_lt_top.ne) (c := (1 : ℝ)),
    hf.coeFn_toL1] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases hx : x ∈ Icc a b <;> simp [hx]

/-- **Below the threshold.** For `s < 1 / 2` the indicator of `[a, b]` lies in `H^s(ℝ)`: its
`L¹` modulus of continuity is at most `2 |h|`, the perimeter of the interval times `|h|`. -/
private theorem memSobolev_toL1_indicator_Icc {a b s : ℝ} (hab : a < b)
    (hf : Integrable ((Icc a b).indicator (1 : ℝ → ℂ))) (hs : s < 1 / 2) :
    TemperedDistribution.MemSobolev s 2 ((hf.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  set u : ℝ → ℝ := (Icc a b).indicator 1
  have hu : Integrable u :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  -- The total variation of `u` is the perimeter `2` of the interval.
  have hvar : totalVariationOn volume ⊤ u = 2 := by
    rw [← perimeter_def, perimeter_congr_ae (Ioo_ae_eq_Icc.filter_mono ae_restrict_le).symm,
      Real.perimeter_Ioo hab]
  have hfu : (Icc a b).indicator (1 : ℝ → ℂ) = fun x ↦ (u x : ℂ) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [u, hx]
  refine TemperedDistribution.memSobolev_toL1_of_integral_norm_sub_le _ (C := 2) (α := 1)
    (fun h _ ↦ ?_) (by rw [Module.finrank_self, Nat.cast_one]; linarith)
  have hmeas : AEStronglyMeasurable (fun x ↦ u (x + h) - u x) volume :=
    ((hu.comp_add_right h).sub hu).aestronglyMeasurable
  have hle := lintegral_enorm_comp_add_sub_le_mul_totalVariationOn hu.locallyIntegrable h
  rw [hvar] at hle
  calc ∫ x, ‖(Icc a b).indicator (1 : ℝ → ℂ) (x + h) - (Icc a b).indicator 1 x‖
      = ∫ x, ‖u (x + h) - u x‖ := by
        simp only [hfu, ← Complex.ofReal_sub, Complex.norm_real]
    _ = (∫⁻ x, ‖u (x + h) - u x‖ₑ).toReal := integral_norm_eq_lintegral_eNorm hmeas
    _ ≤ (‖h‖ₑ * 2).toReal := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) hle
    _ = 2 * ‖h‖ ^ (1 : ℝ) := by simp [mul_comm]

/-- **At the threshold.** The indicator of `[a, b]` does not lie in `H^{1/2}(ℝ)`: the square of
`⟨ξ⟩ ^ (1 / 2)` times its Fourier transform is at least `|ξ|` times the squared modulus of that
transform, which is not integrable. -/
private theorem not_memSobolev_toL1_indicator_Icc_one_half {a b : ℝ} (hab : a < b)
    (hf : Integrable ((Icc a b).indicator (1 : ℝ → ℂ))) :
    ¬ TemperedDistribution.MemSobolev (1 / 2) 2
      ((hf.toL1 _ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  intro hmem
  refine not_integrable_abs_mul_norm_fourier_indicator_Icc_sq hab <|
    (((TemperedDistribution.memSobolev_toL1_iff_memLp_fourier hf).1 hmem).integrable_norm_pow
      two_ne_zero).mono' ?_ (.of_forall fun ξ ↦ ?_)
  · exact (continuous_abs.mul (hf.continuous_fourier.norm.pow 2)).aestronglyMeasurable
  · have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    -- `|ξ| ≤ ⟨ξ⟩ = ((1 + ξ²) ^ (1 / 4)) ^ 2`.
    have hξ : |ξ| ≤ ((1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2)) ^ 2 :=
      calc |ξ| ≤ √(1 + ‖ξ‖ ^ 2) := Real.abs_le_sqrt (by simp)
        _ = ((1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2)) ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hpos.le]
          norm_num
    rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow,
      Real.norm_of_nonneg (by positivity)]
    gcongr

/-- **The indicator of an interval in the Sobolev scale.** For `a < b`, the indicator of
`[a, b]` lies in the Bessel-potential space `H^{s,2}(ℝ)` exactly when `s < 1 / 2`. In particular
it is not in `H^{1,2}(ℝ)`: its distributional derivative `δ_a - δ_b` is not a function. -/
theorem memSobolev_indicator_Icc_iff {a b s : ℝ} (hab : a < b) :
    TemperedDistribution.MemSobolev s 2 (Complex.ofRealCLM.compLp (indicatorConstLp 2
      (measurableSet_Icc (a := a) (b := b)) measure_Icc_lt_top.ne (1 : ℝ) :
        Lp ℝ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) ↔ s < 1 / 2 := by
  have hf : Integrable ((Icc a b).indicator (1 : ℝ → ℂ)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  rw [toTemperedDistribution_ofRealCLM_compLp_indicatorConstLp_Icc hf]
  exact ⟨fun h ↦ lt_of_not_ge fun hs ↦
    not_memSobolev_toL1_indicator_Icc_one_half hab hf (h.mono hs),
    memSobolev_toL1_indicator_Icc hab hf⟩

end TauCeti
