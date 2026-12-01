/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Equation
public import TauCeti.Probability.Renewal.Intensity
import TauCeti.Probability.Independence.InfinitePi

/-!
# The renewal measure of exponential increments

For the exponential law `F = nnrealExpMeasure r` of rate `r` on `ℝ≥0`, the renewal measure
`U = ∑ n, F^{∗n}` is explicit: once the artificial point mass `δ₀ = F^{∗0}` is removed, what
remains is `r` times Lebesgue measure on the half-line,

`U - δ₀ = F ∗ U = r • nnvolume`,   so   `U = δ₀ + r • nnvolume`.

Consequently the renewal function is linear, `m(t) = r * t`, so its increments
`m(t + h) - m(t) = r * h` do not depend on `t`. The convolution of a forcing function `h`
against `U - δ₀` is `r ∫₀ᵗ h`, and it converges to `r ∫₀^∞ h` for every forcing that is
integrable on the half-line, monotone or not.

These are the measure-level forms of the expected-count identities of
`TauCeti.Probability.Renewal.Exponential.Basic` and of the intensity identity
`TauCeti.Probability.bind_renewalArrivalMeasure_of_expMeasure`: the proof realizes the
exponential increments on the canonical product space and identifies the intensity of the
arrival measure in two ways. A zero rate is allowed. Then `nnrealExpMeasure 0 = 0`, the
renewal measure is `δ₀`, and both sides vanish once `δ₀` is removed.

## Main statements

* `TauCeti.Probability.renewalMeasure_sub_dirac_nnrealExpMeasure`: `U - δ₀ = r • nnvolume`.
* `TauCeti.Probability.renewalMeasure_nnrealExpMeasure`: `U = δ₀ + r • nnvolume`.
* `TauCeti.Probability.renewalFunction_nnrealExpMeasure`: `m(t) = r * t`.
* `TauCeti.Probability.renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure`: the convolution
  of a forcing `h` against `U - δ₀` is `r * ∫ x in 0..t, h x.toNNReal`.
* `TauCeti.Probability.tendsto_renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure`: the
  exact key renewal limit `r * ∫ x in Ioi 0, h x.toNNReal`, with no monotonicity or sign
  hypothesis on `h`.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  2nd edition, Wiley, 1971, Chapter XI, §1 and §3.
* V. Tassion, *Applied Stochastic Processes*, ETH Zürich lecture notes (2025), Chapters 5 and 6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- **The renewal measure of exponential increments without its initial atom.** For the
exponential law of rate `r` on `ℝ≥0`, `F ∗ U = U - δ₀` is `r` times Lebesgue measure on the
half-line. This includes the zero rate, where `F = 0`. -/
theorem conv_renewalMeasure_nnrealExpMeasure (r : ℝ≥0) :
    nnrealExpMeasure r ∗ (nnrealExpMeasure r).renewalMeasure = (r : ℝ≥0∞) • nnvolume := by
  rcases eq_zero_or_pos r with rfl | hr
  · simp [nnrealExpMeasure_def]
  have := isProbabilityMeasure_nnrealExpMeasure (NNReal.coe_pos.mpr hr)
  -- Realize the increments on the canonical product space and compute the arrival intensity.
  let P := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r
  have hT (n : ℕ) : Measurable fun ω : ℕ → ℝ≥0 ↦ ω n := measurable_pi_apply n
  have hindep : iIndepFun (fun n (ω : ℕ → ℝ≥0) ↦ ω n) P := iIndepFun_eval_infinitePi _
  have hlaw (n : ℕ) : HasLaw (fun ω : ℕ → ℝ≥0 ↦ ω n) (nnrealExpMeasure r) P :=
    ⟨(hT n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have h := bind_renewalArrivalMeasure hT hindep fun n ↦ (hlaw n).identDistrib (hlaw 0)
  rw [(hlaw 0).map_eq] at h
  rw [← h, bind_renewalArrivalMeasure_of_expMeasure hT hindep
    fun n ↦ hasLaw_nnrealExpMeasure_iff.mp (hlaw n)]

/-- **The renewal measure of exponential increments, minus the artificial arrival.** For
the exponential law of rate `r`, `U - δ₀` is `r` times Lebesgue measure on the half-line. -/
theorem renewalMeasure_sub_dirac_nnrealExpMeasure (r : ℝ≥0) :
    (nnrealExpMeasure r).renewalMeasure - Measure.dirac 0 = (r : ℝ≥0∞) • nnvolume := by
  rw [Measure.renewalMeasure_sub_dirac, conv_renewalMeasure_nnrealExpMeasure]

/-- **The renewal measure of exponential increments.** For the exponential law of rate `r`,
the renewal measure is the artificial point mass at zero plus `r` times Lebesgue measure on
the half-line. -/
@[simp]
theorem renewalMeasure_nnrealExpMeasure (r : ℝ≥0) :
    (nnrealExpMeasure r).renewalMeasure = Measure.dirac 0 + (r : ℝ≥0∞) • nnvolume := by
  rw [Measure.renewalMeasure_eq_dirac_add_conv, conv_renewalMeasure_nnrealExpMeasure]

/-- **The renewal function of exponential increments.** For the exponential law of rate `r`,
the renewal function is `m(t) = r * t`. -/
@[simp]
theorem renewalFunction_nnrealExpMeasure (r t : ℝ≥0) :
    (nnrealExpMeasure r).renewalFunction t = r * t := by
  rw [Measure.renewalFunction_def, conv_renewalMeasure_nnrealExpMeasure, smul_apply,
    nnvolume_Iic, smul_eq_mul]

/-- For the exponential law of rate `r`, convolving a forcing function `h` with `U - δ₀` gives
`r ∫₀ᵗ h`. The identity holds for every `h`, with no measurability or integrability
hypothesis. -/
theorem renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure (r : ℝ≥0) (h : ℝ≥0 → ℝ)
    (t : ℝ≥0) :
    renewalConv h ((nnrealExpMeasure r).renewalMeasure - Measure.dirac 0) t =
      r * ∫ x in (0 : ℝ)..t, h x.toNNReal := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic (t : ℝ) = Iic t := by
    ext s
    simp
  -- Transfer the integral to the real line and reflect `[0, t]` about its midpoint.
  have hint : ∫ s in Iic t, h (t - s) ∂nnvolume = ∫ x in (0 : ℝ)..t, h x.toNNReal := by
    calc ∫ s in Iic t, h (t - s) ∂nnvolume
        = ∫ s in ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic (t : ℝ), h (t - (s : ℝ).toNNReal) ∂nnvolume := by
          simp only [hpre, Real.toNNReal_coe]
      _ = ∫ x in Icc 0 (t : ℝ), h (t - x.toNNReal) := by
          rw [← he.setIntegral_map (fun x ↦ h (t - x.toNNReal)), map_coe_nnvolume,
            Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]
      _ = ∫ x in (0 : ℝ)..t, h (t - x).toNNReal := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le t.coe_nonneg] at hx
          simp only [NNReal.sub_def, Real.coe_toNNReal x hx.1]
      _ = ∫ x in (0 : ℝ)..t, h x.toNNReal := by
          simp [intervalIntegral.integral_comp_sub_left (fun x ↦ h x.toNNReal) (t : ℝ)]
  rw [renewalMeasure_sub_dirac_nnrealExpMeasure, renewalConv_def, Measure.restrict_smul,
    integral_smul_measure, hint, ENNReal.coe_toReal, smul_eq_mul]

/-- **The key renewal limit for exponential increments.** For the exponential law of rate `r`,
the convolution of `h` with `U - δ₀` converges to `r ∫₀^∞ h` whenever `h` is integrable on
the half-line. Unlike the general key renewal theorem, neither monotonicity nor a sign of `h`
is needed, because `U - δ₀` is exactly `r` times Lebesgue measure. -/
theorem tendsto_renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure (r : ℝ≥0)
    {h : ℝ≥0 → ℝ} (hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0)) :
    Tendsto (renewalConv h ((nnrealExpMeasure r).renewalMeasure - Measure.dirac 0)) atTop
      (𝓝 (r * ∫ x in Ioi (0 : ℝ), h x.toNNReal)) := by
  rw [funext (renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure r h)]
  exact ((intervalIntegral_tendsto_integral_Ioi 0 hint
    (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul _)

end TauCeti.Probability
