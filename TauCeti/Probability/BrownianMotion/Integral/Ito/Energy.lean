/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.Probability.BrownianMotion.Integral.Energy.Bound

/-!
# Probability bounds for Itô integrals from pathwise energy

Let `I` be an Itô integral of `H` against a pre-Brownian motion relative to the filtration. The
probability that `|I t|` is at least `ε` is at most `4 δ / ε²` plus the probability that the
pathwise energy `∫_(0,t] H²` is at least `δ / 4`
(`TauCeti.Probability.IsItoIntegral.measure_abs_ge_le`). No moment of `H` is needed.

Consequently, if the energies of a family of integrands tend to zero in probability, then so do
their Itô integrals at time `t`
(`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_isItoIntegral_of_energy`).

For simple integrands these are
`TauCeti.Probability.IsFilteredPreBrownianReal.measure_abs_simpleGains_ge_le` and
`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_simpleGains_of_energy`, and the
general bound follows by approximation.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Energy bound for Itô integrals.** For `ε > 0` and every `δ`, an Itô integral `I` of `H`
satisfies `P(ε ≤ |I t|) ≤ 4 δ / ε² + P(δ / 4 ≤ ∫_(0,t] H²)`. The energy may be infinite in
expectation. -/
theorem IsItoIntegral.measure_abs_ge_le (hW : IsFilteredPreBrownianReal ℱ W P)
    {H I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral ℱ P W H I) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) :
    P {ω | ε ≤ |I t ω|} ≤ ENNReal.ofReal (4 * δ / ε ^ 2) +
      P {ω | ENNReal.ofReal δ / 4 ≤ ∫⁻ s, ‖H s ω‖ₑ ^ 2 ∂timeMeasure t} := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simpa [ENNReal.ofReal_of_nonpos hδ] using
      le_add_left (measure_mono (μ := P) (subset_univ {ω | ε ≤ |I t ω|}))
  obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ := hI.exists_approx t
  have hG' := tendstoInMeasure_iff_norm.1 hG (ε / 2) (half_pos hε)
  have hE' := hE (ENNReal.ofReal δ / 4) (ENNReal.div_pos (ENNReal.ofReal_pos.2 hδ).ne' (by simp))
  have hlim := (hG'.add hE').const_add (ENNReal.ofReal (4 * δ / ε ^ 2) +
      P {ω | ENNReal.ofReal δ / 4 ≤ ∫⁻ s, ‖H s ω‖ₑ ^ 2 ∂timeMeasure t})
  rw [add_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun k ↦ ?_
  set G := Finance.simpleGains (τ k) (n k) (a k) W t
  set V := Finance.simpleHolding (τ k) (n k) (a k)
  -- Either the approximating elementary integral or its error is at least `ε / 2`.
  have h1 : P {ω | ε ≤ |I t ω|} ≤ P {ω | ε / 2 ≤ |G ω|} + P {ω | ε / 2 ≤ ‖G ω - I t ω‖} := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hω hc
    have := abs_sub_abs_le_abs_sub (I t ω) (G ω)
    rw [abs_sub_comm] at this
    linarith
  -- If the energy of `V` exceeds `δ`, then that of `H` or that of the error is at least `δ / 4`.
  have h2 : P {ω | ENNReal.ofReal δ < ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂timeMeasure t} ≤
      P {ω | ENNReal.ofReal δ / 4 ≤ ∫⁻ s, ‖H s ω‖ₑ ^ 2 ∂timeMeasure t} +
        P {ω | ENNReal.ofReal δ / 4 ≤ ∫⁻ s, ‖V s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t} := by
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hω hc
    have h := lintegral_enorm_sub_sq_le_two_mul (μ := timeMeasure t) (f := fun _ ↦ (0 : ℝ))
      (g := (V · ω)) (h := (H · ω)) (by
        simpa only [zero_sub, eNorm_neg] using
          hI.isStronglyPredictable.measurable_enorm_sq_path.aemeasurable)
    simp only [zero_sub, eNorm_neg] at h
    refine hω.not_ge (h.trans ?_)
    calc _ ≤ 2 * (ENNReal.ofReal δ / 4 + ENNReal.ofReal δ / 4) := by
          gcongr
          exacts [hc.1.le, hc.2.le]
      _ = 4 * (ENNReal.ofReal δ / 4) := by ring
      _ ≤ ENNReal.ofReal δ := ENNReal.mul_div_le
  have h3 := hW.measure_abs_simpleGains_ge_le (hτ k) (ha k) t (δ := δ) (half_pos hε)
  rw [show δ / (ε / 2) ^ 2 = 4 * δ / ε ^ 2 by field_simp; ring] at h3
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (h3.trans (add_le_add le_rfl h2)) le_rfl
    _ = _ := by ring

/-- **Itô integrals of small energy are small in probability.** If the pathwise energies
`∫_(0,t] (H k)²` tend to zero in probability along a filter, then so do the Itô integrals of the
`H k` at time `t`. -/
theorem IsFilteredPreBrownianReal.tendstoInMeasure_isItoIntegral_of_energy
    (hW : IsFilteredPreBrownianReal ℱ W P) {ι : Type*} {l : Filter ι} {H I : ι → ℝ≥0 → Ω → ℝ}
    (hI : ∀ k, IsItoIntegral ℱ P W (H k) (I k)) (t : ℝ≥0)
    (henergy : ∀ δ : ℝ≥0∞, 0 < δ →
      Tendsto (fun k ↦ P {ω | δ ≤ ∫⁻ s, ‖H k s ω‖ₑ ^ 2 ∂timeMeasure t}) l (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ I k t) l (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  simp only [sub_zero, Real.norm_eq_abs]
  refine tendsto_measure_of_le_ofReal_div_sq_add (ε := ε)
    (B := fun δ k ↦ P {ω | ENNReal.ofReal (δ / 4) / 4 ≤ ∫⁻ s, ‖H k s ω‖ₑ ^ 2 ∂timeMeasure t})
    (fun δ hδ ↦ henergy _ (ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (by simp)))
    fun δ _ k ↦ ?_
  simpa only [mul_div_cancel₀ δ (four_ne_zero' ℝ)] using
    (hI k).measure_abs_ge_le hW t hε (δ / 4)

end TauCeti.Probability
