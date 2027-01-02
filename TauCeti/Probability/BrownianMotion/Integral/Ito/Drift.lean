/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Finance.SimpleStrategy.TimeMeasure

/-!
# Itô integrals against a process with an absolutely continuous drift

Let `I` be an Itô integral of `H` against `W` under a finite measure, and let `β` be a process which
is jointly almost everywhere strongly measurable, and whose paths are almost surely square
integrable, on every finite horizon. Then `I t + ∫₀ᵗ H s β s ds` is an Itô integral of `H` against
`W t + ∫₀ᵗ β s ds`. This is how an Itô integral changes when the driving process is replaced by the
Brownian motion of Girsanov's theorem: the simple integrands which approximate `H` in square energy
are the same, and by the Cauchy–Schwarz inequality their integrals against the drift converge.

## Main results

* `TauCeti.Probability.IsItoIntegral.add_integral_integrator`: the Itô integral against a process
  with an added drift.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I β : ℝ≥0 → Ω → ℝ}

/-- **The Itô integral against a process with a drift.** Let `P` be finite, and let `I` be an
Itô integral of `H` against `W`. On every finite horizon let `β` be jointly almost everywhere
strongly measurable, and let almost every path of `β` be square integrable on all of them. Then
`I t + ∫₀ᵗ H s β s ds` is an Itô integral of `H` against `W t + ∫₀ᵗ β s ds`. -/
theorem IsItoIntegral.add_integral_integrator [IsFiniteMeasure P] (hI : IsItoIntegral ℱ P W H I)
    (hβm : ∀ T, AEStronglyMeasurable (Function.uncurry β) ((timeMeasure T).prod P))
    (hβ : ∀ᵐ ω ∂P, ∀ T, MemLp (β · ω) 2 (timeMeasure T)) :
    IsItoIntegral ℱ P (fun t ω ↦ W t ω + ∫ s, β s ω ∂timeMeasure t) H
      (fun t ω ↦ I t ω + ∫ s, H s ω * β s ω ∂timeMeasure t) where
  isStronglyPredictable := hI.isStronglyPredictable
  ae_continuous := by
    filter_upwards [hI.ae_continuous, hβ, hI.locallyBrownianIntegrable.ae_memLp_timeMeasure]
      with ω hω hβω hHω
    exact hω.add (continuous_integral_timeMeasure fun T ↦ (hHω T).integrable_mul (hβω T))
  exists_approx t := by
    obtain ⟨n, τ, a, hτ, ha, hE, hG⟩ := hI.exists_approx t
    refine ⟨n, τ, a, hτ, ha, hE, ?_⟩
    let K (k : ℕ) := Finance.simpleHolding (τ k) (n k) (a k)
    have hH := hI.locallyBrownianIntegrable.ae_memLp_timeMeasure
    -- the square energy of `β` is a finite random factor
    let g (ω : Ω) : ℝ := (∫⁻ s, ‖β s ω‖ₑ ^ 2 ∂timeMeasure t).toReal
    have hgm : AEStronglyMeasurable g P :=
      ((hβm t).eNorm.pow_const 2).lintegral_prod_left'.ennreal_toReal.aestronglyMeasurable
    have hdrift : TendstoInMeasure P (fun k ω ↦ ∫ s, K k s ω * β s ω ∂timeMeasure t) atTop
        (fun ω ↦ ∫ s, H s ω * β s ω ∂timeMeasure t) := fun ε hε ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_measure_le_enorm_mul hgm hE (ENNReal.pow_pos hε 2)) (fun _ ↦ zero_le)
        fun k ↦ measure_mono_ae ?_
      filter_upwards [hβ, hH] with ω hβω hHω hεω
      have hKω : MemLp (K k · ω) 2 (timeMeasure t) :=
        Finance.memLp_simpleHolding (fun _ _ ↦ measurableSet_Ioc) 2 ω
      have hint := integral_sub (hKω.integrable_mul (hβω t)) ((hHω t).integrable_mul (hβω t))
      simp only [Pi.mul_apply, ← sub_mul] at hint
      rw [eDist_eq_eNorm_sub, ← hint] at hεω
      have hgω : ‖g ω‖ₑ = ∫⁻ s, ‖β s ω‖ₑ ^ 2 ∂timeMeasure t := by
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
        exact ((hβω t).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.1 (hβω t)).ne
      calc ε ^ 2 ≤ ‖∫ s, (K k s ω - H s ω) * β s ω ∂timeMeasure t‖ₑ ^ 2 := by gcongr
        _ ≤ (∫⁻ s, ‖K k s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t) * ∫⁻ s, ‖β s ω‖ₑ ^ 2 ∂timeMeasure t :=
          eNorm_integral_mul_sq_le (hKω.sub (hHω t)).aestronglyMeasurable
        _ = _ := by rw [hgω, mul_comm]
    refine (hG.add hdrift).congr_left fun k ↦ ?_
    filter_upwards [hβ] with ω hω
    rw [← Finance.simpleGains_integral_timeMeasure (hτ k) ((hω t).integrable one_le_two)]
    simp only [Finance.simpleGains_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

end TauCeti.Probability
