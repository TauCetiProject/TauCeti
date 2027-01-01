/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Itô integrals against a process with an absolutely continuous drift

Let `I` be an Itô integral of `H` against `W`, and let `β` be a process whose paths are square
integrable on every finite horizon. Then `I t + ∫₀ᵗ H s β s ds` is an Itô integral of `H` against
`W t + ∫₀ᵗ β s ds`. This is how an Itô integral changes when the driving process is replaced by the
Brownian motion of Girsanov's theorem: the simple integrands which approximate `H` in square energy
are the same, and by the Cauchy–Schwarz inequality their integrals against the drift converge.

## Main results

* `TauCeti.Finance.simpleGains_integral_timeMeasure`: the elementary integral of a simple holding
  against `∫₀ᵗ β s ds` is the time integral of the holding times `β`.
* `TauCeti.Probability.IsItoIntegral.add_integral_integrator`: the Itô integral against a process
  with an added drift.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

open Probability

variable {Ω : Type*}

/-- The elementary integral of a simple holding against the process `∫₀ᵗ β s ds` is the time
integral of the holding times `β`. The identity concerns a single path `ω`, on which `β` is
integrable up to time `t`. -/
theorem Finance.simpleGains_integral_timeMeasure {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ}
    {β : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} (hτ : MonotoneOn τ (Iic n))
    (hβ : Integrable (β · ω) (timeMeasure t)) :
    simpleGains τ n a (fun t ω ↦ ∫ s, β s ω ∂timeMeasure t) t ω =
      ∫ s, simpleHolding τ n a s ω * β s ω ∂timeMeasure t := by
  have hmul (s : ℝ≥0) : simpleHolding τ n a s ω * β s ω =
      ∑ j ∈ Finset.range n, a j ω * (Ioc (τ j) (τ (j + 1))).indicator (β · ω) s := by
    rw [simpleHolding_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
  simp only [hmul, simpleGains_def]
  rw [integral_finsetSum _ fun j _ ↦ (hβ.indicator measurableSet_Ioc).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  rw [integral_const_mul, integral_indicator_Ioc_timeMeasure (hτ hj.le hj j.le_succ)
    (hβ.mono_measure (timeMeasure_mono (min_le_right _ _)))]

namespace Probability

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I β : ℝ≥0 → Ω → ℝ}

/-- The Cauchy–Schwarz inequality in squared form, with the square energy of `g` as a real
factor. -/
private theorem eNorm_integral_mul_sq_le {μ : Measure ℝ≥0} {f g : ℝ≥0 → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ‖∫ s, f s * g s ∂μ‖ₑ ^ 2 ≤ ‖(eLpNorm g 2 μ ^ 2).toReal‖ₑ * ∫⁻ s, ‖f s‖ₑ ^ 2 ∂μ := by
  rw [← eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable,
    Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top hg.eLpNorm_ne_top), ← mul_pow, mul_comm]
  gcongr
  exact enorm_integral_mul_le

/-- **The Itô integral against a process with a drift.** Let `I` be an Itô integral of `H` against
`W`, and let almost every path of `β` be square integrable on every finite horizon. Then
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
    have hK (k : ℕ) : IsStronglyPredictable ℱ (K k) :=
      Finance.isStronglyPredictable_simpleHolding (ha k)
    have hH := hI.locallyBrownianIntegrable.ae_memLp_timeMeasure
    -- the square energy of `β` is a finite random factor
    let g (ω : Ω) : ℝ := (eLpNorm (β · ω) 2 (timeMeasure t) ^ 2).toReal
    have hgm : AEStronglyMeasurable g P := by
      have h2 : AEMeasurable (fun ω ↦ ∫⁻ s, ‖β s ω‖ₑ ^ 2 ∂timeMeasure t) P :=
        ((hβm t).eNorm.pow_const 2).lintegral_prod_left'
      refine h2.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [hβ] with ω hω
      rw [← eLpNorm_two_sq_eq_lintegral (hω t).aestronglyMeasurable]
    have hdrift : TendstoInMeasure P (fun k ω ↦ ∫ s, K k s ω * β s ω ∂timeMeasure t) atTop
        (fun ω ↦ ∫ s, H s ω * β s ω ∂timeMeasure t) := fun ε hε ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_measure_le_enorm_mul hgm hE (ENNReal.pow_pos hε 2)) (fun _ ↦ zero_le)
        fun k ↦ measure_mono_ae ?_
      filter_upwards [hβ, hH] with ω hβω hHω hεω
      have hKω : MemLp (K k · ω) 2 (timeMeasure t) :=
        .of_bound (hK k).stronglyMeasurable_path.aestronglyMeasurable
          (∑ i ∈ Finset.range (n k), ‖a k i ω‖) (.of_forall fun s ↦ by
            simp only [K, Finance.simpleHolding_def]
            exact (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ norm_indicator_le_norm_self _ _))
      have hint := integral_sub (hKω.integrable_mul (hβω t)) ((hHω t).integrable_mul (hβω t))
      simp only [Pi.mul_apply, ← sub_mul] at hint
      have hεω' := (show ε ≤ _ from hεω).trans_eq (eDist_eq_eNorm_sub _ _)
      rw [← hint] at hεω'
      calc ε ^ 2 ≤ ‖∫ s, (K k s ω - H s ω) * β s ω ∂timeMeasure t‖ₑ ^ 2 := by gcongr
        _ ≤ _ := eNorm_integral_mul_sq_le (hKω.sub (hHω t)) (hβω t)
    refine (hG.add hdrift).congr_left fun k ↦ ?_
    filter_upwards [hβ] with ω hω
    rw [← Finance.simpleGains_integral_timeMeasure (hτ k) ((hω t).integrable one_le_two)]
    simp only [Finance.simpleGains_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

end Probability

end TauCeti
