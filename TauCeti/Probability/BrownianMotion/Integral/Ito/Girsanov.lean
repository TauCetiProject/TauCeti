/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.BrownianMotion.Integral.Ito.Novikov
import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Independence.ExponentialMoments
import TauCeti.Probability.Process.TimeIntegral

/-!
# Girsanov's theorem for a bounded integrand

Let `W` be a real pre-Brownian motion for a filtration, and let `I` be an Itô integral against `W`
of a predictable process `H` which is bounded on `(0, T]`. Under the probability measure with
density `exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` the process `W t - ∫ s in (0, min t T], H s` is
again a pre-Brownian motion for the same filtration, and its paths are almost surely continuous if
those of `W` are. The drift stops at `T`, so that the statement concerns all times. For a constant
`H` see `TauCeti.Probability.IsFilteredPreBrownianReal.sub_mul_min_tilted_mul_eval`.

For the proof cut `H` off after `T`, which stops `I` at `T`, and then add a constant `a` on an
interval `(s, t]`. The conditional expectations given the past of `s` of the exponentials of the
integrals with and without this addition, taken at the time `max t T`, are the values at `s`, where
the two exponentials agree. The quotient of the exponentials at the time `max t T` is
`exp (a (X t - X s) - a ^ 2 (t - s) / 2)`, where `X` is the new process. This gives the exponential
moments of `X t - X s` on every event known at time `s`, and hence its law and its independence of
the past. No continuity of `W` is needed, because `W` has a continuous modification which is adapted
to the same filtration.

## Main results

* `TauCeti.Probability.IsItoIntegral.isFilteredPreBrownianReal_sub_integral`: under the new measure
  `W t - ∫ s in (0, min t T], H s` has the Gaussian increments of a Brownian motion, independent of
  the past.
* `TauCeti.Probability.IsItoIntegral.isFilteredPreBrownianReal_add_integral`: the same for the
  integrand `-H`, which removes the drift `H`.
* `TauCeti.Probability.IsItoIntegral.isBrownianReal_sub_integral`: if the paths of `W` are almost
  surely continuous, then under the new measure this process is a Brownian motion, also with almost
  surely continuous paths.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Theorem 3.5.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K : ℝ}

/-- Let `s ≤ t ≤ U`, and let `h`, cut off after `T`, be integrable up to `t`. Then the integral over
`(s, t]` of `a * h`, with `h` cut off after `T`, is `a` times the difference of the integrals of
`h` up to `min t T` and up to `min s T`. -/
private theorem integral_ite_mul_indicator {h : ℝ≥0 → ℝ} {s t U : ℝ≥0} (hst : s ≤ t) (htU : t ≤ U)
    (hh : Integrable (fun r ↦ if r ≤ T then h r else 0) (timeMeasure t)) (a : ℝ) :
    ∫ r, (if r ≤ T then h r else 0) * (Ioc s t).indicator (fun _ ↦ a) r ∂timeMeasure U =
      a * ((∫ r, h r ∂timeMeasure (min t T)) - ∫ r, h r ∂timeMeasure (min s T)) := by
  simp only [← indicator_mul_right (Ioc s t) fun r ↦ if r ≤ T then h r else 0]
  rw [integral_indicator_Ioc_timeMeasure hst (by simpa only [min_eq_left htU] using hh.mul_const a),
    min_eq_left htU, min_eq_left (hst.trans htU)]
  simp only [integral_mul_const, integral_ite_le_timeMeasure, min_comm T, ← sub_mul, mul_comm a]

/-- Adding the constant `a` on `(s, t]` to the integrand, and its integral against `W` to `I`, does
not change the stochastic exponential at time `s`. -/
private theorem stochasticExponential_add_indicator_of_le {s t : ℝ≥0} (hst : s ≤ t) (a : ℝ)
    (ω : Ω) : stochasticExponential (I + fun r ω ↦ a * (W (min t r) ω - W (min s r) ω))
      (H + fun r _ ↦ (Ioc s t).indicator (fun _ ↦ a) r) s ω = stochasticExponential I H s ω := by
  have h : ∫ r, (H r ω + (Ioc s t).indicator (fun _ ↦ a) r) ^ 2 ∂timeMeasure s =
      ∫ r, H r ω ^ 2 ∂timeMeasure s := by
    refine integral_congr_ae ((ae_mem_Ioc_timeMeasure s).mono fun r hr ↦ ?_)
    simp [hr.2.not_gt]
  simp only [stochasticExponential_def, Pi.add_apply, h, min_self, min_eq_right hst, sub_self,
    mul_zero, add_zero]

/-- Let `U` be a time with `t ≤ U` and `T ≤ U`. On a path on which `H`, cut off after `T`, is square
integrable up to `U`, adding the constant `a` on `(s, t]` to this integrand, and its integral
against `W` to `I` stopped at `T`, multiplies the stochastic exponential at `U` by the normalized
exponential of the corrected increment. -/
private theorem stochasticExponential_ite_add_indicator (W H I : ℝ≥0 → Ω → ℝ) {s t U : ℝ≥0}
    (hst : s ≤ t) (htU : t ≤ U) (hTU : T ≤ U) (a : ℝ) {ω : Ω}
    (hH : MemLp (fun r ↦ if r ≤ T then H r ω else 0) 2 (timeMeasure U)) :
    stochasticExponential
      ((fun r ω ↦ I (min r T) ω) + fun r ω ↦ a * (W (min t r) ω - W (min s r) ω))
      ((fun r ω ↦ if r ≤ T then H r ω else 0) + fun r _ ↦ (Ioc s t).indicator (fun _ ↦ a) r) U ω =
    stochasticExponential I H T ω * exp (a * ((W t ω - ∫ r, H r ω ∂timeMeasure (min t T)) -
      (W s ω - ∫ r, H r ω ∂timeMeasure (min s T)))) * exp (-(a ^ 2 * (t - s) / 2)) := by
  have hG : MemLp (fun r ↦ (Ioc s t).indicator (fun _ ↦ a) r) 2 (timeMeasure U) :=
    (memLp_const a).indicator measurableSet_Ioc.nullMeasurableSet
  have he : ∫ r, (Ioc s t).indicator (fun _ ↦ a) r ^ 2 ∂timeMeasure U = a ^ 2 * (t - s) := by
    rw [comp_indicator_const a (fun x : ℝ ↦ x ^ 2) (by simp),
      integral_indicator_const _ measurableSet_Ioc, measureReal_def, timeMeasure_Ioc,
      min_eq_left htU, ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)), smul_eq_mul,
      mul_comm]
  have hZ : stochasticExponential (fun r ω ↦ a * (W (min t r) ω - W (min s r) ω))
      (fun r _ ↦ (Ioc s t).indicator (fun _ ↦ a) r) U ω =
      exp (a * (W t ω - W s ω) - a ^ 2 * (t - s) / 2) := by
    rw [stochasticExponential_def, he, min_eq_left htU, min_eq_left (hst.trans htU)]
  rw [stochasticExponential_add (H := fun r ω ↦ if r ≤ T then H r ω else 0) hH hG,
    stochasticExponential_ite_le, min_eq_right hTU, hZ,
    integral_ite_mul_indicator hst htU
      ((hH.integrable one_le_two).mono_measure (timeMeasure_mono htU))]
  simp only [mul_assoc, ← exp_add]
  congr 2
  ring

/-- **The moment generating function of a corrected increment.** Let `I` be an Itô integral of `H`
against a pre-Brownian motion `W`, and let `H` be bounded on `(0, T]`. For `s ≤ t` the integral of
`exp (a (X t - X s))` against the density at `T`, over an event of the past of `s`, is
`exp (a² (t - s) / 2)` times the integral of the density over this event, where
`X t = W t - ∫ r in (0, min t T], H r`. -/
private theorem setIntegral_mul_exp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (a : ℝ) :
    ∫ ω in A, stochasticExponential I H T ω *
      exp (a * ((W t ω - ∫ r, H r ω ∂timeMeasure (min t T)) -
        (W s ω - ∫ r, H r ω ∂timeMeasure (min s T)))) ∂P =
      (∫ ω in A, stochasticExponential I H T ω ∂P) * exp (a ^ 2 * (t - s) / 2) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- the integral of a constant on `(s, t]` is taken along a continuous modification of `W`
  obtain ⟨B, -, hB, -, hBW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_ae_eq
  -- cut off after `T`, and add the constant `a` on `(s, t]`
  have hI' := hI.ite_le_const T
  have hsum := hI'.add ((indicator_Ioc (ξ := fun _ ↦ a) hst hB.cont
    stronglyMeasurable_const).congr_integrator hBW)
  have htU : t ≤ max t T := le_max_left _ _
  have hb' : ∀ᵐ p ∂(timeMeasure (max t T)).prod P,
      |if p.1 ≤ T then H p.1 p.2 else 0| ≤ max K 0 := by
    filter_upwards [ae_timeMeasure_prod_imp_of_ae hK (max t T)] with p hp
    split_ifs with hpT
    · exact (hp hpT).trans (le_max_left _ _)
    · simp
  have hb : ∀ᵐ p ∂(timeMeasure (max t T)).prod P,
      |((fun r ω ↦ if r ≤ T then H r ω else 0) +
        fun r (_ : Ω) ↦ (Ioc s t).indicator (fun _ ↦ a) r) p.1 p.2| ≤ max K 0 + |a| := by
    filter_upwards [hb'] with p hp
    refine (abs_add_le _ _).trans (add_le_add hp ?_)
    exact norm_indicator_le_norm_self (fun _ ↦ a) p.1
  -- the conditional expectations of both exponentials are their values at `s`, where they agree
  have h1 := setIntegral_condExp (ℱ.le s) ((hsum.memLp_two_stochasticExponential hW hb).integrable
    one_le_two) hA
  have h2 := setIntegral_condExp (ℱ.le s) ((hI'.memLp_two_stochasticExponential hW hb').integrable
    one_le_two) hA
  rw [setIntegral_congr_ae (ℱ.le s A hA) ((hsum.condExp_stochasticExponential hW hb
    (hst.trans htU)).mono fun _ h _ ↦ h)] at h1
  rw [setIntegral_congr_ae (ℱ.le s A hA) ((hI'.condExp_stochasticExponential hW hb'
    (hst.trans htU)).mono fun _ h _ ↦ h), funext (stochasticExponential_ite_le I H T (max t T)),
    min_eq_right (le_max_right _ _)] at h2
  simp only [stochasticExponential_add_indicator_of_le hst, h2] at h1
  rw [h1, ← integral_mul_const]
  refine setIntegral_congr_ae (ℱ.le s A hA) ?_
  filter_upwards [hI'.locallyBrownianIntegrable.ae_memLp_timeMeasure, hBW s, hBW t] with ω h hs ht _
  rw [stochasticExponential_ite_add_indicator B H I hst htU (le_max_right _ _) a (h _), hs, ht,
    mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **Girsanov's theorem for a bounded integrand.** Let `W` be a real pre-Brownian motion for the
filtration `ℱ`, and let `I` be an Itô integral against `W` of a predictable process `H` which is
bounded on `(0, T]`. Under the measure with density `exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` the
process `W t - ∫ s in (0, min t T], H s` has the Gaussian increments of a Brownian motion,
independent of the past in `ℱ`. The paths of `W` need not be continuous. -/
theorem isFilteredPreBrownianReal_sub_integral (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T))
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hZ := (hI.memLp_two_stochasticExponential hW hK).integrable one_le_two
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω) with hQ
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hZ0 : 0 ≤ᵐ[P] stochasticExponential I H T :=
    .of_forall fun ω ↦ (stochasticExponential_pos I H T ω).le
  have : IsProbabilityMeasure Q :=
    hI.isProbabilityMeasure_withDensity_stochasticExponential hW hK
  have hQi (A : Set Ω) (hA : MeasurableSet A) (g : Ω → ℝ) :
      ∫ ω in A, g ω ∂Q = ∫ ω in A, stochasticExponential I H T ω * g ω ∂P := by
    rw [hQ, restrict_withDensity hA, integral_withDensity_ofReal hZ.aemeasurable.restrict
      (ae_restrict_of_ae hZ0)]
    simp only [smul_eq_mul]
  have hQr (A : Set Ω) (hA : MeasurableSet A) :
      Q.real A = ∫ ω in A, stochasticExponential I H T ω ∂P :=
    measureReal_withDensity_ofReal (ae_restrict_of_ae hZ0) hA.nullMeasurableSet
      hZ.aemeasurable.restrict
  let X (t : ℝ≥0) (ω : Ω) : ℝ := W t ω - ∫ s, H s ω ∂timeMeasure (min t T)
  have hX : Adapted ℱ X := fun t ↦ by
    refine (hW.adapted t).sub ?_
    simp only [timeMeasure_eq_nnvolume_restrict]
    exact ((hI.isStronglyPredictable.isStronglyProgressive.integral_Ioc TauCeti.nnvolume
      0).stronglyAdapted (min t T)).measurable.mono (ℱ.mono (min_le_left _ _)) le_rfl
  have key {s t : ℝ≥0} (hst : s ≤ t) : HasLaw (X t - X s) (gaussianReal 0 (t - s)) Q ∧
      Indep (.comap (X t - X s) inferInstance) (ℱ s) Q := by
    refine hasLaw_and_indep_of_setIntegral_exp_eq
      (by simp [integrableExpSet_id_gaussianReal]) fun A hA ↦ .of_forall fun a ↦ ?_
    simp only [Pi.sub_apply, X]
    rw [hQi A (ℱ.le s A hA), hI.setIntegral_mul_exp hW hK hst hA, hQr A (ℱ.le s A hA),
      mgf_id_gaussianReal]
    simp only [zero_mul, zero_add, NNReal.coe_sub hst]
    ring_nf
  refine hX.isFilteredPreBrownianReal (fun t ↦ ?_) fun s t hst ↦ (key hst).2
  refine (tsub_zero t ▸ (key (zero_le (a := t))).1).congr ?_
  filter_upwards [hQP.ae_le hW.eval_zero_ae_eq_zero] with ω hω
  simp [X, hω]

/-- **Girsanov's theorem for the removal of a bounded drift.** Under the measure with density
`exp (-I T - 1/2 ∫ s in (0, T], H s ^ 2)` the process `W t + ∫ s in (0, min t T], H s` is a
pre-Brownian motion for the same filtration. This is
`TauCeti.Probability.IsItoIntegral.isFilteredPreBrownianReal_sub_integral` for the integrand
`-H`. -/
theorem isFilteredPreBrownianReal_add_integral (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω + ∫ s, H s ω ∂timeMeasure (min t T))
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential (-I) (-H) T ω)) := by
  simpa only [Pi.neg_apply, integral_neg, sub_neg_eq_add] using
    hI.neg.isFilteredPreBrownianReal_sub_integral hW
      (hK.mono fun p hp ↦ by simpa only [Pi.neg_apply, abs_neg] using hp)

/-- **Girsanov's theorem for a bounded integrand**, with continuous paths. Let `W` be a real
Brownian motion for the filtration `ℱ` with almost surely continuous paths, and let `I` be an Itô
integral against `W` of a predictable process `H` which is bounded on `(0, T]`. Under the measure
with density `exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` the process `W t - ∫ s in (0, min t T], H s`
is a Brownian motion, almost all of whose paths are continuous. -/
theorem isBrownianReal_sub_integral (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    IsBrownianReal (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T))
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) where
  toIsPreBrownianReal :=
    (hI.isFilteredPreBrownianReal_sub_integral hW hK).toIsPreBrownianReal
  cont := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hWc,
      (withDensity_absolutelyContinuous _ _).ae_le
        hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω hH
    exact hω.sub ((continuousOn_integral_timeMeasure ((hH T).integrable one_le_two)).comp_continuous
      (by fun_prop) fun t ↦ min_le_right t T)

end TauCeti.Probability.IsItoIntegral
