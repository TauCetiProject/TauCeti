/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Horizon
public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.BrownianMotion.Integral.Ito.Energy
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Independence.ConvergingDensities
import TauCeti.Probability.Independence.ExponentialMoments
import TauCeti.Probability.Process.TimeIntegral

/-!
# Girsanov's theorem

Let `W` be a real pre-Brownian motion for a filtration, and let `I` be an Itô integral against `W`
of a predictable process `H`. Suppose that the stochastic exponential
`exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` has expectation one. Then under the probability measure
with this density the process `W t - ∫ s in (0, min t T], H s` is again a pre-Brownian motion for
the same filtration, and its paths are almost surely continuous if those of `W` are. The drift stops
at `T`, so that the statement concerns all times; without stopping it, the process is a Brownian
motion on `[0, T]`. For a constant `H` see
`TauCeti.Probability.IsFilteredPreBrownianReal.sub_mul_min_tilted_mul_eval`.

The expectation is one if `H` is bounded on `(0, T]`
(`TauCeti.Probability.IsItoIntegral.integral_stochasticExponential`), and this case is proved first.
Cut `H` off after `T`, which stops `I` at `T`, and then add a constant `a` on an interval `(s, t]`.
The conditional expectations given the past of `s` of the exponentials of the integrals with and
without this addition, taken at the time `max t T`, are the values at `s`, where the two
exponentials agree. The quotient of the exponentials at the time `max t T` is
`exp (a (X t - X s) - a ^ 2 (t - s) / 2)`, where `X` is the new process. This gives the exponential
moments of `X t - X s` on every event known at time `s`, and hence its law and its independence of
the past. No continuity of `W` is needed, because `W` has a continuous modification which is adapted
to the same filtration.

In general replace `H` by `0` unless `-n < H ≤ n`. The Itô integrals of the truncated processes
converge in probability, by dominated convergence, so the densities converge almost surely along a
subsequence. Since the limit is again a probability density, the laws of the increments and their
independence of the past pass to the limit
(`ProbabilityTheory.hasLaw_and_indep_withDensity_of_tendsto`).

## Main results

* `TauCeti.Probability.IsItoIntegral.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one`: if
  the stochastic exponential at `T` has expectation one, then under the new measure
  `W t - ∫ s in (0, min t T], H s` has the Gaussian increments of a Brownian motion, independent of
  the past.
* `TauCeti.Probability.IsItoIntegral.isBrownianReal_sub_integral_of_integral_eq_one`: if moreover
  the paths of `W` are almost surely continuous, then under the new measure this process is a
  Brownian motion, also with almost surely continuous paths.
* `TauCeti.Probability.IsItoIntegral.isBrownianOn_sub_integral`: under the same measure
  `W t - ∫ s in (0, t], H s` is a Brownian motion on the horizon `[0, T]`.
* `TauCeti.Probability.IsItoIntegral.isFilteredPreBrownianReal_sub_integral` and
  `TauCeti.Probability.IsItoIntegral.isBrownianReal_sub_integral`: the case of an `H` which is
  bounded on `(0, T]`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Theorem 3.5.1.
* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11 (b).

The extension to unbounded integrands is ported from the
[LeanMachineLearning library](https://github.com/anhhuyalex/LML/blob/9ef17aed65194fcd133f8731f96b019ca778ea80/LeanMachineLearning/ForMathlib/Probability/BrownianMotion/Ito/Girsanov.lean).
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

/-- The time integral of a predictable process, stopped at `T`, is adapted. -/
private theorem adapted_integral_min (hH : IsStronglyPredictable ℱ H) (T : ℝ≥0) :
    Adapted ℱ fun t ω ↦ ∫ s, H s ω ∂timeMeasure (min t T) := fun t ↦ by
  simp only [timeMeasure_eq_nnvolume_restrict]
  exact ((hH.isStronglyProgressive.integral_Ioc TauCeti.nnvolume 0).stronglyAdapted
    (min t T)).measurable.mono (ℱ.mono (min_le_left _ _)) le_rfl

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
  have hX : Adapted ℱ X := fun t ↦
    (hW.adapted t).sub (adapted_integral_min hI.isStronglyPredictable T t)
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

private theorem tendsto_truncation {α : Type*} (f : α → ℝ) (x : α) :
    Tendsto (truncation f · x) atTop (𝓝 (f x)) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop |f x|).mono fun _ h ↦ (truncation_eq_self h).symm)

/-- The Itô integrals of the truncations of `H` converge in probability to the one of `H`. -/
private theorem exists_isItoIntegral_truncation (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) :
    ∃ J : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n : ℕ, IsItoIntegral ℱ P W (fun t ω ↦ truncation (H · ω) n t) (J n)) ∧
      TendstoInMeasure P (J · T) atTop (I T) := by
  have hloc (n : ℕ) : LocallyBrownianIntegrable ℱ P fun t ω ↦ truncation (H · ω) n t := by
    refine ⟨((measurable_id.indicator measurableSet_Ioc).comp
      hI.isStronglyPredictable.measurable).stronglyMeasurable, ?_⟩
    filter_upwards [hI.locallyBrownianIntegrable.ae_memLp] with ω h S
    exact (h S).of_le (h S).aestronglyMeasurable.truncation
      (.of_forall fun t ↦ abs_truncation_le_abs_self _ _ t)
  choose J hJ _ using fun n ↦ (hloc n).exists_isItoIntegral hW
  refine ⟨J, hJ, hW.tendstoInMeasure_isItoIntegral_of_dominated hJ hI (G := fun s ω ↦ ‖H s ω‖)
    (hI.locallyBrownianIntegrable.ae_memLp_timeMeasure.mono fun ω h ↦ (h T).norm)
    (.of_forall fun ω ↦ .of_forall fun n ↦ .of_forall fun s ↦ abs_truncation_le_abs_self _ _ s)
    (.of_forall fun ω ↦ .of_forall fun s ↦
      (tendsto_truncation (H · ω) s).comp tendsto_natCast_atTop_atTop)⟩

/-- The integrals of the squares of the truncations of a function in `L²` converge. -/
private theorem tendsto_integral_truncation_sq {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun A ↦ ∫ x, truncation f A x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (f · ^ 2)
    (.of_forall fun A ↦ hf.aestronglyMeasurable.truncation.pow 2)
    (.of_forall fun A ↦ .of_forall fun x ↦ ?_) hf.integrable_sq
    (.of_forall fun x ↦ (tendsto_truncation f x).pow 2)
  rw [norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.2 (abs_truncation_le_abs_self _ _ _)

/-- **Girsanov's theorem.** Let `W` be a real pre-Brownian motion for the filtration `ℱ`, and let
`I` be an Itô integral of `H` against `W`. If `exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` has
expectation one, then under the measure with this density the process
`W t - ∫ s in (0, min t T], H s` has the Gaussian increments of a Brownian motion, independent of
the past in `ℱ`. No bound on `H` is assumed, and the paths of `W` need not be continuous. -/
theorem isFilteredPreBrownianReal_sub_integral_of_integral_eq_one (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T))
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) := by
  obtain ⟨J, hJ, hJT⟩ := hI.exists_isItoIntegral_truncation hW T
  obtain ⟨ns, hns, hJT⟩ := hJT.exists_seq_tendsto_ae
  have hns' : Tendsto (fun n ↦ (ns n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop
  have hpath := hI.locallyBrownianIntegrable.ae_memLp_timeMeasure.mono fun ω h ↦ h T
  let X (t : ℝ≥0) (ω : Ω) : ℝ := W t ω - ∫ s, H s ω ∂timeMeasure (min t T)
  let Y (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
    W t ω - ∫ s, truncation (H · ω) (ns n) s ∂timeMeasure (min t T)
  have hX : Adapted ℱ X := fun t ↦
    (hW.adapted t).sub (adapted_integral_min hI.isStronglyPredictable T t)
  -- the theorem for the bounded integrands
  have hY (n : ℕ) := (hJ (ns n)).isFilteredPreBrownianReal_sub_integral (T := T) hW
    (.of_forall fun p ↦ abs_truncation_le_bound (H · p.2) (ns n) p.1)
  have hYX (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (Y · t ω) atTop (𝓝 (X t ω)) := hpath.mono fun ω h ↦
    ((tendsto_integral_truncation ((h.mono_measure (timeMeasure_mono (min_le_right t T))).integrable
      one_le_two)).comp hns').const_sub _
  have hZ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ENNReal.ofReal
      (stochasticExponential (J (ns n)) (fun s ω ↦ truncation (H · ω) (ns n) s) T ω)) atTop
      (𝓝 (ENNReal.ofReal (stochasticExponential I H T ω))) := by
    filter_upwards [hJT, hpath] with ω hJT h
    simp only [stochasticExponential_def]
    exact ENNReal.tendsto_ofReal ((continuous_exp.tendsto _).comp (hJT.sub
      (((tendsto_integral_truncation_sq h).comp hns').div_const 2)))
  have key {s t : ℝ≥0} (hst : s ≤ t) := hasLaw_and_indep_withDensity_of_tendsto (l := atTop)
    (Y := fun n ↦ Y n t - Y n s) (Y₀ := X t - X s) (ℱ.le s)
    (fun n ↦ ((hJ (ns n)).aestronglyMeasurable_stochasticExponential hW.adapted
      T).aemeasurable.ennreal_ofReal)
    hZ (by filter_upwards [hYX t, hYX s] with ω ht hs _ using ht.sub hs)
    (by rw [← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (h1 ▸ one_ne_zero))
      (.of_forall fun ω ↦ (stochasticExponential_pos I H T ω).le), h1, ENNReal.ofReal_one])
    (fun n ↦ (hY n).hasLaw_sub_of_le hst) fun n ↦ (hY n).indep_sub hst
  refine hX.isFilteredPreBrownianReal (fun t ↦ ?_) fun s t hst ↦ (key hst).2
  refine (tsub_zero t ▸ (key (zero_le (a := t))).1).congr ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hW.eval_zero_ae_eq_zero] with ω hω
  simp [X, hω]

/-- **Girsanov's theorem**, with continuous paths. Let `W` be a real Brownian motion for the
filtration `ℱ` with almost surely continuous paths, and let `I` be an Itô integral of `H` against
`W`. If `exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` has expectation one, then under the measure with
this density the process `W t - ∫ s in (0, min t T], H s` is a Brownian motion, almost all of whose
paths are continuous. -/
theorem isBrownianReal_sub_integral_of_integral_eq_one (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1) :
    IsBrownianReal (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T))
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) where
  toIsPreBrownianReal :=
    (hI.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one hW h1).toIsPreBrownianReal
  cont := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hWc,
      (withDensity_absolutelyContinuous _ _).ae_le
        hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω hH
    exact hω.sub ((continuousOn_integral_timeMeasure ((hH T).integrable one_le_two)).comp_continuous
      (by fun_prop) fun t ↦ min_le_right t T)

/-- **Girsanov's theorem on a finite horizon.** Let `W` be a real pre-Brownian motion for the
filtration `ℱ` whose paths are almost surely continuous on `[0, T]`, and let `I` be an Itô integral
of `H` against `W`. If `exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` has expectation one, then
`W t - ∫ s in (0, t], H s` is a Brownian motion on `[0, T]` under the measure with this density. -/
theorem isBrownianOn_sub_integral (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, ContinuousOn (W · ω) (Iic T))
    (h1 : ∫ ω, stochasticExponential I H T ω ∂P = 1) :
    IsBrownianOn ℱ (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure t) T
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) := by
  have hstop {ω : Ω} : EqOn (fun t ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T))
      (fun t ↦ W t ω - ∫ s, H s ω ∂timeMeasure t) (Iic T) := fun t ht ↦ by
    simp only [min_eq_left (mem_Iic.1 ht)]
  refine ((hI.isFilteredPreBrownianReal_sub_integral_of_integral_eq_one hW h1).isBrownianOn
    ?_).congr (fun t ↦ ?_) (.of_forall fun ω ↦ hstop)
  · filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hWc,
      (withDensity_absolutelyContinuous _ _).ae_le
        hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω hH
    exact (hω.sub (continuousOn_integral_timeMeasure ((hH T).integrable one_le_two))).congr hstop
  · have h := (hW.adapted t).sub (adapted_integral_min hI.isStronglyPredictable t t)
    simp only [min_self] at h
    exact h.stronglyMeasurable

/-- **Girsanov's theorem for a bounded integrand**, with continuous paths. Let `W` be a real
Brownian motion for the filtration `ℱ` with almost surely continuous paths, and let `I` be an Itô
integral against `W` of a predictable process `H` which is bounded on `(0, T]`. Under the measure
with density `exp (I T - 1/2 ∫ s in (0, T], H s ^ 2)` the process `W t - ∫ s in (0, min t T], H s`
is a Brownian motion, almost all of whose paths are continuous. -/
theorem isBrownianReal_sub_integral (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    IsBrownianReal (fun t ω ↦ W t ω - ∫ s, H s ω ∂timeMeasure (min t T))
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)) :=
  hI.isBrownianReal_sub_integral_of_integral_eq_one hW hWc (hI.integral_stochasticExponential hW hK)

end TauCeti.Probability.IsItoIntegral
