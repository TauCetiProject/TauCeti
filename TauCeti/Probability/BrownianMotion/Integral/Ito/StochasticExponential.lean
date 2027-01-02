/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.ExponentialMartingale
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.BrownianMotion.GridExponential.Congruence
import TauCeti.Probability.BrownianMotion.GridExponential.Limit
import TauCeti.Probability.BrownianMotion.Integral.Energy.Localization
import TauCeti.Probability.Finance.SimpleStrategy.BoundedApproximation
import TauCeti.Probability.Process.TimeIntegral

/-!
# The stochastic exponential of an Itô integral

Let `W` be a real Brownian motion and `I` an Itô integral of a predictable process `H` against
`W`. The stochastic exponential of `I` is `exp (I t - 1/2 ∫ s in (0, t], H s ^ 2)`. This file gives
its algebraic and measurability properties, and shows that its value at `T` is square integrable if
`H` is bounded on the finite horizon `(0, T]`. That this value has expectation one, and that its
conditional expectation given the σ-algebra at a time `s ≤ T` is the value at `s`, is proved under
Novikov's condition, and in particular for bounded `H`, in
`TauCeti.Probability.BrownianMotion.Integral.Ito.Novikov`. An Itô integral is only determined up to
indistinguishability and need not be adapted.

For a step process `H` the exponential is the finite Gaussian product of
`TauCeti.Probability.gridExponentialProcess`, whose second moments are bounded in terms of the time
and a bound for the heights, not of the grid. A bounded predictable process is a limit of step
processes with the same bound. The exponentials converge in probability, so that the bound of the
second moments passes to the limit.

## Main definitions

* `TauCeti.Probability.stochasticExponential`: the process
  `exp (I t - 1/2 ∫ s in (0, t], H s ^ 2)`.

## Main results

* `TauCeti.Probability.stoppedProcess_stochasticExponential`: stopping the exponential amounts to
  stopping `I` and cutting off `H`.
* `TauCeti.Probability.stochasticExponential_ite_le`: the case of a fixed time.
* `TauCeti.Probability.stochasticExponential_add`: the exponential of a sum, on paths on which both
  integrands are square integrable up to the time.
* `MeasureTheory.StronglyAdapted.stochasticExponential`: the exponential is strongly adapted if `I`
  is strongly adapted and `H` is strongly progressive.
* `TauCeti.Probability.IsItoIntegral.stochasticExponential_apply_zero_ae_eq_one`: the stochastic
  exponential of an Itô integral almost surely starts at one.
* `TauCeti.Probability.IsItoIntegral.aestronglyMeasurable_stochasticExponential` and
  `TauCeti.Probability.IsItoIntegral.ae_continuous_stochasticExponential`: without a bound on `H`,
  the exponential is almost everywhere strongly measurable at every time if `W` is adapted, and
  almost all its paths are continuous.
* `TauCeti.Probability.IsItoIntegral.memLp_two_stochasticExponential`: for `H` bounded on `(0, T]`,
  the exponential is square integrable at `T`.
* `TauCeti.Probability.IsItoIntegral.absolutelyContinuous_withDensity_stochasticExponential`: for
  every `H` and every adapted `W` the original measure is absolutely continuous with respect to the
  one with the exponential at `T` as density.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, Section 3.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W H I : ℝ≥0 → Ω → ℝ}

/-- The **stochastic exponential** `exp (I t - 1/2 ∫ s in (0, t], H s ^ 2)` of a process `I`, meant
to be an Itô integral of `H` against Brownian motion. -/
noncomputable def stochasticExponential (I H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  exp (I t ω - (∫ s, H s ω ^ 2 ∂timeMeasure t) / 2)

/-- Unfolding lemma for `stochasticExponential`. -/
theorem stochasticExponential_def (I H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    stochasticExponential I H t ω = exp (I t ω - (∫ s, H s ω ^ 2 ∂timeMeasure t) / 2) :=
  (rfl)

/-- The stochastic exponential is strictly positive. -/
theorem stochasticExponential_pos (I H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < stochasticExponential I H t ω :=
  exp_pos _

/-- At time zero the stochastic exponential is `exp (I 0)`. For an Itô integral `I` this is almost
surely `1`, see `TauCeti.Probability.IsItoIntegral.stochasticExponential_apply_zero_ae_eq_one`. -/
@[simp]
theorem stochasticExponential_apply_zero (I H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stochasticExponential I H 0 ω = exp (I 0 ω) := by
  simp [stochasticExponential_def]

/-- The exponential of the zero process with zero integrand is constantly `1`. -/
@[simp]
theorem stochasticExponential_zero : stochasticExponential (0 : ℝ≥0 → Ω → ℝ) 0 = 1 := by
  ext t ω
  simp [stochasticExponential_def]

/-- For a constant integrand `θ` the stochastic exponential is the exponential martingale of
Brownian motion with parameter `θ`. -/
theorem stochasticExponential_const (θ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    stochasticExponential (θ • W) (fun _ _ ↦ θ) = exponentialMartingale θ W := by
  ext t ω
  simp [stochasticExponential_def, exponentialMartingale_def, measureReal_def, mul_comm]

/-- Stopping the stochastic exponential at a random time `τ` amounts to stopping `I` at `τ` and to
cutting off `H` after `τ`. The time `τ` need not be a stopping time. -/
theorem stoppedProcess_stochasticExponential (I H : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (stochasticExponential I H) τ = stochasticExponential (stoppedProcess I τ)
      fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0 := by
  ext t ω
  have h : ∫ s, (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) ^ 2 ∂timeMeasure t =
      ∫ s, H s ω ^ 2 ∂timeMeasure (min (t : WithTop ℝ≥0) (τ ω)).untopA := by
    cases τ ω with
    | top => simp only [le_top, ite_true, min_top_right, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe]
    | coe T =>
      rw [← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
        min_comm]
      simp only [WithTop.coe_le_coe, ite_pow, zero_pow two_ne_zero, integral_ite_le_timeMeasure]
  simp only [stoppedProcess, stochasticExponential_def, h]

/-- Stopping `I` at a fixed time `T` and cutting off `H` after `T` stops the stochastic exponential
at `T`. -/
theorem stochasticExponential_ite_le (I H : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    stochasticExponential (fun t ω ↦ I (min t T) ω) (fun t ω ↦ if t ≤ T then H t ω else 0) t ω =
      stochasticExponential I H (min t T) ω := by
  simp only [stochasticExponential_def, ite_pow, zero_pow two_ne_zero, integral_ite_le_timeMeasure,
    min_comm T t]

/-- The product rule: on a path on which both integrands are square integrable up to time `t`, the
exponential of a sum at time `t` is the product of the exponentials, corrected by the integral of
the product of the integrands. -/
theorem stochasticExponential_add {G J : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω}
    (hH : MemLp (H · ω) 2 (timeMeasure t)) (hG : MemLp (G · ω) 2 (timeMeasure t)) :
    stochasticExponential (I + J) (H + G) t ω = stochasticExponential I H t ω *
      stochasticExponential J G t ω * exp (-∫ s, H s ω * G s ω ∂timeMeasure t) := by
  simp only [stochasticExponential_def, Pi.add_apply, hH.integral_add_sq hG, ← exp_add]
  exact congrArg exp (by ring)

/-- The stochastic exponential of a strongly adapted process `I` with a strongly progressive
integrand `H` is strongly adapted. -/
theorem _root_.MeasureTheory.StronglyAdapted.stochasticExponential (hI : StronglyAdapted ℱ I)
    (hH : IsStronglyProgressive ℱ H) :
    StronglyAdapted ℱ (TauCeti.Probability.stochasticExponential I H) := fun t ↦ by
  simp only [funext (stochasticExponential_def I H t), div_eq_mul_inv, sq,
    timeMeasure_eq_nnvolume_restrict]
  exact continuous_exp.comp_stronglyMeasurable ((hI t).sub
    ((((hH.mul hH).integral_Ioc TauCeti.nnvolume 0).stronglyAdapted t).mul_const _))

/-- On a horizon `[0, T]` on which `H` is bounded by `K`, there are elementary exponentials whose
heights are bounded by `K` and which converge in probability to the stochastic exponential of an Itô
integral of `H` against Brownian motion at time `T`. -/
private theorem exists_tendstoInMeasure_gridExponentialProcess
    (hW : IsFilteredPreBrownianReal ℱ W P) (hI : IsItoIntegral ℱ P W H I) {T : ℝ≥0} {K : ℝ}
    (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    ∃ (n : ℕ → ℕ) (τ : ℕ → ℕ → ℝ≥0) (a : ℕ → ℕ → Ω → ℝ),
      (∀ m, MonotoneOn (τ m) (Iic (n m))) ∧
      (∀ m j, j < n m → Measurable[ℱ (τ m j)] (a m j)) ∧
      (∀ m j, j < n m → ∀ ω, |a m j ω| ≤ K) ∧
      TendstoInMeasure P (fun m ↦ gridExponentialProcess (τ m) (a m) W (n m) T) atTop
        (stochasticExponential I H T) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨n, τ, a, -, hτ, ha, haK, hlim⟩ :=
    ℱ.exists_seq_simpleHolding_tendsto_eLpNorm_timeMeasure_of_bound P T hI.isStronglyPredictable hK
  have hτ' m := (hτ m).monotoneOn
  refine ⟨n, τ, a, hτ', fun m j hj ↦ (ha m j hj).measurable, haK, ?_⟩
  have hpred m := Finance.isStronglyPredictable_simpleHolding (ha m)
  -- the elementary integrals converge
  have hgain := hI.tendstoInMeasure_simpleGains_of_le hW le_rfl hτ' ha fun ε hε ↦
    IsStronglyPredictable.tendsto_measure_lintegral_enorm_sub_sq_of_tendsto_eLpNorm hpred
      (fun _ ↦ hI.isStronglyPredictable) hlim hε
  -- the energies converge
  have hHT : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P) :=
    .of_bound (hI.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable K hK
  have henergy : TendstoInMeasure P
      (fun m ω ↦ ∫ s, Finance.simpleHolding (τ m) (n m) (a m) s ω ^ 2 ∂timeMeasure T) atTop
      (fun ω ↦ ∫ s, H s ω ^ 2 ∂timeMeasure T) := by
    have h := tendsto_eLpNorm_integral_norm_sq_sub hHT hlim
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h
  have hexp m := funext (gridExponentialProcess_eq_exp_simpleGains_sub_integral_sq_div_two
    (a := a m) (W := W) (hτ' m) T)
  simp only [hexp, funext (stochasticExponential_def I H T)]
  refine hgain.continuous_comp₂ henergy (φ := fun x y ↦ exp (x - y / 2)) (by fun_prop)
    (.of_forall fun m ↦ ?_)
  rw [← hexp]
  exact ((hW.adapted.stronglyAdapted_gridExponentialProcess (hτ' m)
    (fun j hj ↦ (ha m j hj).measurable) T).mono (ℱ.le T)).aestronglyMeasurable

variable {T : ℝ≥0} {K : ℝ}

namespace IsItoIntegral

/-- The stochastic exponential of an Itô integral is almost surely `1` at time zero. -/
theorem stochasticExponential_apply_zero_ae_eq_one (hI : IsItoIntegral ℱ P W H I) :
    stochasticExponential I H 0 =ᵐ[P] 1 := by
  filter_upwards [hI.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

/-- The stochastic exponential of an Itô integral against an adapted process `W` is almost
everywhere strongly measurable at every time. The integral need not be adapted. -/
theorem aestronglyMeasurable_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : Adapted ℱ W) (t : ℝ≥0) : AEStronglyMeasurable (stochasticExponential I H t) P := by
  simp only [funext (stochasticExponential_def I H t), div_eq_mul_inv]
  exact continuous_exp.comp_aestronglyMeasurable ((hI.aestronglyMeasurable hW t).sub
    (((hI.isStronglyPredictable.stronglyAdapted_integral_sq_timeMeasure t).mono
      (ℱ.le t)).aestronglyMeasurable.mul_const _))

/-- Almost every path of the stochastic exponential of an Itô integral is continuous. -/
theorem ae_continuous_stochasticExponential (hI : IsItoIntegral ℱ P W H I) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ stochasticExponential I H t ω := by
  filter_upwards [hI.ae_continuous,
    hI.locallyBrownianIntegrable.ae_continuous_integral_sq_timeMeasure] with ω hω hE
  simp only [stochasticExponential_def]
  fun_prop

/-- Let `H` be bounded on `(0, T]`. Then the stochastic exponential of an Itô integral of `H`
against Brownian motion is square integrable at time `T`. -/
theorem memLp_two_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hK : ∀ᵐ p ∂(timeMeasure T).prod P, |H p.1 p.2| ≤ K) :
    MemLp (stochasticExponential I H T) 2 P := by
  obtain ⟨n, τ, a, hτ, ha, haK, hZ⟩ := exists_tendstoInMeasure_gridExponentialProcess hW hI hK
  -- clip the grids at time `T`
  simp only [fun m ↦ gridExponentialProcess_eq_gridExponential_ite (hτ m) (a m) W T] at hZ
  refine hW.memLp_two_of_tendstoInMeasure_gridExponential (K := K) (T := T)
    (fun m i hi j hj hij ↦ min_le_min_left T (hτ m hi hj hij))
    (fun m j hj ↦ min_comm T (τ m j) ▸ (Finance.stronglyMeasurable_ite_le_min
      (fun j hj ↦ (ha m j hj).stronglyMeasurable) T hj).measurable)
    (fun m j hj ↦ .of_forall fun ω ↦ ?_)
    (fun m ↦ (sub_le_self _ (NNReal.coe_nonneg _)).trans (NNReal.coe_le_coe.2 (min_le_left _ _))) hZ
  split_ifs
  exacts [haK m j hj ω, abs_zero.trans_le ((abs_nonneg _).trans (haK m j hj ω))]

/-- The stochastic exponential of an Itô integral against an adapted process `W` is a strictly
positive density: the original measure is absolutely continuous with respect to the measure with
this density. The converse holds for every density. -/
theorem absolutelyContinuous_withDensity_stochasticExponential (hI : IsItoIntegral ℱ P W H I)
    (hW : Adapted ℱ W) (T : ℝ≥0) :
    P ≪ P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω) :=
  withDensity_absolutelyContinuous'
    (hI.aestronglyMeasurable_stochasticExponential hW T).aemeasurable.ennreal_ofReal
    (.of_forall fun ω ↦ (ENNReal.ofReal_pos.2 (stochasticExponential_pos I H T ω)).ne')

end IsItoIntegral

end TauCeti.Probability
