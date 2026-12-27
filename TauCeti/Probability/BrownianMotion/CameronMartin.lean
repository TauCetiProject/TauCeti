/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.Integral.Wiener
public import TauCeti.Probability.RandomField.GaussianField.Law
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Probability.BrownianMotion.Integral.Ito.Deterministic
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.RandomField.GaussianField.MeanShift

/-!
# The Cameron–Martin theorem for Brownian motion

Let `B` be a Brownian motion, `T` a finite horizon and `h` a deterministic function on `[0, T]`. The
laws of the paths of `B` and of `B + h` on `[0, T]`, as measures on `Set.Iic T → ℝ`, are either
mutually absolutely continuous or mutually singular. They are mutually absolutely continuous exactly
when `h t = ∫₀ᵗ u` for all `t ≤ T`, with a velocity `u` in `L²(0, T)`; the law of `B + h` is then
the law of `B` under the measure with density `exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)`. No regularity of `h` is
assumed.

The covariance `min s t` of `B` is the inner product in `L²(0, T)` of the indicators of `(0, s]` and
`(0, t]`, and `∫₀ᵗ u` is the inner product of `u` with the indicator of `(0, t]`. So the theorem is
the one for Gaussian field laws (`TauCeti.IsGaussianFieldLaw.map_tilted` and
`TauCeti.IsGaussianFieldLaw.mutuallySingular_of_forall_exists_inner_ne`), with the Wiener integral
of `u` as the variable that shifts the mean.

## Main definitions

* `TauCeti.Probability.IsCameronMartinShift T h u`: `h` is the integral from `0` of the square
  integrable velocity `u` on `[0, T]`.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.map_add_eq_map_withDensity`: the Cameron–Martin density, with
  the exponent written as a Wiener integral.
  `TauCeti.Probability.IsFilteredPreBrownianReal.map_add_eq_map_withDensity` writes it as an Itô
  integral.
* `ProbabilityTheory.IsPreBrownianReal.isGaussianFieldLaw_map_add`: the law of `B + h` is Gaussian
  with mean `h` and covariance `min s t`.
* `ProbabilityTheory.IsPreBrownianReal.mutuallySingular_map_add`: the laws are mutually singular
  when `h` has no square integrable velocity.
* `ProbabilityTheory.IsPreBrownianReal.map_add_absolutelyContinuous_iff` and
  `ProbabilityTheory.IsPreBrownianReal.map_add_equiv_iff`: the criteria for absolute continuity and
  for mutual absolute continuity.
* `TauCeti.Probability.IsCameronMartinShift.ae_eq`: the velocity is unique up to a null set.
* `TauCeti.Probability.IsCameronMartinShift.continuousOn`: a shift is continuous on `[0, T]`.
* `TauCeti.Probability.exists_isCameronMartinShift_iff`: a function is a Cameron–Martin shift for
  some velocity if and only if it vanishes at `0`, is absolutely continuous on `[0, T]` and has a
  square integrable derivative there.
* `TauCeti.Probability.IsCameronMartinShift.deriv_ae_eq`: the velocity is the derivative almost
  everywhere.
* `TauCeti.Probability.IsCameronMartinShift.tendsto_sq_div`: `h t ^ 2 / t` tends to `0` as `t`
  decreases to `0`.

The Gaussian field law, the singularity theorem and the criteria assume that the random path is
almost everywhere measurable, which holds for every Brownian motion with almost surely continuous
paths (`ProbabilityTheory.IsBrownianReal.aemeasurable_pi`).

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, Chapter VIII.
* P. Mörters, Y. Peres, *Brownian Motion*, Theorem 1.38.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open Finsupp (linearCombination)
open scoped NNReal ENNReal RealInnerProductSpace Topology

namespace TauCeti.Probability

variable {T : ℝ≥0} {h k u v : ℝ≥0 → ℝ}

/-- `h` is a **Cameron–Martin shift** on `[0, T]` with velocity `u`: the function `u` is strongly
measurable, it is square integrable on `(0, T]`, and `h t = ∫₀ᵗ u` for every `t ≤ T`. -/
structure IsCameronMartinShift (T : ℝ≥0) (h u : ℝ≥0 → ℝ) : Prop where
  /-- The velocity is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable u
  /-- The velocity is square integrable up to the horizon. -/
  memLp : MemLp u 2 (timeMeasure T)
  /-- The shift is the integral of the velocity. -/
  eq_integral : ∀ t ≤ T, h t = ∫ s, u s ∂timeMeasure t

/-- The linear function of slope `θ` is a Cameron–Martin shift with constant velocity `θ`. -/
theorem isCameronMartinShift_mul (T : ℝ≥0) (θ : ℝ) :
    IsCameronMartinShift T (fun t ↦ θ * t) fun _ ↦ θ :=
  ⟨stronglyMeasurable_const, memLp_const θ, fun t _ ↦ by simp [measureReal_def, mul_comm]⟩

namespace IsCameronMartinShift

/-- A Cameron–Martin shift starts at `0`. -/
theorem eval_zero (hh : IsCameronMartinShift T h u) : h 0 = 0 := by
  simpa using hh.eq_integral 0 zero_le

/-- A Cameron–Martin shift on `[0, T]` is one on every shorter horizon. -/
theorem mono (hh : IsCameronMartinShift T h u) {S : ℝ≥0} (hST : S ≤ T) :
    IsCameronMartinShift S h u :=
  ⟨hh.stronglyMeasurable, hh.memLp.mono_measure (timeMeasure_mono hST),
    fun t ht ↦ hh.eq_integral t (ht.trans hST)⟩

/-- Only the values of the shift on `[0, T]` matter, and the velocity matters up to a null set. -/
theorem congr (hh : IsCameronMartinShift T h u) (hhk : EqOn h k (Iic T))
    (hv : StronglyMeasurable v) (huv : u =ᵐ[timeMeasure T] v) : IsCameronMartinShift T k v :=
  ⟨hv, hh.memLp.ae_eq huv, fun t ht ↦ by
    rw [← hhk ht, hh.eq_integral t ht]
    exact integral_congr_ae (ae_mono (timeMeasure_mono ht) huv)⟩

/-- A Cameron–Martin shift is continuous on `[0, T]`. -/
theorem continuousOn (hh : IsCameronMartinShift T h u) : ContinuousOn h (Iic T) :=
  (continuousOn_integral_timeMeasure (hh.memLp.integrable one_le_two)).congr hh.eq_integral

/-- The zero function is a Cameron–Martin shift with velocity zero. -/
theorem zero : IsCameronMartinShift T 0 0 :=
  ⟨stronglyMeasurable_zero, MemLp.zero, fun t _ ↦ by simp⟩

/-- Cameron–Martin shifts add, and so do their velocities. -/
theorem add (hh : IsCameronMartinShift T h u) (hk : IsCameronMartinShift T k v) :
    IsCameronMartinShift T (h + k) (u + v) := by
  refine ⟨hh.stronglyMeasurable.add hk.stronglyMeasurable, hh.memLp.add hk.memLp, fun t ht ↦ ?_⟩
  have hu := (hh.mono ht).memLp.integrable one_le_two
  have hv := (hk.mono ht).memLp.integrable one_le_two
  simp only [Pi.add_apply, hh.eq_integral t ht, hk.eq_integral t ht, integral_add hu hv]

/-- A constant multiple of a Cameron–Martin shift is one, with the multiple of the velocity. -/
theorem const_smul (hh : IsCameronMartinShift T h u) (c : ℝ) :
    IsCameronMartinShift T (c • h) (c • u) :=
  ⟨hh.stronglyMeasurable.const_smul c, hh.memLp.const_smul c, fun t ht ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hh.eq_integral t ht, integral_const_mul]⟩

/-- The negative of a Cameron–Martin shift is one, with the negative velocity. -/
theorem neg (hh : IsCameronMartinShift T h u) : IsCameronMartinShift T (-h) (-u) := by
  simpa using hh.const_smul (-1)

/-- Cameron–Martin shifts subtract, and so do their velocities. -/
theorem sub (hh : IsCameronMartinShift T h u) (hk : IsCameronMartinShift T k v) :
    IsCameronMartinShift T (h - k) (u - v) := by
  simpa only [sub_eq_add_neg] using hh.add hk.neg

/-- The `L²` inner product of the indicator of `(0, t]` with the velocity is the value of the shift
at `t`, clipped to the horizon. -/
theorem inner_toLp (hh : IsCameronMartinShift T h u) (t : ℝ≥0) :
    ⟪indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top (timeMeasure T) _) (1 : ℝ),
      hh.memLp.toLp u⟫ = h (min t T) := by
  rw [inner_indicatorConstLp_Iic_timeMeasure, hh.eq_integral _ (min_le_right t T)]
  exact integral_congr_ae (ae_mono (timeMeasure_mono (min_le_right t T)) hh.memLp.coeFn_toLp)

/-- The velocity of a Cameron–Martin shift is unique up to a Lebesgue null set. -/
theorem ae_eq (hh : IsCameronMartinShift T h u) (hh' : IsCameronMartinShift T h v) :
    u =ᵐ[timeMeasure T] v := by
  rw [← MemLp.toLp_eq_toLp_iff hh.memLp hh'.memLp, ← sub_eq_zero]
  have hdense := topologicalClosure_span_indicatorConstLp_Iic_eq_top (μ := timeMeasure T)
    fun _ ↦ measure_ne_top _ _
  refine (Submodule.eq_bot_iff _).1 (Submodule.topologicalClosure_eq_top_iff.1 hdense) _ ?_
  exact Submodule.mem_orthogonal_span_range_iff.2 fun t ↦ by
    rw [inner_sub_right, hh.inner_toLp, hh'.inner_toLp, sub_self]

/-- The Cauchy–Schwarz bound `(h t)² ≤ t ∫₀ᵗ u²` for a Cameron–Martin shift. -/
theorem sq_le (hh : IsCameronMartinShift T h u) {t : ℝ≥0} (ht : t ≤ T) :
    h t ^ 2 ≤ t * ∫ s, u s ^ 2 ∂timeMeasure t := by
  simpa [hh.eq_integral t ht, measureReal_def] using
    sq_setIntegral_le_measureReal_mul_setIntegral_sq u univ (measure_ne_top (timeMeasure t) _)
      (hh.mono ht).memLp.integrable_sq.integrableOn

/-- A Cameron–Martin shift on a horizon `T > 0` is `o(√t)` at `0`: the quotient `(h t)² / t` tends
to `0` as `t` decreases to `0`. -/
theorem tendsto_sq_div (hh : IsCameronMartinShift T h u) (hT : 0 < T) :
    Tendsto (fun t : ℝ≥0 ↦ h t ^ 2 / t) (𝓝[>] 0) (𝓝 0) := by
  let w := (Iic T).indicator u
  have hE : Tendsto (fun t ↦ ∫ s, w s ^ 2 ∂timeMeasure t) (𝓝[>] 0) (𝓝 0) := by
    have hc := continuous_integral_timeMeasure fun S ↦
      (hh.memLp.indicator_Iic_timeMeasure S).integrable_sq
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun t ↦ by positivity) ?_ hE
  filter_upwards [Ioc_mem_nhdsGT hT] with t ht
  have hw : ∫ s, w s ^ 2 ∂timeMeasure t = ∫ s, u s ^ 2 ∂timeMeasure t := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Ioc_timeMeasure t] with s hs
    simp [w, hs.2.trans ht.2]
  rw [hw, div_le_iff₀' (by exact_mod_cast ht.1)]
  exact hh.sq_le ht.2

/-- The shift, extended to real time, is the interval integral of its velocity on `[0, T]`. -/
private theorem eq_intervalIntegral (hh : IsCameronMartinShift T h u) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) T) : h r.toNNReal = ∫ x in (0 : ℝ)..r, u x.toNNReal := by
  rw [hh.eq_integral _ (Real.toNNReal_le_iff_le_coe.2 hr.2), integral_timeMeasure,
    Real.coe_toNNReal r hr.1]

/-- A Cameron–Martin shift is absolutely continuous on `[0, T]`. -/
theorem absolutelyContinuousOnInterval (hh : IsCameronMartinShift T h u) :
    AbsolutelyContinuousOnInterval (fun r : ℝ ↦ h r.toNNReal) 0 T := by
  have hu := integrable_timeMeasure_iff.1 (hh.memLp.integrable one_le_two)
  exact (hu.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr
    fun _ hr ↦ (hh.eq_intervalIntegral (uIcc_of_le T.coe_nonneg ▸ hr)).symm

/-- The velocity of a Cameron–Martin shift is its derivative almost everywhere on `(0, T]`. -/
theorem deriv_ae_eq (hh : IsCameronMartinShift T h u) :
    (fun s : ℝ≥0 ↦ deriv (fun r : ℝ ↦ h r.toNNReal) s) =ᵐ[timeMeasure T] u := by
  have hae : ∀ᵐ r ∂(timeMeasure T).map ((↑) : ℝ≥0 → ℝ),
      HasDerivAt (fun r : ℝ ↦ h r.toNNReal) (u r.toNNReal) r := by
    rw [map_coe_timeMeasure, restrict_Ioc_eq_restrict_Icc]
    refine intervalIntegral.ae_hasDerivAt_of_forall_eq_add_integral T.coe_nonneg _
      (integrable_timeMeasure_iff.1 (hh.memLp.integrable one_le_two)) fun r hr ↦ ?_
    simpa [hh.eval_zero] using hh.eq_intervalIntegral hr
  filter_upwards [ae_of_ae_map measurable_coe_nnreal_real.aemeasurable hae] with s hs
  simpa using hs.deriv

end IsCameronMartinShift

/-- A function that vanishes at `0` and is absolutely continuous on `[0, T]` with a square
integrable derivative is a Cameron–Martin shift, with its derivative as velocity. -/
theorem isCameronMartinShift_deriv (h0 : h 0 = 0)
    (hac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ h r.toNNReal) 0 T)
    (hL : MemLp (fun s : ℝ≥0 ↦ deriv (fun r : ℝ ↦ h r.toNNReal) s) 2 (timeMeasure T)) :
    IsCameronMartinShift T h fun s ↦ deriv (fun r : ℝ ↦ h r.toNNReal) s := by
  refine ⟨((measurable_deriv _).comp measurable_coe_nnreal_real).stronglyMeasurable, hL,
    fun t ht ↦ ?_⟩
  rw [integral_coe_timeMeasure t (deriv fun r : ℝ ↦ h r.toNNReal),
    (hac.mono ?_).integral_deriv_eq_sub]
  · simp [h0]
  · rw [uIcc_of_le t.coe_nonneg, uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)

/-- **Description of the Cameron–Martin shifts.** A function is a Cameron–Martin shift on `[0, T]`
for some velocity if and only if it vanishes at `0`, is absolutely continuous on `[0, T]` and has a
square integrable derivative there. -/
theorem exists_isCameronMartinShift_iff : (∃ u, IsCameronMartinShift T h u) ↔
    h 0 = 0 ∧ AbsolutelyContinuousOnInterval (fun r : ℝ ↦ h r.toNNReal) 0 T ∧
      MemLp (fun s : ℝ≥0 ↦ deriv (fun r : ℝ ↦ h r.toNNReal) s) 2 (timeMeasure T) :=
  ⟨fun ⟨_, hh⟩ ↦ ⟨hh.eval_zero, hh.absolutelyContinuousOnInterval,
      hh.memLp.ae_eq hh.deriv_ae_eq.symm⟩,
    fun ⟨h0, hac, hL⟩ ↦ ⟨_, isCameronMartinShift_deriv h0 hac hL⟩⟩

end TauCeti.Probability

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {h u : ℝ≥0 → ℝ}

/-- The law on `[0, T]` of a Brownian path is the centered Gaussian field law with covariance
`min s t`, if the random path is almost everywhere measurable. -/
theorem isGaussianFieldLaw_map (hB : IsPreBrownianReal B P)
    (hm : AEMeasurable (fun ω (t : Iic T) ↦ B t ω) P) :
    IsGaussianFieldLaw 0 (fun s t : Iic T ↦ min (s : ℝ) t) (P.map fun ω (t : Iic T) ↦ B t ω) := by
  convert (hB.isGaussianProcess.restrict (Iic T)).isGaussianFieldLaw_map hm using 1
  · ext t
    exact (hB.integral_eval t).symm
  · ext s t
    simpa using (hB.covariance_eval s t).symm

/-- The law on `[0, T]` of a Brownian path plus a deterministic function `h` is the Gaussian field
law with mean `h` and covariance `min s t`, if the random path is almost everywhere measurable. -/
theorem isGaussianFieldLaw_map_add (hB : IsPreBrownianReal B P)
    (hm : AEMeasurable (fun ω (t : Iic T) ↦ B t ω) P) (h : ℝ≥0 → ℝ) :
    IsGaussianFieldLaw (fun t : Iic T ↦ h t) (fun s t ↦ min (s : ℝ) t)
      (P.map fun ω (t : Iic T) ↦ B t ω + h t) := by
  have h₁ := (hB.isGaussianFieldLaw_map hm).map_add_right fun t ↦ h t
  rwa [AEMeasurable.map_map_of_aemeasurable (measurable_add_const _).aemeasurable hm,
    zero_add] at h₁

/-- A finite linear combination of Brownian values on `[0, T]` is the Wiener integral of the linear
combination of the indicators. -/
private theorem linearCombination_ae_eq_wienerIntegral (hB : IsPreBrownianReal B P)
    (a : Iic T →₀ ℝ) :
    (fun ω ↦ linearCombination ℝ (fun t : Iic T ↦ B t ω) a) =ᵐ[P]
      hB.wienerIntegral T (linearCombination ℝ (fun t : Iic T ↦ indicatorConstLp 2
        (measurableSet_Iic (a := (t : ℝ≥0))) (measure_ne_top (timeMeasure T) _) (1 : ℝ)) a) := by
  have hw : hB.wienerIntegral T (linearCombination ℝ (fun t : Iic T ↦ indicatorConstLp 2
      (measurableSet_Iic (a := (t : ℝ≥0))) (measure_ne_top (timeMeasure T) _) (1 : ℝ)) a) =
      linearCombination ℝ (fun t : Iic T ↦ hB.toL2 t) a := by
    rw [← LinearIsometry.coe_toLinearMap, Finsupp.apply_linearCombination]
    congr 2
    ext1 t
    simp [min_eq_left (show (t : ℝ≥0) ≤ T from t.property)]
  rw [hw]
  filter_upwards [Lp.coeFn_linearCombination a fun t : Iic T ↦ hB.toL2 t,
    eventuallyEq_sum (s := a.support) fun t _ ↦ (hB.coeFn_toL2 t).const_smul (a t)] with ω hω hω'
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (hω.trans hω').symm

/-- **Cameron–Martin formula for Brownian motion**, in terms of an exponential tilt: if `h` is a
Cameron–Martin shift with velocity `u` on `[0, T]`, the law of `B + h` on `[0, T]` is the law of `B`
under `P` tilted by the Wiener integral of `u`. -/
theorem map_add_eq_map_tilted (hB : IsPreBrownianReal B P) (hh : IsCameronMartinShift T h u) :
    P.map (fun ω (t : Iic T) ↦ B t ω + h t) =
      (P.tilted (hB.wienerIntegral T (hh.memLp.toLp u))).map (fun ω (t : Iic T) ↦ B t ω) := by
  by_cases hm : AEMeasurable (fun ω (t : Iic T) ↦ B t ω) P
  swap
  · -- If the random path is not measurable, both sides are the default value of `Measure.map`.
    have := hB.isGaussianProcess.isProbabilityMeasure
    have hac : P ≪ P.tilted (hB.wienerIntegral T (hh.memLp.toLp u)) := by
      refine absolutelyContinuous_tilted ?_
      simpa using hB.integrable_exp_mul_wienerIntegral T (hh.memLp.toLp u) 1
    have hP : P ≠ 0 := IsProbabilityMeasure.ne_zero P
    rw [Measure.map_of_not_aemeasurable_of_ne_zero (fun hm' ↦ hm ?_) hP,
      Measure.map_of_not_aemeasurable_of_ne_zero (fun hm' ↦ hm (hm'.mono_ac hac))
        fun h0 ↦ hP (Measure.absolutelyContinuous_zero_iff.1 (h0 ▸ hac))]
    exact (hm'.sub_const fun t : Iic T ↦ h t).congr (.of_forall fun ω ↦ by ext t; simp)
  have h₀ := hB.isGaussianFieldLaw_map hm
  refine (hB.isGaussianFieldLaw_map_add hm h).measure_eq ?_
  convert h₀.map_tilted hm (ψ := hB.wienerIntegral T (hh.memLp.toLp u)) fun a ↦
    ((hB.isGaussianProcess_wienerIntegral T).hasGaussianLaw_prodMk (t := hh.memLp.toLp u)).congr
      ((hB.linearCombination_ae_eq_wienerIntegral a).symm.prodMk .rfl) using 1
  ext t
  have ht : (t : ℝ≥0) ≤ T := t.property
  have hBt : B t =ᵐ[P] hB.wienerIntegral T (indicatorConstLp 2 (measurableSet_Iic
      (a := (t : ℝ≥0))) (measure_ne_top (timeMeasure T) _) (1 : ℝ)) := by
    simpa [min_eq_left ht] using (hB.coeFn_toL2 t).symm
  rw [Pi.zero_apply, zero_add, covariance_congr_ae hBt .rfl, hB.covariance_wienerIntegral,
    hh.inner_toLp, min_eq_left ht]

/-- **Cameron–Martin density for Brownian motion.** If `h` is a Cameron–Martin shift with velocity
`u` on `[0, T]`, the law of `B + h` on `[0, T]` is the law of `B` under the measure with density
`exp (∫₀ᵀ u dB - ½ ∫₀ᵀ u²)` with respect to `P`. -/
theorem map_add_eq_map_withDensity (hB : IsPreBrownianReal B P) (hh : IsCameronMartinShift T h u) :
    P.map (fun ω (t : Iic T) ↦ B t ω + h t) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (hB.wienerIntegral T (hh.memLp.toLp u) ω -
        (∫ s, u s ^ 2 ∂timeMeasure T) / 2))).map (fun ω (t : Iic T) ↦ B t ω) := by
  have hint := hB.integral_exp_mul_wienerIntegral_toLp hh.memLp 1
  simp only [one_mul, one_pow] at hint
  rw [hB.map_add_eq_map_tilted hh, Measure.tilted, hint]
  simp only [Real.exp_sub]

/-- **Singular shifts of Brownian motion.** If `h` has no square integrable velocity on `[0, T]`,
the laws of `B + h` and `B` on `[0, T]` are mutually singular. The random path of `B` is assumed to
be almost everywhere measurable. -/
theorem mutuallySingular_map_add (hB : IsPreBrownianReal B P)
    (hm : AEMeasurable (fun ω (t : Iic T) ↦ B t ω) P) (hh : ¬∃ u, IsCameronMartinShift T h u) :
    P.map (fun ω (t : Iic T) ↦ B t ω + h t) ⟂ₘ P.map (fun ω (t : Iic T) ↦ B t ω) := by
  have h₀ := hB.isGaussianFieldLaw_map hm
  refine h₀.mutuallySingular_of_forall_exists_inner_ne (hB.isGaussianFieldLaw_map_add hm h)
    (v := fun t : Iic T ↦ indicatorConstLp 2 (measurableSet_Iic (a := (t : ℝ≥0)))
      (measure_ne_top (timeMeasure T) _) (1 : ℝ)) (fun s t ↦ ?_) fun w ↦ ?_
  · rw [← (hB.wienerIntegral T).inner_map_map]
    simp [hB.inner_toL2, min_eq_left (show (s : ℝ≥0) ≤ T from s.property),
      min_eq_left (show (t : ℝ≥0) ≤ T from t.property)]
  · by_contra! hw
    refine hh ⟨w, Lp.stronglyMeasurable w, Lp.memLp w, fun t ht ↦ ?_⟩
    simpa [inner_indicatorConstLp_Iic_timeMeasure, min_eq_left ht] using (hw ⟨t, ht⟩).symm

/-- **Absolutely continuous shifts of Brownian motion.** The law of `B + h` on `[0, T]` is
absolutely continuous with respect to that of `B` if and only if `h` is a Cameron–Martin shift. The
random path of `B` is assumed to be almost everywhere measurable. -/
theorem map_add_absolutelyContinuous_iff (hB : IsPreBrownianReal B P)
    (hm : AEMeasurable (fun ω (t : Iic T) ↦ B t ω) P) :
    P.map (fun ω (t : Iic T) ↦ B t ω + h t) ≪ P.map (fun ω (t : Iic T) ↦ B t ω) ↔
      ∃ u, IsCameronMartinShift T h u := by
  refine ⟨fun hac ↦ ?_, fun ⟨u, hh⟩ ↦ ?_⟩
  · by_contra hh
    have := (hB.isGaussianFieldLaw_map_add hm h).isProbabilityMeasure
    exact IsProbabilityMeasure.ne_zero _
      (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
        (hB.mutuallySingular_map_add hm hh))
  · rw [hB.map_add_eq_map_tilted hh]
    exact (tilted_absolutelyContinuous P _).map_of_aemeasurable hm

/-- **Cameron–Martin theorem for Brownian motion.** The laws of `B + h` and `B` on `[0, T]` are
mutually absolutely continuous if and only if `h` is a Cameron–Martin shift. Otherwise they are
mutually singular, by `ProbabilityTheory.IsPreBrownianReal.mutuallySingular_map_add`. The random
path of `B` is assumed to be almost everywhere measurable. -/
theorem map_add_equiv_iff (hB : IsPreBrownianReal B P)
    (hm : AEMeasurable (fun ω (t : Iic T) ↦ B t ω) P) :
    (P.map (fun ω (t : Iic T) ↦ B t ω + h t) ≪ P.map (fun ω (t : Iic T) ↦ B t ω) ∧
      P.map (fun ω (t : Iic T) ↦ B t ω) ≪ P.map (fun ω (t : Iic T) ↦ B t ω + h t)) ↔
      ∃ u, IsCameronMartinShift T h u := by
  refine ⟨fun hac ↦ (hB.map_add_absolutelyContinuous_iff hm).1 hac.1, fun ⟨u, hh⟩ ↦
    ⟨(hB.map_add_absolutelyContinuous_iff hm).2 ⟨u, hh⟩, ?_⟩⟩
  rw [hB.map_add_eq_map_tilted hh]
  refine (absolutelyContinuous_tilted ?_).map_of_aemeasurable
    (hm.mono_ac (tilted_absolutelyContinuous P _))
  simpa using hB.integrable_exp_mul_wienerIntegral T (hh.memLp.toLp u) 1

end ProbabilityTheory.IsPreBrownianReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {h u : ℝ≥0 → ℝ}

/-- **Cameron–Martin density with an Itô integral.** If `h` is a Cameron–Martin shift with velocity
`u` on `[0, T]` and `I` is an Itô integral of `u` cut off after `T`, the law of `W + h` on `[0, T]`
is the law of `W` under the measure with density `exp (I_T - ½ ∫₀ᵀ u²)` with respect to `P`. -/
theorem map_add_eq_map_withDensity (hW : IsFilteredPreBrownianReal ℱ W P)
    (hh : IsCameronMartinShift T h u) {I : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W (fun t _ ↦ (Iic T).indicator u t) I) :
    P.map (fun ω (t : Iic T) ↦ W t ω + h t) =
      (P.withDensity fun ω ↦ ENNReal.ofReal (Real.exp (I T ω -
        (∫ s, u s ^ 2 ∂timeMeasure T) / 2))).map (fun ω (t : Iic T) ↦ W t ω) := by
  have hLp := hh.memLp.indicator_Iic_timeMeasure
  have hu : (hLp T).toLp _ = hh.memLp.toLp u := by
    refine (MemLp.toLp_eq_toLp_iff _ _).2 ?_
    filter_upwards [ae_mem_Ioc_timeMeasure T] with s hs
    exact indicator_of_mem (mem_Iic.2 hs.2) u
  have hIT := hW.ae_eq_wienerIntegral_of_isItoIntegral
    (hh.stronglyMeasurable.measurable.indicator measurableSet_Iic) hLp hI T
  rw [hu] at hIT
  rw [hW.toIsPreBrownianReal.map_add_eq_map_withDensity hh]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [hIT] with ω hω
  rw [hω]

end TauCeti.Probability.IsFilteredPreBrownianReal
