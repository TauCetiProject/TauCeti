/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
public import TauCeti.Probability.BrownianMotion.Integral.Wiener
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Deterministic integrands in the predictable Brownian integral

For a Brownian motion relative to an arbitrary filtration, the predictable L² integral
of a deterministic integrand equals its Wiener integral, and any Itô integral of a deterministic
`L²` integrand agrees almost surely at each horizon with the Wiener integral
(`TauCeti.Probability.IsFilteredPreBrownianReal.ae_eq_wienerIntegral_of_isItoIntegral`,
`TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_wienerIntegral`).
Deterministic time L² classes are viewed as predictable classes using Mathlib's native pullback
`Lp.compMeasurePreserving` along the time projection, bundled as the linear isometry
`Lp.compMeasurePreservingₗᵢ`. This comparison concerns the
terminal L² integral at a finite horizon and needs no sample-path continuity.

The identification follows from the common elementary increment formula and continuity
of the two linear maps, using the uniqueness theorem for the Wiener integral.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The predictable Brownian integral agrees with the Wiener integral on every
deterministic L² class, embedded by isometric pullback along the time projection. -/
@[simp]
theorem l2Integral_compMeasurePreserving_fst (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    letI := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
    letI : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    hW.l2Integral T
        (Lp.compMeasurePreserving Prod.fst
          (ℱ.measurePreserving_fst_predictableMeasure P T) f) =
      hW.toIsPreBrownianReal.wienerIntegral T f := by
  let := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let hf := ℱ.measurePreserving_fst_predictableMeasure P T
  have hmap : (hW.l2Integral T).toContinuousLinearMap.comp
      (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hf).toContinuousLinearMap =
      (hW.toIsPreBrownianReal.wienerIntegral T).toContinuousLinearMap := by
    apply hW.toIsPreBrownianReal.eq_wienerIntegral T
    intro t ht
    have hstep : Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hf
        (indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top _ _) (1 : ℝ)) =
        indicatorConstLp 2
          (measurableSet_predictable_Ioc_prod 0 t (𝓕 := ℱ) MeasurableSet.univ)
          (measure_ne_top _ _) 1 := by
      rw [Lp.compMeasurePreservingₗᵢ_apply, Lp.indicatorConstLp_compMeasurePreserving,
        indicatorConstLp_inj _ _ _ _ one_ne_zero]
      filter_upwards [hf.quasiMeasurePreserving.ae (ae_mem_Ioc_timeMeasure T)] with p hp
      simp [hp.1]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      hstep]
    apply Lp.ext
    filter_upwards [hW.coeFn_l2Integral_indicatorConstLp_Ioc_prod_of_le
      (s := 0) (t := t) bot_le ht MeasurableSet.univ 1,
      hW.toIsPreBrownianReal.coeFn_toL2 t,
      hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω htω hzero
    simpa only [indicator_univ, one_mul, hzero, sub_zero, htω] using hω
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    Lp.compMeasurePreservingₗᵢ_apply] using
    congrArg (fun J : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P ↦ J f) hmap

/-- Any `L²` representative of a deterministic integrand lifted to the predictable time-product
measure has the same `l2Integral` as its `wienerIntegral`. -/
theorem l2Integral_uncurry_eq_wienerIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) {h : ℝ≥0 → ℝ} (hh : MemLp h 2 (timeMeasure T))
    (hh_pred : MemLp (Function.uncurry fun t (_ : Ω) ↦ h t) 2 (ℱ.predictableMeasure P T)) :
    letI := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
    hW.l2Integral T (hh_pred.toLp (Function.uncurry fun t (_ : Ω) ↦ h t)) =
      hW.toIsPreBrownianReal.wienerIntegral T (hh.toLp h) := by
  let := hW.toIsPreBrownianReal.hasLaw_eval 0 |>.isProbabilityMeasure
  have hcomp : hh_pred.toLp (Function.uncurry fun t (_ : Ω) ↦ h t) =
      Lp.compMeasurePreserving Prod.fst (ℱ.measurePreserving_fst_predictableMeasure P T)
        (hh.toLp h) := by
    rw [Lp.toLp_compMeasurePreserving hh (ℱ.measurePreserving_fst_predictableMeasure P T)]
    exact MemLp.toLp_congr hh_pred
      (hh.comp_measurePreserving (ℱ.measurePreserving_fst_predictableMeasure P T))
      Filter.EventuallyEq.rfl
  rw [hcomp, hW.l2Integral_compMeasurePreserving_fst T (hh.toLp h)]

/-- **Deterministic L² bridge.** For a measurable deterministic integrand `h` in `L²` on every
finite horizon, any Itô integral agrees almost surely at each horizon `T` with the Wiener
integral of `h`. -/
theorem ae_eq_wienerIntegral_of_isItoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {h : ℝ≥0 → ℝ} {I : ℝ≥0 → Ω → ℝ} (hm : Measurable h)
    (hLp : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T))
    (hI : IsItoIntegral ℱ P W (fun t _ ↦ h t) I) (T : ℝ≥0) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T ((hLp T).toLp h) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi := TauCeti.brownianIntegrable_fst (ℱ := ℱ) (P := P) hm hLp
  refine (hI.ae_eq_l2Integral hW hbi T).trans ?_
  rw [hW.l2Integral_uncurry_eq_wienerIntegral T (hLp T) (hbi.memLp_predictableMeasure T)]

/-- **Deterministic L² characterization.** For a measurable deterministic integrand `h` in `L²` on
every finite horizon, an almost surely continuous process `I` is an Itô integral of `h` if and
only if `I T` agrees almost surely with the Wiener integral of `h` at every horizon `T`. -/
theorem isItoIntegral_iff_ae_eq_wienerIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {h : ℝ≥0 → ℝ} {I : ℝ≥0 → Ω → ℝ} (hm : Measurable h)
    (hLp : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T))
    (hIcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) :
    letI := (hW.hasLaw_eval 0).isProbabilityMeasure
    IsItoIntegral ℱ P W (fun t _ ↦ h t) I ↔
      ∀ T : ℝ≥0, I T =ᵐ[P] hW.toIsPreBrownianReal.wienerIntegral T ((hLp T).toLp h) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi := TauCeti.brownianIntegrable_fst (ℱ := ℱ) (P := P) hm hLp
  rw [hW.isItoIntegral_iff_ae_eq_l2Integral hbi hIcont]
  refine forall_congr' fun T ↦ ?_
  rw [hW.l2Integral_uncurry_eq_wienerIntegral T (hLp T) (hbi.memLp_predictableMeasure T)]

end TauCeti.Probability.IsFilteredPreBrownianReal
