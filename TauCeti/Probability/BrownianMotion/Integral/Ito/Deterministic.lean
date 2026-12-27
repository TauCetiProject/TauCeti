/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Deterministic
public import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Integral.ByParts
import TauCeti.Probability.BrownianMotion.Integral.Ito.L2
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.BrownianMotion.Version

/-!
# Deterministic integrands in the Itô integral

For a pre-Brownian motion relative to an arbitrary filtration and a measurable deterministic
integrand in `L²(timeMeasure T)` on every finite horizon, any Itô integral agrees almost surely
at each horizon with the Wiener integral
(`TauCeti.Probability.IsFilteredPreBrownianReal.ae_eq_wienerIntegral_of_isItoIntegral`), and this
characterizes `TauCeti.Probability.IsItoIntegral` for deterministic `L²` integrands
(`TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_wienerIntegral`). The
covariance of the values at `s` and `t` of such integrals of `h` and `k` is `∫₀^{s ∧ t} h k`
(`TauCeti.Probability.IsFilteredPreBrownianReal.covariance_of_isItoIntegral`).

Every such integrand has an Itô integral, without path continuity of the pre-Brownian motion
(`TauCeti.Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_of_memLp`). For a
differentiable integrand `h` it is `h t B t - ∫₀ᵗ h' u B u du`, by parts along the paths of a
Brownian modification `B`
(`TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_mul_sub_integral`).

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
  rw [hW.l2Integral_uncurry_eq_wienerIntegral T (hLp T)]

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
  rw [hW.l2Integral_uncurry_eq_wienerIntegral T (hLp T)]

/-- A deterministic integrand of an Itô integral is measurable and square integrable on every
finite horizon, so it has finite expected square energy. -/
theorem brownianIntegrable_of_isItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P) {h : ℝ≥0 → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral ℱ P W (fun t _ ↦ h t) I) :
    BrownianIntegrable ℱ P fun t _ ↦ h t := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ω, hω⟩ := hI.locallyBrownianIntegrable.ae_memLp_timeMeasure.exists
  exact brownianIntegrable_fst
    (hI.isStronglyPredictable.stronglyMeasurable_path (ω := ω)).measurable hω

/-- **Covariance of deterministic Itô integrals.** For Itô integrals `I` and `J` of deterministic
integrands `h` and `k`, the covariance of `I s` and `J t` is `∫₀^{s ∧ t} h k`. -/
theorem covariance_of_isItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P) {h k : ℝ≥0 → ℝ}
    {I J : ℝ≥0 → Ω → ℝ} (hI : IsItoIntegral ℱ P W (fun t _ ↦ h t) I)
    (hJ : IsItoIntegral ℱ P W (fun t _ ↦ k t) J) (s t : ℝ≥0) :
    cov[I s, J t; P] = ∫ r, h r * k r ∂timeMeasure (min s t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [IsItoIntegral.covariance_eq hW (hW.brownianIntegrable_of_isItoIntegral hI)
    (hW.brownianIntegrable_of_isItoIntegral hJ) hI hJ, integral_fun_fst fun r ↦ h r * k r,
    probReal_univ, one_smul]

/-- **Existence for deterministic integrands.** Every measurable deterministic `h` in `L²` on every
finite horizon has an Itô integral, without path continuity of `W`. The integral is not claimed to
be adapted, only almost surely equal to an adapted process at each time. -/
theorem exists_isItoIntegral_of_memLp (hW : IsFilteredPreBrownianReal ℱ W P) {h : ℝ≥0 → ℝ}
    (hm : Measurable h) (hLp : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T)) :
    ∃ I, IsItoIntegral ℱ P W (fun t _ ↦ h t) I := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- Integrate against a continuous modification of `W`, relative to its natural filtration.
  obtain ⟨B, hBm, hc, hB, hBW⟩ := hW.toIsPreBrownianReal.exists_continuous_modification
  have hBf := hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    fun t ↦ (hBm t).stronglyMeasurable
  obtain ⟨I, hI, -⟩ := (brownianIntegrable_fst hm hLp).exists_isItoIntegral hBf (.of_forall hc)
  refine ⟨I, (hW.isItoIntegral_iff_ae_eq_wienerIntegral hm hLp hI.ae_continuous).2 fun T ↦ ?_⟩
  rw [← hB.toIsPreBrownianReal.wienerIntegral_congr hW.toIsPreBrownianReal T fun t _ ↦ hBW t]
  exact hBf.ae_eq_wienerIntegral_of_isItoIntegral hm hLp hI T

/-- **Integration by parts for deterministic integrands.** Let `h` be continuous on `[0, ∞)` and
differentiable on `(0, ∞)` with derivative `h'`, interval integrable on every finite horizon. For
every Brownian modification `B` of `W`, the process `h t B t - ∫₀ᵗ h' u B u du` is an Itô integral
of `h` against `W`. -/
theorem isItoIntegral_mul_sub_integral (hW : IsFilteredPreBrownianReal ℱ W P)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBW : ∀ t, B t =ᵐ[P] W t) {h h' : ℝ → ℝ}
    (hh : ContinuousOn h (Ici 0)) (hderiv : ∀ x, 0 < x → HasDerivAt h (h' x) x)
    (hint : ∀ T : ℝ≥0, IntervalIntegrable h' volume 0 T) :
    IsItoIntegral ℱ P W (fun t _ ↦ h t) fun t ω ↦
      h t * B t ω - ∫ u in (0 : ℝ)..t, h' u * B u.toNNReal ω := by
  have hc : Continuous fun t : ℝ≥0 ↦ h t :=
    hh.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
  have hL (T : ℝ≥0) := hc.memLp_timeMeasure 2 T
  refine (hW.isItoIntegral_iff_ae_eq_wienerIntegral hc.measurable hL ?_).2 fun T ↦ ?_
  · filter_upwards [hB.cont] with ω hω
    refine (hc.mul hω).sub (continuous_iff_continuousAt.2 fun t ↦ ?_)
    have hp := intervalIntegral.continuousOn_primitive_interval'
      ((hint (t + 1)).mul_continuousOn (hω.comp continuous_real_toNNReal).continuousOn)
      left_mem_uIcc
    refine (hp.comp NNReal.continuous_coe.continuousOn fun u hu ↦ ?_).continuousAt
      (Iic_mem_nhds (lt_add_one t))
    rw [uIcc_of_le (t + 1).coe_nonneg]
    exact ⟨u.coe_nonneg, NNReal.coe_le_coe.2 hu⟩
  · rw [hW.toIsPreBrownianReal.wienerIntegral_congr hB.toIsPreBrownianReal T
      fun t _ ↦ (hBW t).symm]
    exact (hB.toIsPreBrownianReal.wienerIntegral_ae_eq_mul_sub_integral
      (hh.mono Icc_subset_Ici_self) (fun x hx ↦ hderiv x hx.1) (hint T) (hL T).coeFn_toLp
      (hB.aestronglyMeasurable_uncurry_toNNReal _)).symm

end TauCeti.Probability.IsFilteredPreBrownianReal
