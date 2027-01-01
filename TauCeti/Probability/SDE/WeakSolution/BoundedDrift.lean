/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.StochasticExponential
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Process.Filtration.Measurable
public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.BrownianMotion.Integral.Ito.Drift
import TauCeti.Probability.BrownianMotion.Integral.Ito.Girsanov
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.BrownianMotion.Integral.Ito.Map
import TauCeti.Probability.BrownianMotion.Integral.Ito.Novikov
import TauCeti.Probability.BrownianMotion.Integral.Ito.Stopping
import TauCeti.Probability.BrownianMotion.Map
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.BrownianMotion.RandomStart
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Process.PathLaw.ConsistentExtension
import TauCeti.Probability.Process.PathLaw.Continuous
import TauCeti.Probability.Process.TimeIntegral

/-!
# Weak solutions of equations with bounded drift and unit diffusion

Let `b` be a jointly measurable drift which is bounded on every finite horizon; no continuity in the
space variable is assumed. The stochastic differential equation `dX = b(t, X) dt + dW` has a weak
solution for every initial law: some filtered probability space carries a Brownian motion `W` and a
solution `X`. Moreover, the law of the path of `X` is determined by the law of its initial value,
whatever the filtered probability space and the Brownian motion. A weak solution consists of the
space, the Brownian motion and the solution; the latter two are related by
`TauCeti.Probability.IsStrongSolution`, which asks that `X` be adapted to the given filtration, and
not that it be a functional of `W`.

Both results come from an explicit path law. Let `ν` be the initial law, and let `w` be a Brownian
path started at an independent point with law `ν`. Up to any time `T`, the law of `X` has the
density `exp (∫₀ᵀ b(s, w s) dw s - ½ ∫₀ᵀ b(s, w s)² ds)` with respect to the law of `w`.

## Main results

* `TauCeti.Probability.IsStrongSolution.exists_map_eq_withDensity_of_bounded_drift`: the density of
  the path law up to time `T`.
* `TauCeti.Probability.IsStrongSolution.map_eq_of_bounded_drift`: uniqueness in law.
* `TauCeti.Probability.exists_measure_isStrongSolution_of_bounded_drift`: existence of a weak
  solution with a given initial law, as the coordinate process on the space of continuous paths.
* `TauCeti.Probability.exists_measure_isStrongSolution_const_of_bounded_drift`: the same for a
  deterministic starting point.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.3.B, Propositions 3.6 and 3.10.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → ℝ → ℝ} {ξ : Ω → ℝ}

/-- The natural filtration of the path on the space of continuous paths. -/
private noncomputable abbrev pathFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
  Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t) ContinuousMap.measurable_eval

/-- The law of a Brownian path started at an independent random point with law `ν`. -/
private noncomputable abbrev startLaw (ν : Measure ℝ) : Measure C(ℝ≥0, ℝ) :=
  (ν.prod wienerMeasure).map fun p ↦ .const ℝ≥0 p.1 + p.2

/-- The path is a predictable process for its natural filtration. -/
private theorem isStronglyPredictable_eval :
    IsStronglyPredictable pathFiltration fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t :=
  StronglyAdapted.isStronglyPredictable_of_continuous
    (fun t ↦ Measurable.stronglyMeasurable
      ((Filtration.naturalOfMeasurable_le_iff _ _ pathFiltration).1 le_rfl t))
    fun γ ↦ γ.continuous

/-- A drift which is measurable, and bounded on finite horizons, along a predictable process is
integrable against Brownian motion. -/
private theorem brownianIntegrable_drift [IsFiniteMeasure P]
    (hb : Measurable (Function.uncurry b))
    (hbb : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ y, |b t y| ≤ C) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsStronglyPredictable ℱ Y) : BrownianIntegrable ℱ P fun t ω ↦ b t (Y t ω) := by
  have hp : IsStronglyPredictable ℱ fun t ω ↦ b t (Y t ω) :=
    (hb.comp (ℱ.measurable_fst_predictable.prodMk hY.measurable)).stronglyMeasurable
  refine hp.brownianIntegrable_of_ae_eq_of_lintegral_sq_le (fun _ ↦ .rfl) fun T ↦ ?_
  obtain ⟨C, hC⟩ := hbb T
  refine ⟨C.toNNReal ^ 2 * (P univ).toNNReal, fun t ht ↦ ?_⟩
  calc ∫⁻ ω, ‖b t (Y t ω)‖ₑ ^ 2 ∂P ≤ ∫⁻ _, (C.toNNReal : ℝ≥0∞) ^ 2 ∂P := by
        gcongr with ω
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hC t ht.2 _)
    _ = ((C.toNNReal ^ 2 * (P univ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_const, ENNReal.coe_mul, ENNReal.coe_pow,
          ENNReal.coe_toNNReal (measure_ne_top P _)]

/-- Girsanov's theorem for the removal of the drift `H`. -/
private theorem isFilteredPreBrownianReal_add_integral {V H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ}
    (hV : IsFilteredPreBrownianReal ℱ V P) (hI : IsItoIntegral ℱ P V H I)
    (hC : ∀ t ≤ T, ∀ ω, |H t ω| ≤ C) :
    IsFilteredPreBrownianReal ℱ
      (fun t ω ↦ V t ω + ∫ s, (if s ≤ T then H s ω else 0) ∂timeMeasure t)
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential (-I) (-H) T ω)) := by
  have h := hI.neg.isFilteredPreBrownianReal_sub_integral (T := T) (K := C) hV <| by
    filter_upwards [ae_mem_Ioc_timeMeasure_prod P T] with p hp
    simpa using hC p.1 hp.2 p.2
  simpa only [Pi.neg_apply, integral_neg, sub_neg_eq_add, integral_ite_le_timeMeasure,
    min_comm T] using h

/-- Removing a bounded drift by Girsanov's theorem does not change the law of an initial value. -/
private theorem map_withDensity_stochasticExponential_zero {V H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ}
    (hV : IsFilteredPreBrownianReal ℱ V P) (hI : IsItoIntegral ℱ P V H I)
    (hC : ∀ t ≤ T, ∀ ω, |H t ω| ≤ C) (hξ : Measurable[ℱ 0] ξ) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential I H T ω)).map ξ = P.map ξ := by
  have hξm : Measurable ξ := hξ.mono (ℱ.le 0) le_rfl
  ext S hS
  rw [Measure.map_apply hξm hS, Measure.map_apply hξm hS,
    hI.withDensity_stochasticExponential_apply (K := C) hV ?_ zero_le (hξ hS)]
  · rw [withDensity_congr_ae (g := 1), withDensity_one]
    filter_upwards [hI.stochasticExponential_apply_zero_ae_eq_one] with ω hω
    simp [hω]
  · filter_upwards [ae_mem_Ioc_timeMeasure_prod P T] with p hp
    exact hC p.1 hp.2 p.2

/-- The stochastic exponential of the path functional `J`, along the path `f`, is the inverse of
the density which removes the drift. -/
private theorem stochasticExponential_mul_comp_ae_eq_one {V H I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ}
    {f : Ω → C(ℝ≥0, ℝ)} {h J : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {ν : Measure ℝ}
    (hV : IsFilteredPreBrownianReal ℱ V P) (hI : IsItoIntegral ℱ P V H I)
    (hC : ∀ t ≤ T, ∀ ω, |H t ω| ≤ C) (hξ : Measurable[ℱ 0] ξ)
    (hf : ∀ᵐ ω ∂P, ∀ t, f ω t = ξ ω +
      (V t ω + ∫ s, (if s ≤ T then H s ω else 0) ∂timeMeasure t))
    (hfm : MeasurePreserving f
      (P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential (-I) (-H) T ω)) (startLaw ν))
    (hJ : IsItoIntegral pathFiltration (startLaw ν) (fun t γ ↦ γ t - γ 0) h J)
    (hhH : ∀ᵐ ω ∂P, ∀ t ≤ T, h t (f ω) = H t ω) :
    ∀ᵐ ω ∂P, stochasticExponential (-I) (-H) T ω * stochasticExponential J h T (f ω) = 1 := by
  have := (hV.hasLaw_eval 0).isProbabilityMeasure
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (stochasticExponential (-I) (-H) T ω) with hQ
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ Q := hI.neg.absolutelyContinuous_withDensity_stochasticExponential hV.adapted T
  have hW := isFilteredPreBrownianReal_add_integral hV hI hC
  rw [← hQ] at hW
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let 𝒜 : Filtration ℝ≥0 mΩ := Filtration.ambientNullAugmentation Q ℱ
  have hle : ℱ ≤ 𝒜 := (Filtration.ambientNullAugmentation Q).le_closure ℱ
  -- the path `f` is known at every time, up to null sets
  have hf𝒜 (t : ℝ≥0) : Measurable[𝒜 t, pathFiltration t] f := by
    have ha : Adapted 𝒜 fun t ω ↦ f ω t := Adapted.ambientNullAugmentation_of_ae_eq
      (fun t ↦ (hξ.mono (ℱ.mono zero_le) le_rfl).add (hW.adapted t))
      (fun t ↦ (ContinuousMap.measurable_eval t).comp hfm.measurable)
      fun t ↦ hQP.ae_le (hf.mono fun ω hω ↦ (hω t).symm)
    exact measurable_naturalOfMeasurable_eval_iff.2 fun s hs ↦ (ha s).mono (𝒜.mono hs) le_rfl
  -- two Itô integrals of the drift against the new Brownian motion
  have hJf := ((hJ.ite_le_const T).comp_measurePreserving hfm hf𝒜).congr_integrator
    (B := fun t ω ↦ V t ω + ∫ s, (if s ≤ T then H s ω else 0) ∂timeMeasure t) fun t ↦ by
      filter_upwards [hQP.ae_le hf, hW.eval_zero_ae_eq_zero] with ω hω h0
      rw [hω, hω, h0, add_zero, add_sub_cancel_left]
  have hHT := hI.ite_le_const T
  have hIW := ((hHT.mono_ac hQP).add_integral_integrator
    (β := fun s ω ↦ if s ≤ T then H s ω else 0)
    (fun S ↦ (hHT.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable)
    (hQP.ae_le hHT.locallyBrownianIntegrable.ae_memLp_timeMeasure)).mono_filtration hle
  have hJI := IsItoIntegral.indist_of_ae_eq hW.ambientNullAugmentation (fun S ↦ ?_) hJf hIW
  · filter_upwards [hPQ.ae_le hJI, hhH] with ω hω hωh
    have h1 := hω T
    have h2 : ∫ s, h s (f ω) ^ 2 ∂timeMeasure T = ∫ s, H s ω ^ 2 ∂timeMeasure T := by
      refine integral_congr_ae ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ ?_)
      simp only [hωh s hs.2]
    have h3 : ∫ s, (if s ≤ T then H s ω else 0) * (if s ≤ T then H s ω else 0) ∂timeMeasure T =
        ∫ s, H s ω ^ 2 ∂timeMeasure T := by
      refine integral_congr_ae ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ ?_)
      simp only [ite_eq_left hs.2, sq]
    simp only [min_self, h3] at h1
    rw [stochasticExponential_def, stochasticExponential_def, ← Real.exp_add, h1, h2,
      Real.exp_eq_one_iff]
    simp only [Pi.neg_apply, neg_sq]
    ring
  · have h := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure S) (ν := Q)).ae
      (hQP.ae_le hhH)
    filter_upwards [h] with p hp
    by_cases hpT : p.1 ≤ T
    · simp [Function.uncurry, hpT, hp p.1 hpT]
    · simp [Function.uncurry, hpT]

/-- Let `X` solve `dX = b(t, X) dt + dV` with a drift bounded up to time `T`. Up to time `T`, the
process `X` is almost surely the path `f` of a process `ζ + V + ∫ H s ds`, where `ζ` is known at
time `0` and `H` is a predictable version, bounded up to time `T`, of the drift along `f`. -/
private theorem exists_path {V X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ}
    (hVc : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) (hV : IsFilteredPreBrownianReal ℱ V P)
    (hX : IsStrongSolution ℱ P V b (fun _ _ ↦ 1) ξ X) (hC : ∀ t ≤ T, ∀ y, |b t y| ≤ C) :
    ∃ (H I : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ) (f : Ω → C(ℝ≥0, ℝ)), IsItoIntegral ℱ P V H I ∧
      (∀ t ≤ T, ∀ ω, |H t ω| ≤ C) ∧ Measurable[ℱ 0] ζ ∧ ζ =ᵐ[P] ξ ∧ Measurable f ∧
      (∀ᵐ ω ∂P, ∀ t, f ω t =
        ζ ω + (V t ω + ∫ s, (if s ≤ T then H s ω else 0) ∂timeMeasure t)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, f ω t = X t ω) ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, b t (f ω t) = H t ω := by
  have := (hV.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Y, hY, -, hYX⟩ :=
    hX.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_continuous hX.ae_continuous
  have hb' : Measurable (Function.uncurry fun (t : ℝ≥0) y ↦ if t ≤ T then b t y else 0) :=
    Measurable.ite (measurable_fst measurableSet_Iic) hX.measurable_drift measurable_const
  obtain ⟨I, hI, -⟩ := (brownianIntegrable_drift (P := P) hb' (fun _ ↦ ⟨max C 0, fun t _ y ↦ by
    split_ifs with ht
    · exact (hC t ht y).trans (le_max_left _ _)
    · simp⟩) hY).exists_isItoIntegral hV
  obtain ⟨f, hf, hfV⟩ := exists_measurable_continuousMap_ae_eq (μ := P) (X := fun t ω ↦
      Y 0 ω + (V t ω + ∫ s, (if s ≤ T then b s (Y s ω) else 0) ∂timeMeasure t))
    (fun t ↦ by
      simp only [timeMeasure_eq_nnvolume_restrict]
      exact ((hY.stronglyAdapted.stronglyMeasurable (i := 0)).measurable.add
        (hV.adapted.measurable.add ((hI.isStronglyPredictable.isStronglyProgressive.integral_Ioc
          nnvolume 0).stronglyAdapted.stronglyMeasurable (i := t)).measurable)).aemeasurable)
    (by
      filter_upwards [hVc, hI.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω hL
      exact continuous_const.add (hω.add
        (continuous_integral_timeMeasure fun S ↦ (hL S).integrable one_le_two)))
  have heq := hX.ae_eq_of_isItoIntegral hV (.one hVc hV.eval_zero_ae_eq_zero) fun _ ↦ .rfl
  have hfX : ∀ᵐ ω ∂P, ∀ t ≤ T, f ω t = X t ω := by
    filter_upwards [hfV, heq, hYX, hX.eval_zero_ae_eq] with ω h₁ h₂ h₃ h₄ t ht
    have h : ∫ s, (if s ≤ T then b s (Y s ω) else 0) ∂timeMeasure t =
        ∫ s, b s (X s ω) ∂timeMeasure t := by
      refine integral_congr_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ ?_)
      simp only [ite_eq_left (hs.2.trans ht), h₃]
    rw [h₁, h₂, h, h₃, h₄]
    ring
  refine ⟨_, I, Y 0, f, hI, fun t ht ω ↦ by simpa [ht] using hC t ht (Y t ω),
    (hY.stronglyAdapted 0).measurable, (hYX.ae_eq_eval 0).trans hX.eval_zero_ae_eq, hf, ?_, hfX, ?_⟩
  · filter_upwards [hfV] with ω hω t
    rw [hω]
    congr 2
    exact integral_congr_ae (.of_forall fun s ↦ by by_cases hs : s ≤ T <;> simp [hs])
  · filter_upwards [hfX, hYX] with ω h₁ h₂ t ht
    simp [ht, h₁ t ht, h₂]

/-- **The path law of a solution with bounded drift and unit diffusion.** Let `X` solve
`dX = b(t, X) dt + dW` with initial value `ξ`, where the drift `b` is bounded up to time `T`. On the
space of continuous paths, let `J` be the Itô integral of `b(t, γ t)` against `γ t - γ 0` under the
law of a Brownian path `γ` started at an independent point with the law of `ξ`. Then there is a
random continuous path which agrees with `X` up to time `T`, and whose law has the density
`exp (J T - ½ ∫₀ᵀ b(s, γ s)² ds)` with respect to the law of this Brownian path. -/
theorem IsStrongSolution.exists_map_eq_withDensity_of_bounded_drift
    (hX : IsStrongSolution ℱ P W b (fun _ _ ↦ 1) ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ≥0}
    (hbT : ∃ C : ℝ, ∀ t ≤ T, ∀ y, |b t y| ≤ C) {J : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hJ : IsItoIntegral
      (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t) ContinuousMap.measurable_eval)
      (((P.map ξ).prod wienerMeasure).map fun p ↦ .const ℝ≥0 p.1 + p.2)
      (fun t γ ↦ γ t - γ 0) (fun t γ ↦ b t (γ t)) J) :
    ∃ f : Ω → C(ℝ≥0, ℝ), Measurable f ∧ (∀ᵐ ω ∂P, ∀ t ≤ T, f ω t = X t ω) ∧
      P.map f = (((P.map ξ).prod wienerMeasure).map fun p ↦ .const ℝ≥0 p.1 + p.2).withDensity
        fun γ ↦ ENNReal.ofReal (stochasticExponential J (fun t γ ↦ b t (γ t)) T γ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨V, -, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_ae_eq
  obtain ⟨C, hC⟩ := hbT
  obtain ⟨H, I, ζ, f, hI, hH, hζ, hζξ, hf, hfV, hfX, hfH⟩ :=
    exists_path hVB.cont hV (hX.congr_driver fun t ↦ (hVW t).symm) hC
  refine ⟨f, hf, hfX, ?_⟩
  have hQW := isFilteredPreBrownianReal_add_integral hV hI hH
  have hQζ := map_withDensity_stochasticExponential_zero (C := C) hV hI.neg
    (fun t ht ω ↦ by simpa using hH t ht ω) hζ
  set Z : Ω → ℝ := stochasticExponential (-I) (-H) T
  have hQP : (P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) ≪ P :=
    withDensity_absolutelyContinuous _ _
  have hfQ : (P.withDensity fun ω ↦ ENNReal.ofReal (Z ω)).map f =
      ((P.map ξ).prod wienerMeasure).map fun p ↦ .const ℝ≥0 p.1 + p.2 := by
    rw [hQW.map_eq_map_const_add hζ (hQP.ae_le hfV), hQζ, Measure.map_congr hζξ]
  have hone := stochasticExponential_mul_comp_ae_eq_one hV hI hH hζ hfV ⟨hf, hfQ⟩ hJ hfH
  have hZm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z ω)) P :=
    (hI.neg.aestronglyMeasurable_stochasticExponential hV.adapted T).aemeasurable.ennreal_ofReal
  have hYG := isFilteredPreBrownianReal_eval_sub_eval_zero (P.map ξ)
  have hJm := (hJ.aestronglyMeasurable_stochasticExponential hYG.adapted T
    ).aemeasurable.ennreal_ofReal
  have hPQ : P ≪ P.withDensity fun ω ↦ ENNReal.ofReal (Z ω) :=
    hI.neg.absolutelyContinuous_withDensity_stochasticExponential hV.adapted T
  rw [← hfQ] at hJm ⊢
  rw [← Measure.map_withDensity_comp hf.aemeasurable hJm,
    ← withDensity_mul₀ hZm ((hJm.comp_measurable hf).mono_ac hPQ)]
  congr 1
  rw [withDensity_congr_ae (g := 1), withDensity_one]
  filter_upwards [hone] with ω hω
  rw [Pi.mul_apply, Function.comp_apply, ← ENNReal.ofReal_mul (stochasticExponential_pos ..).le,
    hω, ENNReal.ofReal_one, Pi.one_apply]

/-- **Uniqueness in law for bounded drift and unit diffusion.** Two solutions of
`dX = b(t, X) dt + dW` with the same initial law have the same path law, even if they are defined on
different filtered probability spaces and driven by different Brownian motions. The drift `b` is
bounded on every finite horizon and need not be continuous. -/
theorem IsStrongSolution.map_eq_of_bounded_drift {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'} {W' X' : ℝ≥0 → Ω' → ℝ} {ξ' : Ω' → ℝ}
    (hX : IsStrongSolution ℱ P W b (fun _ _ ↦ 1) ξ X)
    (hX' : IsStrongSolution ℱ' P' W' b (fun _ _ ↦ 1) ξ' X')
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW' : IsFilteredPreBrownianReal ℱ' W' P')
    (hbb : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ y, |b t y| ≤ C) (hξ : P.map ξ = P'.map ξ') :
    P.map (fun ω t ↦ X t ω) = P'.map (fun ω t ↦ X' t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have := (hW'.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨J, hJ, -⟩ := (brownianIntegrable_drift (P := startLaw (P.map ξ)) hX.measurable_drift hbb
    isStronglyPredictable_eval).exists_isItoIntegral
      (isFilteredPreBrownianReal_eval_sub_eval_zero (P.map ξ))
  have hXm : Measurable fun ω t ↦ X t ω :=
    measurable_pi_iff.2 fun t ↦ hX.stronglyAdapted.stronglyMeasurable.measurable
  have hXm' : Measurable fun ω t ↦ X' t ω :=
    measurable_pi_iff.2 fun t ↦ hX'.stronglyAdapted.stronglyMeasurable.measurable
  refine IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 ↦ P'.map fun ω ↦ I.restrict (X' · ω))
    (fun I ↦ ?_) fun I ↦ Measure.map_map (Finset.measurable_restrict I) hXm'
  rw [Measure.map_map (Finset.measurable_restrict I) hXm]
  -- all the times in `I` lie below a horizon
  obtain ⟨f, hf, hfX, hfP⟩ :=
    hX.exists_map_eq_withDensity_of_bounded_drift hW (hbb (I.sup id)) hJ
  obtain ⟨f', hf', hfX', hfP'⟩ :=
    hX'.exists_map_eq_withDensity_of_bounded_drift hW' (hbb (I.sup id)) (hξ ▸ hJ)
  have hI (i : I) : (i : ℝ≥0) ≤ I.sup id := I.le_sup (f := id) i.property
  have hr : Measurable fun γ : C(ℝ≥0, ℝ) ↦ I.restrict (γ : ℝ≥0 → ℝ) :=
    ContinuousMap.measurable_finsetRestrict I
  calc P.map (I.restrict ∘ fun ω t ↦ X t ω)
      = (P.map f).map (fun γ : C(ℝ≥0, ℝ) ↦ I.restrict (γ : ℝ≥0 → ℝ)) := by
        rw [Measure.map_map hr hf]
        exact Measure.map_congr (hfX.mono fun ω hω ↦ funext fun i ↦ (hω i (hI i)).symm)
    _ = (P'.map f').map (fun γ : C(ℝ≥0, ℝ) ↦ I.restrict (γ : ℝ≥0 → ℝ)) := by rw [hfP, hfP', hξ]
    _ = P'.map fun ω ↦ I.restrict (X' · ω) := by
        rw [Measure.map_map hr hf']
        exact Measure.map_congr (hfX'.mono fun ω hω ↦ funext fun i ↦ hω i (hI i))

/-- Consistency of the laws given by Girsanov's theorem on the finite horizons: one measure agrees
with each of them on the events known by the end of its horizon. -/
private theorem exists_measure_eq_withDensity_stochasticExponential {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {h J : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hJ : IsItoIntegral pathFiltration (startLaw ν) (fun t γ ↦ γ t - γ 0) h J) {C : ℕ → ℝ}
    (hC : ∀ n : ℕ, ∀ᵐ p ∂(timeMeasure n).prod (startLaw ν), |h p.1 p.2| ≤ C n) :
    ∃ μ : Measure C(ℝ≥0, ℝ), ∀ (n : ℕ) (A : Set C(ℝ≥0, ℝ)),
      MeasurableSet[pathFiltration n] A → μ A = (startLaw ν).withDensity
        (fun γ ↦ ENNReal.ofReal (stochasticExponential J h n γ)) A := by
  have hY := isFilteredPreBrownianReal_eval_sub_eval_zero ν
  let Q (n : ℕ) : Measure C(ℝ≥0, ℝ) :=
    (startLaw ν).withDensity fun γ ↦ ENNReal.ofReal (stochasticExponential J h n γ)
  have hQ (n : ℕ) : IsProbabilityMeasure (Q n) :=
    hJ.isProbabilityMeasure_withDensity_stochasticExponential hY (hC n)
  obtain ⟨μ, -, hμ⟩ := exists_isProbabilityMeasure_forall_eq_of_consistent Q fun n A hA ↦
    hJ.withDensity_stochasticExponential_apply hY (hC (n + 1)) (Nat.cast_le.2 n.le_succ) hA
  exact ⟨μ, hμ⟩

/-- **Weak existence for bounded drift and unit diffusion.** Let the drift `b` be jointly measurable
and bounded on every finite horizon. For every probability measure `ν` on `ℝ` there are a law `μ` on
the space of continuous paths and a Brownian motion `B` relative to the natural filtration of the
path, such that under `μ` the path `γ` has initial law `ν` and solves
`dγ = b(t, γ) dt + dB`. -/
theorem exists_measure_isStrongSolution_of_bounded_drift (hb : Measurable (Function.uncurry b))
    (hbb : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ y, |b t y| ≤ C) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    ∃ (μ : Measure C(ℝ≥0, ℝ)) (B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ), HasLaw (fun γ ↦ γ 0) ν μ ∧
      IsFilteredPreBrownianReal (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t)
        ContinuousMap.measurable_eval) B μ ∧ IsBrownianReal B μ ∧
      IsStrongSolution (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t)
        ContinuousMap.measurable_eval) μ B b (fun _ _ ↦ 1) (fun γ ↦ γ 0) fun t γ ↦ γ t := by
  have hY := isFilteredPreBrownianReal_eval_sub_eval_zero ν
  have hh := brownianIntegrable_drift (P := startLaw ν) hb hbb isStronglyPredictable_eval
  obtain ⟨J, hJ, -⟩ := hh.exists_isItoIntegral hY
  choose C hC using fun n : ℕ ↦ hbb n
  have hhC (n : ℕ) : ∀ᵐ p ∂(timeMeasure n).prod (startLaw ν), |b p.1 (p.2 p.1)| ≤ C n := by
    filter_upwards [ae_mem_Ioc_timeMeasure_prod (startLaw ν) n] with p hp using hC n p.1 hp.2 _
  obtain ⟨μ, hμA⟩ := exists_measure_eq_withDensity_stochasticExponential hJ hhC
  -- the drift along every path is integrable
  have hL (γ : C(ℝ≥0, ℝ)) (T : ℝ≥0) : Integrable (fun s ↦ b s (γ s)) (timeMeasure T) := by
    obtain ⟨K, hK⟩ := hbb T
    exact .of_bound (hb.comp (measurable_id.prodMk γ.continuous.measurable)).aestronglyMeasurable
      K ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ hK s hs.2 _)
  let B (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) : ℝ := γ t - γ 0 - ∫ s, b s (γ s) ∂timeMeasure t
  have hBc (γ : C(ℝ≥0, ℝ)) : Continuous (B · γ) :=
    (γ.continuous.sub continuous_const).sub (continuous_integral_timeMeasure (hL γ))
  have hB : IsFilteredPreBrownianReal pathFiltration B μ :=
    isFilteredPreBrownianReal_of_forall_exists fun t ↦
      ⟨_, _, hJ.isFilteredPreBrownianReal_sub_integral hY (hhC ⌈t⌉₊), fun s hs ↦ by
        ext γ
        simp only [B, min_eq_left (hs.trans (Nat.le_ceil t))],
        fun A hA ↦ hμA ⌈t⌉₊ A (pathFiltration.mono (Nat.le_ceil t) A hA)⟩
  have hBB : IsBrownianReal B μ := ⟨hB.toIsPreBrownianReal, .of_forall hBc⟩
  have h0 : Measurable[pathFiltration 0] fun γ : C(ℝ≥0, ℝ) ↦ γ 0 :=
    (isStronglyPredictable_eval.stronglyAdapted 0).measurable
  refine ⟨μ, B, ⟨h0.mono (pathFiltration.le 0) le_rfl |>.aemeasurable, ?_⟩, hB, hBB, ?_⟩
  · rw [← (hasLaw_eval_zero_map_const_add ν).map_eq, ← map_withDensity_stochasticExponential_zero
      (T := (0 : ℕ)) (C := C 0) hY hJ (fun t ht γ ↦ hC 0 t ht _) h0]
    ext S hS
    rw [Measure.map_apply (ContinuousMap.measurable_eval 0) hS,
      Measure.map_apply (ContinuousMap.measurable_eval 0) hS]
    exact hμA 0 _ (pathFiltration.mono zero_le _ (h0 hS))
  · exact
      { measurable_drift := hb
        measurable_diffusion := measurable_const
        isStronglyProgressive := isStronglyPredictable_eval.isStronglyProgressive
        ae_continuous := .of_forall fun γ ↦ γ.continuous
        ae_integrable_drift := .of_forall hL
        exists_isItoIntegral := ⟨_, B, .one (.of_forall hBc) hB.eval_zero_ae_eq_zero,
          fun _ ↦ .rfl, .of_forall fun γ t ↦ by simp only [B]; ring⟩ }

/-- **Weak existence for bounded drift and unit diffusion, from a point.** Let the drift `b` be
jointly measurable and bounded on every finite horizon. For every `x` there are a law `μ` on the
space of continuous paths and a Brownian motion `B` relative to the natural filtration of the path,
such that under `μ` the path `γ` solves `dγ = b(t, γ) dt + dB` with initial value `x`. -/
theorem exists_measure_isStrongSolution_const_of_bounded_drift
    (hb : Measurable (Function.uncurry b))
    (hbb : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t ≤ T, ∀ y, |b t y| ≤ C) (x : ℝ) :
    ∃ (μ : Measure C(ℝ≥0, ℝ)) (B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ),
      IsFilteredPreBrownianReal (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t)
        ContinuousMap.measurable_eval) B μ ∧ IsBrownianReal B μ ∧
      IsStrongSolution (Filtration.naturalOfMeasurable (fun t (γ : C(ℝ≥0, ℝ)) ↦ γ t)
        ContinuousMap.measurable_eval) μ B b (fun _ _ ↦ 1) (fun _ ↦ x) fun t γ ↦ γ t := by
  obtain ⟨μ, B, hμ, hB, hBB, hX⟩ :=
    exists_measure_isStrongSolution_of_bounded_drift hb hbb (.dirac x)
  exact ⟨μ, B, hB, hBB, hX.congr_initial hμ.ae_eq_of_dirac⟩

end TauCeti.Probability
