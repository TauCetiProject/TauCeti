/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import TauCeti.Probability.BrownianMotion.LevelHit
import TauCeti.Probability.BrownianMotion.Vector.PathLaw
import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.Version

/-!
# The exit of Brownian motion from a ball about its starting point

Let `W` be a Brownian motion in a nontrivial finite-dimensional real inner-product space `E`. The
process `x + W` almost surely leaves every bounded set in finite time. It leaves the ball of radius
`r > 0` about its starting point `x` at a point which is uniformly distributed on the boundary
sphere and independent of the exit time.

The exit time from a set `A` is `Function.hittingAfter (fun t ↦ x + W t ω) Aᶜ 0`, with value `⊤`
if the path never leaves `A`.

## Main results

* `TauCeti.Probability.IsBrownian.ae_hittingAfter_compl_ne_top`: bounded sets are left in finite
  time.
* `TauCeti.Probability.IsBrownian.hasLaw_hittingAfter_compl_ball`: the exit position from a ball
  about the starting point is uniform on the sphere.
* `TauCeti.Probability.IsBrownian.indepFun_hittingAfter_compl_ball`: the exit position is
  independent of the exit time.

## References

* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press (2010), Chapter 3.
-/

public section

open MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  {W : ℝ≥0 → Ω → E} {r : ℝ}

/-- **Brownian motion leaves bounded sets.** From every starting point `x`, a Brownian motion in a
nontrivial real inner-product space almost surely leaves a given bounded set in finite time. -/
theorem IsBrownian.ae_hittingAfter_compl_ne_top [InnerProductSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (hW : IsBrownian W P) (x : E) {A : Set E}
    (hA : Bornology.IsBounded A) :
    ∀ᵐ ω ∂P, Function.hittingAfter (fun t ↦ x + W t ω) Aᶜ 0 ≠ ⊤ := by
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  have hB := hW.isBrownianReal_inner_of_norm_eq_one hu
  -- The coordinate in the direction `u` already leaves `[-R, R]`.
  have hne : Icc (-R) R ≠ univ := fun h ↦ (lt_add_one R).not_ge (h ▸ mem_univ (R + 1) :).2
  filter_upwards [hB.ae_hittingAfter_compl_ne_top ⟪u, x⟫ hne] with ω hω
  refine ne_top_of_le_ne_top hω ?_
  have hsub : (fun y : E ↦ ⟪u, y⟫) ⁻¹' (Icc (-R) R)ᶜ ⊆ Aᶜ := fun y hy hyA ↦ hy <| abs_le.1 <|
    (abs_real_inner_le_norm u y).trans (by rw [hu, one_mul]; exact hR y hyA)
  have h : Function.hittingAfter (fun t ↦ x + W t ω) Aᶜ 0 ≤
      Function.hittingAfter (fun t ↦ x + W t ω) ((⟪u, ·⟫) ⁻¹' (Icc (-R) R)ᶜ) 0 :=
    Function.hittingAfter_set_antitone _ 0 hsub
  rw [← congrFun (hittingAfter_comp (fun t ω ↦ x + W t ω) (⟪u, ·⟫) (Icc (-R) R)ᶜ 0) ω] at h
  simpa only [inner_add_right] using h

/-- The pair of the exit time from the ball of radius `r` about the origin and of the exit position,
as a function of a continuous path. -/
private noncomputable def exitPair (r : ℝ) (γ : C(ℝ≥0, E)) : WithTop ℝ≥0 × E :=
  (Function.hittingAfter γ (ball 0 r)ᶜ 0, γ (Function.hittingAfter γ (ball 0 r)ᶜ 0).untopA)

/-- The exit time and the exit position are measurable functions of the path. -/
private theorem measurable_exitPair [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (exitPair (E := E) r) := by
  have hτ : Measurable fun γ : C(ℝ≥0, E) ↦ Function.hittingAfter γ (ball 0 r)ᶜ 0 :=
    measurable_hittingAfter_of_isClosed (X := fun t (γ : C(ℝ≥0, E)) ↦ γ t)
      ContinuousMap.measurable_eval (fun γ ↦ γ.continuous) isOpen_ball.isClosed_compl 0
  exact hτ.prodMk (stronglyMeasurable_stoppedValue_of_continuous
    (X := fun t (γ : C(ℝ≥0, E)) ↦ γ t)
    (fun t ↦ (ContinuousMap.measurable_eval t).stronglyMeasurable) (fun γ ↦ γ.continuous)
    hτ).measurable

/-- A linear isometry preserves the exit time and moves the exit position. -/
private theorem exitPair_comp [InnerProductSpace ℝ E] (f : E ≃ₗᵢ[ℝ] E) (γ : C(ℝ≥0, E)) :
    exitPair r ((⟨f, f.continuous⟩ : C(E, E)).comp γ) = Prod.map id f (exitPair r γ) := by
  have hball : f ⁻¹' (ball 0 r)ᶜ = (ball 0 r)ᶜ := by ext; simp
  have h : Function.hittingAfter ((⟨f, f.continuous⟩ : C(E, E)).comp γ) (ball 0 r)ᶜ 0 =
      Function.hittingAfter γ (ball 0 r)ᶜ 0 := by
    conv_rhs => rw [← hball]
    exact congrFun (hittingAfter_comp (fun t (γ : C(ℝ≥0, E)) ↦ γ t) f (ball 0 r)ᶜ 0) γ
  simp only [exitPair, h, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Prod.map, id_eq]

/-- A continuous path from the origin leaves the ball through its boundary sphere. -/
private theorem norm_exitPair_snd (hr : 0 < r) {γ : C(ℝ≥0, E)} (h0 : γ 0 = 0)
    (hτ : (exitPair r γ).1 ≠ ⊤) : ‖(exitPair r γ).2‖ = r := by
  have hN : Continuous fun t ↦ ‖γ t‖ := γ.continuous.norm
  have hset : (ball (0 : E) r)ᶜ = norm ⁻¹' Ici r := by ext; simp
  have h1 : Function.hittingAfter γ (ball 0 r)ᶜ 0 =
      Function.hittingAfter (fun t ↦ ‖γ t‖) (Ici r) 0 := by
    rw [hset]
    exact (congrFun (hittingAfter_comp (fun t (γ : C(ℝ≥0, E)) ↦ γ t) norm (Ici r) 0) γ).symm
  have h2 : Function.hittingAfter (fun t ↦ ‖γ t‖) {r} 0 =
      Function.hittingAfter (fun t ↦ ‖γ t‖) (Ici r) 0 :=
    hN.hittingAfter_singleton_eq_Ici (X := fun t (_ : Unit) ↦ ‖γ t‖) (ω := ()) (by simp [h0, hr.le])
  simp only [exitPair, h1, ← h2] at hτ ⊢
  exact isClosed_singleton.hittingAfter_mem_set_of_isRightContinuous_of_ne_top
    (X := fun t (_ : Unit) ↦ ‖γ t‖) (ω := ()) hN.isRightContinuous hτ

section Version

variable [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- A Brownian motion has a version given by a random continuous path, and the exit of `x + W` from
the ball of radius `r` about `x` is almost surely the exit of that path from the ball of radius `r`
about the origin, translated by `x`. -/
private theorem IsBrownian.exists_exitPair_ae_eq (hW : IsBrownian W P) (r : ℝ) (x : E) :
    ∃ F : Ω → C(ℝ≥0, E), Measurable F ∧ IsBrownian (fun t ω ↦ F ω t) P ∧
      (fun ω ↦ (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0,
        x + W (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0).untopA ω)) =ᵐ[P]
      fun ω ↦ Prod.map id (x + ·) (exitPair r (F ω)) := by
  obtain ⟨Y, hYm, hYc, hYW⟩ := exists_stronglyMeasurable_continuous_indist
    (fun t ↦ (hW.aemeasurable t).aestronglyMeasurable) hW.ae_continuous
  refine ⟨fun ω ↦ ⟨(Y · ω), hYc ω⟩, ContinuousMap.measurable_iff_eval.2 fun t ↦ (hYm t).measurable,
    ⟨hW.toIsPreBrownian.congr_indist hYW.symm, .of_forall hYc⟩, ?_⟩
  have hball : (x + ·) ⁻¹' (ball x r)ᶜ = (ball (0 : E) r)ᶜ := by ext; simp
  filter_upwards [hYW] with ω hω
  have hτ : Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0 =
      Function.hittingAfter (Y · ω) (ball 0 r)ᶜ 0 := by
    rw [← hball, funext hω]
    exact congrFun (hittingAfter_comp W (x + ·) (ball x r)ᶜ 0) ω
  simp only [hτ, exitPair, ContinuousMap.coe_mk, Prod.map_apply, id_eq, hω]

/-- The pair of the exit time and the exit position is almost everywhere measurable. -/
private theorem IsBrownian.aemeasurable_prodMk_hittingAfter_compl_ball (hW : IsBrownian W P)
    (r : ℝ) (x : E) :
    AEMeasurable (fun ω ↦ (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0,
      x + W (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0).untopA ω)) P := by
  obtain ⟨F, hFm, -, hF⟩ := hW.exists_exitPair_ae_eq r x
  exact ⟨_, (measurable_id.prodMap (measurable_const_add x)).comp (measurable_exitPair.comp hFm),
    hF⟩

end Version

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
  [BorelSpace E]

/-- The joint law of the exit time and the exit position of a random continuous path whose
evaluations are a Brownian motion. -/
private theorem map_exitPair (hr : 0 < r) {F : Ω → C(ℝ≥0, E)}
    (hF : IsBrownian (fun t ω ↦ F ω t) P) :
    P.map (fun ω ↦ exitPair r (F ω)) = (P.map fun ω ↦ (exitPair r (F ω)).1).prod
      ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ r • (u : E)) := by
  have hF' := hF.toIsPreBrownian
  have := hF'.isProbabilityMeasure
  have hm : AEMeasurable F P := ContinuousMap.aemeasurable_iff_eval.2 hF'.aemeasurable
  have hE := measurable_exitPair (E := E) (r := r)
  have hEF : AEMeasurable (fun ω ↦ exitPair r (F ω)) P := hE.comp_aemeasurable hm
  have hfin : ∀ᵐ ω ∂P, (exitPair r (F ω)).1 ≠ ⊤ := by
    simpa only [exitPair, zero_add] using
      hF.ae_hittingAfter_compl_ne_top 0 (isBounded_ball (x := (0 : E)) (r := r))
  have h := eq_fst_prod_map_smul_uniformSphereMeasure
    (ν := P.map fun ω ↦ exitPair r (F ω)) hr ?_ fun f ↦ ?_
  · rwa [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hEF] at h
  · refine (ae_map_iff hEF (measurable_snd.norm (measurableSet_singleton r))).2 ?_
    filter_upwards [hfin, hF'.eval_zero_ae_eq_zero] with ω hω h0
    exact norm_exitPair_snd hr h0 hω
  · have hc := congrArg (Measure.map (exitPair r)) (hF'.map_postcomp_linearIsometryEquiv f)
    have hfm : AEMeasurable (fun ω ↦ (⟨f, f.continuous⟩ : C(E, E)).comp (F ω)) P :=
      (ContinuousMap.continuous_postcomp _).measurable.comp_aemeasurable hm
    rw [AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hfm,
      AEMeasurable.map_map_of_aemeasurable hE.aemeasurable hm] at hc
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_id.prodMap f.continuous.measurable).aemeasurable hEF]
    simpa only [Function.comp_def, exitPair_comp] using hc

/-- Let `W` be a Brownian motion in `E` and `r > 0`. The joint law of the exit time of `x + W` from
the ball of radius `r` about its starting point `x` and of the exit position is the product of the
law of the exit time and the uniform law on the sphere of radius `r` about `x`. -/
private theorem IsBrownian.map_prodMk_hittingAfter_compl_ball (hW : IsBrownian W P)
    (hr : 0 < r) (x : E) :
    P.map (fun ω ↦ (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0,
        x + W (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0).untopA ω)) =
      (P.map fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0).prod
        ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ x + r • (u : E)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨F, hFm, hFW, hF⟩ := hW.exists_exitPair_ae_eq r x
  have hadd : Measurable (x + · : E → E) := measurable_const_add x
  have hτ : (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0) =ᵐ[P]
      fun ω ↦ (exitPair r (F ω)).1 := hF.fun_comp Prod.fst
  have hFr : Measurable fun ω ↦ exitPair r (F ω) := measurable_exitPair.comp hFm
  have h := congrArg (Measure.map (Prod.map id (x + ·))) (map_exitPair hr hFW)
  rw [← Measure.map_prod_map _ _ measurable_id hadd, Measure.map_id,
    Measure.map_map hadd (by fun_prop), Measure.map_map (measurable_id.prodMap hadd) hFr] at h
  rw [Measure.map_congr hF, Measure.map_congr hτ]
  exact h

/-- **The exit position is uniform on the sphere.** A Brownian motion started at the centre `x` of
a ball of radius `r > 0` leaves the ball at a point distributed as `x + r • u`, for `u` uniform on
the unit sphere. -/
theorem IsBrownian.hasLaw_hittingAfter_compl_ball (hW : IsBrownian W P) (hr : 0 < r) (x : E) :
    HasLaw (fun ω ↦ x + W (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0).untopA ω)
      ((uniformSphereMeasure E).map fun u : sphere (0 : E) 1 ↦ x + r • (u : E)) P where
  aemeasurable := (hW.aemeasurable_prodMk_hittingAfter_compl_ball r x).snd
  map_eq := by
    have := hW.isProbabilityMeasure
    have h := congrArg Measure.snd (hW.map_prodMk_hittingAfter_compl_ball hr x)
    rwa [Measure.snd_prod, Measure.snd, AEMeasurable.map_map_of_aemeasurable
      measurable_snd.aemeasurable (hW.aemeasurable_prodMk_hittingAfter_compl_ball r x)] at h

omit [Nontrivial E] in
/-- **The exit position is independent of the exit time** for a Brownian motion started at the
centre of a ball. -/
theorem IsBrownian.indepFun_hittingAfter_compl_ball (hW : IsBrownian W P) (r : ℝ) (x : E) :
    IndepFun (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0)
      (fun ω ↦ x + W (Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0).untopA ω) P := by
  have := hW.isProbabilityMeasure
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp only [Subsingleton.elim _ (0 : E)]
    exact indepFun_const_right _ _
  rcases le_or_gt r 0 with hr | hr
  · -- The ball is empty, so the exit time is `0`.
    have hτ (ω : Ω) : Function.hittingAfter (fun t ↦ x + W t ω) (ball x r)ᶜ 0 = 0 :=
      le_antisymm (Function.hittingAfter_le_of_mem le_rfl (by simp [ball_eq_empty.2 hr])) bot_le
    simp only [hτ]
    exact indepFun_const_left _ _
  have hm := hW.aemeasurable_prodMk_hittingAfter_compl_ball r x
  rw [indepFun_iff_map_prod_eq_prod_map_map hm.fst hm.snd,
    (hW.hasLaw_hittingAfter_compl_ball hr x).map_eq]
  exact hW.map_prodMk_hittingAfter_compl_ball hr x

end TauCeti.Probability
