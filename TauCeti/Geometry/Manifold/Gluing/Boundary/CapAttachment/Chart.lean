/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.CapAttachment
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma

/-!
# Coordinate balls for attached caps

The unit cap together with its retained collar has radial coordinates of radius less than two.
Rescaling these coordinates gives a whole-space ball for connected sum.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Manifold Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.CapAttachment

universe u

variable {n : ℕ} {k : ℕ∞ω} {V ι M : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = n + 1)] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (p : (Σ _ : ι, ↥(sphere (0 : V) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M))
  (c : SmoothCollar n k M) (i : ι)

private def ballDirection (v : ballOpens V 2) (hv : (v : V) ≠ 0) : sphere (0 : V) 1 :=
  ((radialPolarDiffeomorph (n := n)).symm ⟨v.val, mem_puncturedSpace.2 hv⟩).2

private def ballDepth (v : ballOpens V 2) (hv : (v : V) ≠ 0) : BoundaryPushout.signedDepth :=
  ⟨‖(v : V)‖ - 1, BoundaryPushout.mem_signedDepth.2
    ⟨by linarith [norm_pos_iff.2 hv], by linarith [mem_ballOpens.1 v.property]⟩⟩

omit [InnerProductSpace ℝ V] in
private theorem coe_ballDepth (v : ballOpens V 2) (hv : (v : V) ≠ 0) :
    (ballDepth v hv : ℝ) = ‖(v : V)‖ - 1 := (rfl)

private def ballChart (v : ballOpens V 2) : Capped p := by
  classical
  exact if hv : (v : V) = 0 then capInclusion p i ⟨0, by simp⟩ else
    BoundaryPushout.seamCollar c capCollar (boundaryIdentification p)
      (p ⟨i, ballDirection (n := n) v hv⟩, ballDepth v hv)

open _root_.TauCeti.EuclideanHalfSpace in
private theorem ballChart_eq_capInclusion (v : ballOpens V 2) (h : ‖(v : V)‖ ≤ 1) :
    ballChart p c i v = capInclusion p i ⟨v.val, mem_closedBall_zero_iff.2 h⟩ := by
  classical
  by_cases hv : (v : V) = 0
  · simp [ballChart, hv]
  let u := ballDirection (n := n) v hv
  let b := sphereDiffeomorphBoundaryClosedBall (n := n) (E := V) u
  have hb : boundaryIdentification p (p ⟨i, u⟩) =
      boundarySigmaDiffeomorph (k := k) (fun _ : ι ↦ ↥(closedBall (0 : V) 1)) ⟨i, b⟩ := by
    apply Subtype.ext
    rw [boundaryIdentification_apply_coe, coe_boundarySigmaDiffeomorph_mk]
    exact congrArg (Sigma.mk i) (Subtype.ext (sphereDiffeomorphBoundaryClosedBall_apply_coe u).symm)
  have hdepth : (ballDepth v hv : ℝ) ≤ 0 := by rw [coe_ballDepth]; exact sub_nonpos.2 h
  rw [ballChart, dite_eq_right hv, BoundaryPushout.seamCollar_of_nonpos _ _ _ _ hdepth]
  rw [hb, capCollar_apply_mk, capInclusion_eq_pushout_inr_comp, Function.comp_apply]
  apply congrArg
  apply congrArg (Sigma.mk i)
  apply Subtype.ext
  rw [SmoothCollar.coe_closedBall_apply, coe_homeomorphNormalIioOpens_symm,
    normalRay_coe_apply, max_eq_left (neg_nonneg.2 hdepth)]
  dsimp only [Subtype.coe_mk]
  rw [coe_ballDepth, sub_neg_eq_add, add_sub_cancel]
  rw [show (b.val : V) = u.val from sphereDiffeomorphBoundaryClosedBall_apply_coe u]
  dsimp only [u, ballDirection]
  rw [coe_radialPolarDiffeomorph_symm_apply_snd, smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]

open _root_.TauCeti.EuclideanHalfSpace in
private theorem ballChart_eq_retainedInclusion (v : ballOpens V 2) (h : 1 ≤ ‖(v : V)‖) :
    let hv : (v : V) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one h)
    ballChart p c i v = retainedInclusion p (c (p ⟨i, ballDirection (n := n) v hv⟩,
      (homeomorphNormalIioOpens 1).symm
        ⟨‖(v : V)‖ - 1, sub_nonneg.2 h, by linarith [mem_ballOpens.1 v.property]⟩)) := by
  intro hv
  classical
  have hdepth : 0 ≤ (ballDepth v hv : ℝ) := by rw [coe_ballDepth]; exact sub_nonneg.2 h
  rw [ballChart, dite_eq_right hv, BoundaryPushout.seamCollar_of_nonneg _ _ _ _ hdepth,
    retainedInclusion_eq_pushout_inl]
  -- The two interval points have the value in coe_ballDepth and differ only in their proofs.
  rfl

private theorem ballChart_eq_seamCollar (v : ballOpens V 2) (hv : (v : V) ≠ 0) :
    ballChart p c i v = BoundaryPushout.seamCollar c capCollar (boundaryIdentification p)
      (p ⟨i, ballDirection (n := n) v hv⟩, ballDepth v hv) := by
  classical
  rw [ballChart, dite_eq_right hv]

private theorem eq_of_ballChart_eq_of_zero {v w : ballOpens V 2} (hv : (v : V) = 0)
    (h : ballChart p c i v = ballChart p c i w) : v = w := by
  have hv' : ‖(v : V)‖ ≤ 1 := by simp [hv]
  rw [ballChart_eq_capInclusion p c i v hv'] at h
  by_cases hw : ‖(w : V)‖ ≤ 1
  · rw [ballChart_eq_capInclusion p c i w hw] at h
    exact Subtype.ext (congrArg (fun x : closedBall (0 : V) 1 ↦ (x : V))
      ((isClosedEmbedding_capInclusion p i).injective h))
  · rw [ballChart_eq_retainedInclusion p c i w (le_of_lt (lt_of_not_ge hw))] at h
    have hx := (capInclusion_mem_range_retainedInclusion_iff p i ⟨v.val, _⟩).1 ⟨_, h.symm⟩
    simp [hv] at hx

private theorem injective_ballChart : Function.Injective (ballChart p c i) := by
  intro v w h
  by_cases hv : (v : V) = 0
  · exact eq_of_ballChart_eq_of_zero p c i hv h
  by_cases hw : (w : V) = 0
  · exact (eq_of_ballChart_eq_of_zero p c i hw h.symm).symm
  rw [ballChart_eq_seamCollar p c i v hv, ballChart_eq_seamCollar p c i w hw] at h
  have he := (BoundaryPushout.isOpenEmbedding_seamCollar c capCollar
    (boundaryIdentification p)).injective h
  have hu : ballDirection (n := n) v hv = ballDirection (n := n) w hw := by
    have hpair := p.injective (congrArg Prod.fst he)
    exact eq_of_heq (Sigma.mk.inj_iff.1 hpair).2
  have hr : ‖(v : V)‖ = ‖(w : V)‖ := by
    have hs := congrArg (fun q ↦ (q.2 : ℝ)) he
    simp only [coe_ballDepth] at hs
    linarith
  apply Subtype.ext
  have hpolar : (radialPolarDiffeomorph (n := n)).symm ⟨v.val, mem_puncturedSpace.2 hv⟩ =
      (radialPolarDiffeomorph (n := n)).symm ⟨w.val, mem_puncturedSpace.2 hw⟩ := by
    refine Prod.ext (Subtype.ext ?_) hu
    simpa only [coe_radialPolarDiffeomorph_symm_apply_fst] using hr
  exact congrArg (fun x : puncturedSpace V ↦ (x : V))
    ((radialPolarDiffeomorph (n := n)).symm.injective hpolar)

private def puncturedChartDomain (V : Type*) [NormedAddCommGroup V] : Opens V :=
  ballOpens V 2 ⊓ puncturedSpace V

private def radiusShift : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  Diffeomorph.smulAdd ∞ (1 : ℝ) (-1 : ℝ) one_ne_zero

private theorem isLocalDiffeomorph_radiusShift :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : Manifold.Cone.radiusDomain ↦ radiusShift (s : ℝ)) :=
  fun s ↦ (isLocalDiffeomorph_subtype_val s).comp (hg := radiusShift.isLocalDiffeomorph _)

private def shiftedPolar (x : puncturedChartDomain V) :
    sphere (0 : V) 1 × BoundaryPushout.signedDepth :=
  (ballDirection (n := n) (Opens.inclusion (show puncturedChartDomain V ≤ ballOpens V 2 from
    inf_le_left) x) (mem_puncturedSpace.1 x.property.2),
    ballDepth (Opens.inclusion (show puncturedChartDomain V ≤ ballOpens V 2 from inf_le_left) x)
      (mem_puncturedSpace.1 x.property.2))

open Manifold.Cone (radiusDomain) in
private theorem shiftedPolar_coe_eq (x : puncturedChartDomain V) :
    let read : radiusDomain × sphere (0 : V) 1 :=
      (radialPolarDiffeomorph (n := n)).symm (Opens.inclusion inf_le_right x)
    Prod.map id Subtype.val (shiftedPolar (n := n) x) =
      (read.2, radiusShift (read.1 : ℝ)) := by
  dsimp only
  apply Prod.ext
  · rw [Prod.map_fst, id_eq, shiftedPolar, ballDirection]
  · rw [Prod.map_snd, shiftedPolar, coe_ballDepth, coe_radialPolarDiffeomorph_symm_apply_fst,
      radiusShift,
      Diffeomorph.smulAdd_apply, one_smul, sub_eq_add_neg]

open Manifold.Cone (radiusDomain) in
private theorem isLocalDiffeomorph_shiftedPolar :
    IsLocalDiffeomorph 𝓘(ℝ, V) ((𝓡 n).prod 𝓘(ℝ)) ∞ (shiftedPolar (n := n) (V := V)) := by
  intro w
  let hright : puncturedChartDomain V ≤ puncturedSpace V := inf_le_right
  let read : puncturedChartDomain V → radiusDomain × sphere (0 : V) 1 :=
    (radialPolarDiffeomorph (n := n)).symm ∘ Opens.inclusion hright
  have hread : IsLocalDiffeomorph 𝓘(ℝ, V) (𝓘(ℝ).prod (𝓡 n)) ∞ read := by
    intro x
    exact (isLocalDiffeomorph_inclusion hright x).comp
      (hg := (radialPolarDiffeomorph (n := n)).symm.isLocalDiffeomorph _)
  let coords := shiftedPolar (n := n) (V := V)
  let forget : sphere (0 : V) 1 × BoundaryPushout.signedDepth → sphere (0 : V) 1 × ℝ :=
    Prod.map id Subtype.val
  have hforget : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) ∞ forget :=
    (Diffeomorph.refl (𝓡 n) (sphere (0 : V) 1) ∞).isLocalDiffeomorph.prodMap
      isLocalDiffeomorph_subtype_val
  have hmap := (isLocalDiffeomorph_radiusShift.prodMap
    (Diffeomorph.refl (𝓡 n) (sphere (0 : V) 1) ∞).isLocalDiffeomorph) (read w)
  let swap := Diffeomorph.prodComm 𝓘(ℝ) (𝓡 n) ℝ (sphere (0 : V) 1) ∞
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, V) ((𝓡 n).prod 𝓘(ℝ)) ∞ (forget ∘ coords) w := by
    refine ((hread w).comp (hg := hmap.comp (hg := swap.isLocalDiffeomorph _)))
      |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    exact shiftedPolar_coe_eq x
  have hc : Continuous coords := by
    refine hread.contMDiff.continuous.snd.prodMk ?_
    exact (continuous_norm.comp (continuous_subtypeVal : Continuous (Subtype.val :
      puncturedChartDomain V → V))).sub continuous_const |>.subtype_mk _
  exact hcomp.of_comp_left (hforget (coords w)) hc.continuousAt

/-- The boundary parametrization for a single cap label, extended by the identity on signed
collar depths. -/
def boundaryCollarParam (z : sphere (0 : V) 1 × BoundaryPushout.signedDepth) :
    ↥((𝓡∂ (n + 1)).boundary M) × BoundaryPushout.signedDepth :=
  (p ⟨i, z.1⟩, z.2)

/-- The parametrization uses the chosen label on the boundary and preserves the depth. -/
@[simp]
theorem boundaryCollarParam_apply (z : sphere (0 : V) 1 × BoundaryPushout.signedDepth) :
    boundaryCollarParam p i z = (p ⟨i, z.1⟩, z.2) := (rfl)

/-- The boundary parametrization of each cap collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_boundaryCollarParam :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) k
      (boundaryCollarParam p i) := by
  have hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (p ∘ Sigma.mk i) :=
    fun u ↦ (isLocalDiffeomorph_sigmaMk i u).comp (hg := p.isLocalDiffeomorph _)
  exact hp.prodMap
    (Diffeomorph.refl 𝓘(ℝ) BoundaryPushout.signedDepth k).isLocalDiffeomorph

private theorem ballChart_comp_inclusion_puncturedChartDomain
    (hle : puncturedChartDomain V ≤ ballOpens V 2) :
    ballChart p c i ∘ Opens.inclusion hle =
      BoundaryPushout.seamCollar c capCollar (boundaryIdentification p) ∘
        boundaryCollarParam p i ∘ shiftedPolar (n := n) := by
  funext x
  exact ballChart_eq_seamCollar p c i (Opens.inclusion hle x)
    (mem_puncturedSpace.1 x.property.2)

private theorem isLocalDiffeomorphAt_ballChart_nonzero [IsManifold (𝓡∂ (n + 1)) k M] (hk : k ≤ ∞)
    (v : ballOpens V 2) (hv : (v : V) ≠ 0) :
    letI := chartedSpace p c
    IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 (n + 1)) k (ballChart p c i) v := by
  rw [chartedSpace_def]
  let := BoundaryPushout.chartedSpace c (capCollar (ι := ι) (E := V)) (boundaryIdentification p)
  let w : puncturedChartDomain V := ⟨v.val, v.property, mem_puncturedSpace.2 hv⟩
  let hleft : puncturedChartDomain V ≤ ballOpens V 2 := inf_le_left
  let coords := shiftedPolar (n := n) (V := V)
  have hcoords := (isLocalDiffeomorph_shiftedPolar (n := n) w).of_le hk
  have hpair := isLocalDiffeomorph_boundaryCollarParam p i (coords w)
  have hseam := BoundaryPushout.isLocalDiffeomorph_seamCollar c capCollar
    (boundaryIdentification p) (p ⟨i, (coords w).1⟩, (coords w).2)
  have hresult : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 (n + 1)) k
      (ballChart p c i ∘ Opens.inclusion hleft) w := by
    rw [ballChart_comp_inclusion_puncturedChartDomain]
    exact hcoords.comp (hg := hpair.comp (hg := hseam))
  exact hresult.of_comp_right (isLocalDiffeomorph_inclusion hleft w)

private theorem ballChart_comp_inclusion_unitBall :
    ballChart p c i ∘ Opens.inclusion (unitBallOpens_le_ballOpens (by norm_num)) =
      (fun x : unitBallOpens V ↦ capInclusion p i (unitBallToClosedBall x)) := by
  funext x
  simp only [Function.comp_apply]
  rw [ballChart_eq_capInclusion p c i _ (mem_unitBallOpens.1 x.property).le]
  exact congrArg (capInclusion p i) (Subtype.ext (coe_unitBallToClosedBall x).symm)

private theorem isLocalDiffeomorphAt_ballChart_zero [IsManifold (𝓡∂ (n + 1)) k M]
    (v : ballOpens V 2) (hv : (v : V) = 0) :
    letI := chartedSpace p c
    IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 (n + 1)) k (ballChart p c i) v := by
  let := chartedSpace p c
  have hcapBall := isLocalDiffeomorph_capInclusion_interior p c i
  let hle := unitBallOpens_le_ballOpens (E := V) (r := 2) (by norm_num)
  let w : unitBallOpens V := ⟨v.val, mem_unitBallOpens.2 (by simp [hv])⟩
  have he : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 (n + 1)) k
      (ballChart p c i ∘ Opens.inclusion hle) w := by
    rw [ballChart_comp_inclusion_unitBall]
    exact hcapBall w
  exact he.of_comp_right (isLocalDiffeomorph_inclusion hle w)

/-- The cap centre, the radial cap interior and the retained collar, parametrized on the entire
model space. The attaching sphere has radius one in these coordinates. -/
def capBall (v : V) : Capped p := ballChart p c i (doubleBallDiffeomorph v)

/-- The cap and its retained collar embed injectively in the capped manifold. -/
theorem capBall_injective : Function.Injective (capBall p c i) :=
  (injective_ballChart p c i).comp doubleBallDiffeomorph.injective

/-- The cap coordinates are a local diffeomorphism on the whole model space. -/
theorem isLocalDiffeomorph_capBall [IsManifold (𝓡∂ (n + 1)) k M] (hk : k ≤ ∞) :
    letI := chartedSpace p c
    IsLocalDiffeomorph 𝓘(ℝ, V) (𝓡 (n + 1)) k (capBall p c i) := by
  let := chartedSpace p c
  intro v
  have hc : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 (n + 1)) k
      (ballChart p c i) (doubleBallDiffeomorph v) := by
    by_cases hv : (doubleBallDiffeomorph v : V) = 0
    · exact isLocalDiffeomorphAt_ballChart_zero p c i (doubleBallDiffeomorph v) hv
    · exact isLocalDiffeomorphAt_ballChart_nonzero p c i hk (doubleBallDiffeomorph v) hv
  exact ((doubleBallDiffeomorph.isLocalDiffeomorph v).of_le hk).comp (hg := hc)

private theorem isLocalHomeomorph_ballChart : IsLocalHomeomorph (ballChart p c i) := by
  intro v
  by_cases hv : (v : V) = 0
  · let hle := unitBallOpens_le_ballOpens (E := V) (r := 2) (by norm_num)
    have he : IsOpenEmbedding (ballChart p c i ∘ Opens.inclusion hle) := by
      rw [ballChart_comp_inclusion_unitBall]
      exact isOpenEmbedding_capInclusion_interior p i
    exact (he.isLocalHomeomorph.isLocalHomeomorphOn.of_comp_right
      (Opens.isOpenEmbedding_of_le hle).isLocalHomeomorph.isLocalHomeomorphOn) v
      ⟨⟨v.val, mem_unitBallOpens.2 (by simp [hv])⟩, mem_univ _, rfl⟩
  · let hleft : puncturedChartDomain V ≤ ballOpens V 2 := inf_le_left
    have he : IsLocalHomeomorph (ballChart p c i ∘ Opens.inclusion hleft) := by
      have hseam :=
        BoundaryPushout.isOpenEmbedding_seamCollar c capCollar (boundaryIdentification p)
      have hpair := (isLocalDiffeomorph_boundaryCollarParam p i).isLocalHomeomorph
      have hcoords := (isLocalDiffeomorph_shiftedPolar (n := n) (V := V)).isLocalHomeomorph
      rw [ballChart_comp_inclusion_puncturedChartDomain]
      exact hseam.isLocalHomeomorph.comp (hpair.comp hcoords)
    exact (he.isLocalHomeomorphOn.of_comp_right
      (Opens.isOpenEmbedding_of_le hleft).isLocalHomeomorph.isLocalHomeomorphOn) v
      ⟨⟨v.val, v.property, mem_puncturedSpace.2 hv⟩, mem_univ _, rfl⟩

/-- The cap coordinates give an open embedding into the capped space. -/
theorem isOpenEmbedding_capBall :
    IsOpenEmbedding (capBall p c i) := by
  exact ((isLocalHomeomorph_ballChart p c i).comp
    doubleBallDiffeomorph.toHomeomorph.isLocalHomeomorph).isOpenEmbedding_of_injective
      (capBall_injective p c i)

/-- The centre of the coordinate ball is the centre of the attached cap at its label. -/
@[simp]
theorem capBall_zero : capBall p c i 0 = capInclusion p i ⟨0, by simp⟩ := by
  classical
  simp [capBall, ballChart]

/-- The coordinate ball uses the actual cap inclusion up to and including the attaching sphere. -/
theorem capBall_eq_capInclusion (v : V) (h : ‖v‖ ≤ 1) :
    capBall p c i v = capInclusion p i
      ⟨(2 / Real.sqrt (3 + ‖v‖ ^ 2)) • v, by
        rw [← coe_doubleBallDiffeomorph_apply, mem_closedBall_zero_iff]
        exact norm_doubleBallDiffeomorph_le_one_iff.2 h⟩ := by
  rw [capBall, ballChart_eq_capInclusion p c i _ (norm_doubleBallDiffeomorph_le_one_iff.2 h)]
  exact congrArg (capInclusion p i) (Subtype.ext (coe_doubleBallDiffeomorph_apply v))

private theorem norm_doubleBallDiffeomorph_smul_sphere (u : sphere (0 : V) 1) {r : ℝ} (hr : 0 < r) :
    ‖(doubleBallDiffeomorph (r • u.val) : V)‖ = 2 * r / Real.sqrt (3 + r ^ 2) := by
  rw [norm_doubleBallDiffeomorph, norm_smul_of_mem_sphere hr.le u]

private theorem direction_doubleBallDiffeomorph_smul_sphere
    (u : sphere (0 : V) 1) {r : ℝ} (hr : 0 < r)
    (hne : (doubleBallDiffeomorph (r • u.val) : V) ≠ 0) :
    ballDirection (n := n) (doubleBallDiffeomorph (r • u.val)) hne = u := by
  apply Subtype.ext
  rw [ballDirection, coe_radialPolarDiffeomorph_symm_apply_snd]
  rw [← NormedSpace.normalize, coe_doubleBallDiffeomorph_apply,
    NormedSpace.normalize_smul_of_pos (by positivity),
    NormedSpace.normalize_smul_of_pos hr]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.1 u.property)

private theorem capBall_depth_mem {r : ℝ} (hr : 1 ≤ r) :
    2 * r / Real.sqrt (3 + r ^ 2) - 1 ∈ Ico (0 : ℝ) 1 := by
  have hnorm : ‖r‖ = r := Real.norm_of_nonneg (zero_le_one.trans hr)
  have h := norm_doubleBallDiffeomorph r
  rw [hnorm] at h
  have hr' : 1 ≤ ‖r‖ := by rwa [hnorm]
  have hlo := one_le_norm_doubleBallDiffeomorph_iff.2 hr'
  have hhi := mem_ballOpens.1 (doubleBallDiffeomorph r).property
  rw [h] at hlo hhi
  exact ⟨sub_nonneg.2 hlo, by linarith⟩

open _root_.TauCeti.EuclideanHalfSpace in
/-- At radius `r ≥ 1`, the cap coordinates read the original retained collar at normal depth
`2r / √(3 + r²) - 1`, in the direction `u`. -/
theorem capBall_smul_eq_retainedInclusion (u : sphere (0 : V) 1) {r : ℝ} (hr : 1 ≤ r) :
    capBall p c i (r • u.val) = retainedInclusion p (c (p ⟨i, u⟩,
      (homeomorphNormalIioOpens 1).symm ⟨2 * r / Real.sqrt (3 + r ^ 2) - 1,
        by exact capBall_depth_mem hr⟩)) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hn : 1 ≤ ‖(doubleBallDiffeomorph (r • u.val) : V)‖ :=
    one_le_norm_doubleBallDiffeomorph_iff.2 (by
    simpa only [norm_smul_of_mem_sphere hp.le u] using hr)
  rw [capBall, ballChart_eq_retainedInclusion p c i _ hn]
  simp only [direction_doubleBallDiffeomorph_smul_sphere u hp,
    norm_doubleBallDiffeomorph_smul_sphere u hp]

/-- The attaching sphere in the cap coordinates is the specified boundary parametrization. -/
@[simp]
theorem capBall_sphere (u : sphere (0 : V) 1) :
    capBall p c i u.val = retainedInclusion p (p ⟨i, u⟩).val := by
  rw [capBall, ballChart_eq_capInclusion p c i _ (by
    rw [coe_doubleBallDiffeomorph_of_mem_sphere, mem_sphere_zero_iff_norm.1 u.property]),
    retainedInclusion_boundary_eq_capInclusion]
  apply congrArg (capInclusion p i)
  exact Subtype.ext (coe_doubleBallDiffeomorph_of_mem_sphere u)

/-- The retained piece meets the coordinate ball precisely at radii at least one. -/
@[simp↓]
theorem capBall_mem_range_retainedInclusion_iff (v : V) :
    capBall p c i v ∈ range (retainedInclusion p) ↔ 1 ≤ ‖v‖ := by
  by_cases h : 1 ≤ ‖v‖
  · have hn := one_le_norm_doubleBallDiffeomorph_iff.2 h
    rw [capBall, ballChart_eq_retainedInclusion p c i _ hn]
    exact iff_of_true (mem_range_self _) h
  · have hs := norm_doubleBallDiffeomorph_lt_one_iff.2 (lt_of_not_ge h)
    rw [capBall, ballChart_eq_capInclusion p c i _ hs.le,
      capInclusion_mem_range_retainedInclusion_iff, mem_sphere_zero_iff_norm]
    exact iff_of_false hs.ne h

/-- The closed cap occupies precisely the closed unit ball in its coordinates. -/
@[simp↓]
theorem capBall_mem_range_capInclusion_iff (v : V) :
    capBall p c i v ∈ range (capInclusion p i) ↔ ‖v‖ ≤ 1 := by
  by_cases h : ‖v‖ ≤ 1
  · rw [capBall_eq_capInclusion p c i v h]
    exact iff_of_true (mem_range_self _) h
  · refine iff_of_false ?_ h
    rintro ⟨x, hx⟩
    have hs := (capInclusion_mem_range_retainedInclusion_iff p i x).1 (by
      rw [hx, capBall_mem_range_retainedInclusion_iff]
      exact (lt_of_not_ge h).le)
    let u : sphere (0 : V) 1 := ⟨x.val, hs⟩
    have he : capBall p c i u.val = capBall p c i v := by
      rw [capBall_sphere, retainedInclusion_boundary_eq_capInclusion]
      exact hx
    apply h
    rw [← capBall_injective p c i he, mem_sphere_zero_iff_norm.1 u.property]

/-- The closed unit ball maps onto the attached cap at its label. -/
theorem image_capBall_closedBall :
    capBall p c i '' closedBall 0 1 = range (capInclusion p i) := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact (capBall_mem_range_capInclusion_iff p c i v).2 (mem_closedBall_zero_iff.1 hv)
  · rintro _ ⟨x, rfl⟩
    have hx := mem_closedBall_zero_iff.1 x.property
    let v : ballOpens V 2 := ⟨x.val, mem_ballOpens.2 (hx.trans_lt (by norm_num))⟩
    refine ⟨doubleBallDiffeomorph.symm v, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · apply norm_doubleBallDiffeomorph_le_one_iff.1
      rw [doubleBallDiffeomorph.apply_symm_apply]
      exact hx
    · rw [capBall, doubleBallDiffeomorph.apply_symm_apply, ballChart_eq_capInclusion p c i v hx]

/-- Every point of the actual closed cap is in the coordinate ball of that cap. -/
theorem range_capInclusion_subset_range_capBall :
    range (capInclusion p i) ⊆ range (capBall p c i) := by
  rw [← image_capBall_closedBall p c i]
  exact image_subset_range _ _

private theorem ballChart_ne_of_eq_zero {j : ι} (hij : i ≠ j) {v w : ballOpens V 2}
    (hv : (v : V) = 0) : ballChart p c i v ≠ ballChart p c j w := by
  intro he
  rw [ballChart_eq_capInclusion p c i v (by simp [hv])] at he
  by_cases hw : ‖(w : V)‖ ≤ 1
  · rw [ballChart_eq_capInclusion p c j w hw] at he
    exact Set.disjoint_left.1 (pairwise_disjoint_range_capInclusion p hij) (mem_range_self _)
      ⟨_, he.symm⟩
  · rw [ballChart_eq_retainedInclusion p c j w (lt_of_not_ge hw).le] at he
    have hs := (capInclusion_mem_range_retainedInclusion_iff p i ⟨v.val, _⟩).1 ⟨_, he.symm⟩
    simp [hv] at hs

/-- The coordinate balls for distinct labels are disjoint, including their retained collars. -/
theorem pairwise_disjoint_range_capBall :
    Pairwise (Function.onFun Disjoint fun i ↦ range (capBall p c i)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  let v := doubleBallDiffeomorph x
  let w := doubleBallDiffeomorph y
  -- In radius-two coordinates the centres and signed collar points have separate formulas.
  simp only [capBall] at he
  by_cases hv : (v : V) = 0
  · exact ballChart_ne_of_eq_zero p c i hij hv he.symm
  by_cases hw : (w : V) = 0
  · exact ballChart_ne_of_eq_zero p c j hij.symm hw he
  rw [ballChart_eq_seamCollar p c j w hw, ballChart_eq_seamCollar p c i v hv] at he
  have h := (BoundaryPushout.isOpenEmbedding_seamCollar c capCollar
    (boundaryIdentification p)).injective he
  exact hij (congrArg Sigma.fst (p.injective (congrArg Prod.fst h))).symm

/-- The retained piece and the coordinate balls of all attached caps cover the capped space. -/
theorem range_retainedInclusion_union_iUnion_range_capBall :
    range (retainedInclusion p) ∪ ⋃ i, range (capBall p c i) = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  by_cases hy : y ∈ ⋃ i, range (capInclusion p i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact Or.inr (mem_iUnion.2 ⟨i, range_capInclusion_subset_range_capBall p c i hi⟩)
  · have hi : y ∈ retainedInclusion p '' (𝓡∂ (n + 1)).interior M := by
      rwa [image_retainedInclusion_interior]
    exact Or.inl (image_subset_range _ _ hi)

/-- The retained piece is the complement of the open cap interiors in their coordinates. -/
theorem range_retainedInclusion_eq_compl_iUnion :
    range (retainedInclusion p) = (⋃ j, capBall p c j '' ball 0 1)ᶜ := by
  ext x
  rw [mem_compl_iff]
  constructor
  · intro hx h
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 h
    exact (mem_ball_zero_iff.1 hv).not_ge ((capBall_mem_range_retainedInclusion_iff p c j v).1 hx)
  · intro hx
    have hcover := range_retainedInclusion_union_iUnion_range_capBall p c
    obtain h | h := hcover.symm ▸ mem_univ x
    · exact h
    · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 h
      exact (capBall_mem_range_retainedInclusion_iff p c j v).2
        (le_of_not_gt fun hv ↦ hx (mem_iUnion.2 ⟨j, v, mem_ball_zero_iff.2 hv, rfl⟩))

end TauCeti.CapAttachment
