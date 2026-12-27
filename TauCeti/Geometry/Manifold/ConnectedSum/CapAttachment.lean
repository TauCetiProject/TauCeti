/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ConnectedSum.Smooth
public import TauCeti.Geometry.Manifold.Gluing.Boundary.CapAttachment.Chart
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Algebra.Order.Field.CayleyTransform
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Manifold.ConnectedSum.Topology
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Reconstructing a separating neck by connected sum

The retained sides map into the punctured capped pieces. Their boundary inclusions agree in
the connected sum because inversion fixes the unit sphere. The map is a diffeomorphism when the
cap collars use the depth change that sends reciprocal radii to opposite signed depths.

## Main results

* `TauCeti.ConnectedSum.diffeomorphOfSingleCapAttachments`: the original smooth gluing is the
  connected sum of its two capped sides.
* `TauCeti.ConnectedSum.diffeomorphOfSingleCapAttachments_apply_seamCollar_eq_inl`:
  the diffeomorphism reads signed depth `t` as radius `√((1 + t) / (1 - t))` in the first cap.
* `TauCeti.ConnectedSum.diffeomorphOfSingleCapAttachments_apply_seamCollar_eq_inr`:
  the second cap reads the same point at the reciprocal radius.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §13 and Proposition 15.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits EuclideanGeometry Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.ConnectedSum

section RadialDepth

open _root_.TauCeti.EuclideanHalfSpace
open Manifold.Cone (radiusDomain mem_radiusDomain coe_radiusDomain_pos)

private def capDepthToNeck (s : ℝ) : ℝ := (2 * (1 + s) ^ 2 - 2) / ((1 + s) ^ 2 + 2)

private def neckDepthToCap (t : ℝ) : ℝ := Real.sqrt (2 * (1 + t) / (2 - t)) - 1

private theorem capDepthToNeck_mem {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    capDepthToNeck s ∈ Ico (0 : ℝ) 1 := by
  unfold capDepthToNeck
  have hpos : 0 < (1 + s) ^ 2 + 2 := by positivity
  refine ⟨(div_nonneg ?_ hpos.le), (div_lt_one hpos).2 ?_⟩ <;>
    nlinarith only [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.2 hs.2.le)]

private theorem neckDepthToCap_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    neckDepthToCap t ∈ Ico (0 : ℝ) 1 := by
  have hpos : 0 < 2 - t := by linarith [ht.2]
  have hone : 1 ≤ 2 * (1 + t) / (2 - t) := (le_div_iff₀ hpos).2 (by linarith [ht.1])
  have hfour : 2 * (1 + t) / (2 - t) < (1 + 1) ^ 2 :=
    (div_lt_iff₀ hpos).2 (by linarith [ht.2])
  exact ⟨sub_nonneg.2 (Real.one_le_sqrt.2 hone), sub_lt_iff_lt_add.2
    ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 + 1)).2 hfour)⟩

private theorem neckDepthToCap_capDepthToNeck {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    neckDepthToCap (capDepthToNeck s) = s := by
  have hden : (1 + s) ^ 2 + 2 ≠ 0 := by positivity
  have h : 2 * (1 + capDepthToNeck s) / (2 - capDepthToNeck s) = (1 + s) ^ 2 := by
    have hlt : capDepthToNeck s < 1 := (capDepthToNeck_mem hs).2
    have hden' : 2 - capDepthToNeck s ≠ 0 := by linarith
    apply (div_eq_iff hden').2
    unfold capDepthToNeck
    field_simp [hden]
    ring
  rw [neckDepthToCap, h, Real.sqrt_sq (by linarith [hs.1])]
  ring

private theorem capDepthToNeck_neckDepthToCap {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    capDepthToNeck (neckDepthToCap t) = t := by
  have hden : 0 < 2 - t := by linarith [ht.2]
  have hpos : 0 ≤ 2 * (1 + t) / (2 - t) := div_nonneg (by linarith [ht.1]) hden.le
  unfold capDepthToNeck neckDepthToCap
  rw [add_sub_cancel, Real.sq_sqrt hpos]
  apply (div_eq_iff (show 2 * (1 + t) / (2 - t) + 2 ≠ 0 by positivity)).2
  field_simp [hden.ne']
  ring

private def capDepthDiffeomorph : normalIioOpens 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ normalIioOpens 1 where
  toFun s := (homeomorphNormalIioOpens 1).symm
    ⟨capDepthToNeck ((s : EuclideanHalfSpace 1).val 0),
      capDepthToNeck_mem (val_zero_mem_Ico_of_mem_normalIioOpens s.property)⟩
  invFun t := (homeomorphNormalIioOpens 1).symm
    ⟨neckDepthToCap ((t : EuclideanHalfSpace 1).val 0),
      neckDepthToCap_mem (val_zero_mem_Ico_of_mem_normalIioOpens t.property)⟩
  left_inv s := by
    apply normalIioOpens_ext
    simp only [val_zero_homeomorphNormalIioOpens_symm]
    exact neckDepthToCap_capDepthToNeck (val_zero_mem_Ico_of_mem_normalIioOpens s.property)
  right_inv t := by
    apply normalIioOpens_ext
    simp only [val_zero_homeomorphNormalIioOpens_symm]
    exact capDepthToNeck_neckDepthToCap (val_zero_mem_Ico_of_mem_normalIioOpens t.property)
  contMDiff_toFun := by
    refine contMDiff_homeomorphNormalIioOpens_symm_of_contDiffOn (fun _ ↦ capDepthToNeck_mem) ?_
    intro t _
    apply ContDiffAt.contDiffWithinAt
    unfold capDepthToNeck
    fun_prop (disch := positivity)
  contMDiff_invFun := by
    refine contMDiff_homeomorphNormalIioOpens_symm_of_contDiffOn (fun _ ↦ neckDepthToCap_mem) ?_
    intro t ht
    apply ContDiffAt.contDiffWithinAt
    have hnum : 0 < 2 * (1 + t) := by linarith [ht.1]
    have hden : 0 < 2 - t := by linarith [ht.2]
    unfold neckDepthToCap
    fun_prop (disch := positivity)

private theorem val_zero_capDepthDiffeomorph (s : normalIioOpens 1) :
    (capDepthDiffeomorph s : EuclideanHalfSpace 1).val 0 =
      capDepthToNeck ((s : EuclideanHalfSpace 1).val 0) :=
  val_zero_homeomorphNormalIioOpens_symm _

private theorem capDepthDiffeomorph_zero :
    capDepthDiffeomorph (normalIioOpensZero one_pos) = normalIioOpensZero one_pos := by
  apply normalIioOpens_ext
  norm_num [val_zero_capDepthDiffeomorph, capDepthToNeck]

private def radiusAtDepth (t : ℝ) : ℝ := Real.sqrt ((1 + t) / (1 - t))

private def depthAtRadius (s : ℝ) : ℝ := (s ^ 2 - 1) / (s ^ 2 + 1)

private theorem radiusAtDepth_pos (t : BoundaryPushout.signedDepth) : 0 < radiusAtDepth t := by
  unfold radiusAtDepth
  exact Real.sqrt_pos.2 (div_pos (by linarith [BoundaryPushout.neg_one_lt_signedDepth t])
    (by linarith [BoundaryPushout.signedDepth_lt_one t]))

private theorem depthAtRadius_mem (s : radiusDomain) :
    depthAtRadius s ∈ BoundaryPushout.signedDepth := by
  have hpos : 0 < (s : ℝ) ^ 2 + 1 := by positivity
  have hsq : 0 < (s : ℝ) ^ 2 := sq_pos_of_pos (coe_radiusDomain_pos s)
  exact BoundaryPushout.mem_signedDepth.2
    ⟨(lt_div_iff₀ hpos).2 (by linarith), (div_lt_one hpos).2 (by linarith)⟩

private theorem depthAtRadius_radiusAtDepth (t : BoundaryPushout.signedDepth) :
    depthAtRadius (radiusAtDepth t) = (t : ℝ) := by
  have ha : 0 ≤ (1 + (t : ℝ)) / (1 - (t : ℝ)) :=
    div_nonneg (by linarith [BoundaryPushout.neg_one_lt_signedDepth t])
      (by linarith [BoundaryPushout.signedDepth_lt_one t])
  rw [depthAtRadius, radiusAtDepth, Real.sq_sqrt ha]
  exact ((one_add_div_one_sub_eq_iff (BoundaryPushout.signedDepth_lt_one t).ne
    (ne_of_gt (by positivity : 0 < (1 + (t : ℝ)) / (1 - (t : ℝ)) + 1))).1 rfl).symm

private theorem radiusAtDepth_depthAtRadius (s : radiusDomain) :
    radiusAtDepth (depthAtRadius s) = (s : ℝ) := by
  have ht := (BoundaryPushout.mem_signedDepth.1 (depthAtRadius_mem s)).2
  have he : (1 + depthAtRadius s) / (1 - depthAtRadius s) = (s : ℝ) ^ 2 :=
    (one_add_div_one_sub_eq_iff ht.ne (by positivity)).2 rfl
  rw [radiusAtDepth, he, Real.sqrt_sq (coe_radiusDomain_pos s).le]

private def signedDepthDiffeomorph : BoundaryPushout.signedDepth ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ radiusDomain where
  toFun t := ⟨radiusAtDepth t, mem_radiusDomain.2 (radiusAtDepth_pos t)⟩
  invFun s := ⟨depthAtRadius s, depthAtRadius_mem s⟩
  left_inv t := Subtype.ext (depthAtRadius_radiusAtDepth t)
  right_inv s := Subtype.ext (radiusAtDepth_depthAtRadius s)
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff radiusDomain _).1
    intro t
    have h₁ : 0 < 1 - (t : ℝ) := by linarith [BoundaryPushout.signedDepth_lt_one t]
    have h₂ : 0 < 1 + (t : ℝ) := by linarith [BoundaryPushout.neg_one_lt_signedDepth t]
    exact (contMDiffAt_subtype_iff (f := radiusAtDepth)).2
      (show ContDiffAt ℝ ∞ radiusAtDepth t by unfold radiusAtDepth; fun_prop (disch := positivity)
      ).contMDiffAt
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff BoundaryPushout.signedDepth _).1
    intro s
    exact (contMDiffAt_subtype_iff (f := depthAtRadius)).2
      (show ContDiffAt ℝ ∞ depthAtRadius s by unfold depthAtRadius; fun_prop (disch := positivity)
      ).contMDiffAt

private theorem coe_signedDepthDiffeomorph_apply (t : BoundaryPushout.signedDepth) :
    (signedDepthDiffeomorph t : ℝ) = radiusAtDepth t := (rfl)

private theorem one_le_radiusAtDepth {t : BoundaryPushout.signedDepth} (ht : 0 ≤ (t : ℝ)) :
    1 ≤ radiusAtDepth t :=
  Real.one_le_sqrt.2 (one_le_one_add_div_one_sub ht (BoundaryPushout.signedDepth_lt_one t))

private theorem radiusAtDepth_neg (t : BoundaryPushout.signedDepth) :
    radiusAtDepth (-(t : ℝ)) = (radiusAtDepth t)⁻¹ := by
  simp only [radiusAtDepth, ← Real.sqrt_inv, inv_div, sub_eq_add_neg, neg_neg]

private theorem capDepthToNeck_rescaled_radius (s : ℝ) :
    capDepthToNeck (2 * s / Real.sqrt (3 + s ^ 2) - 1) = depthAtRadius s := by
  have h : 0 < 3 + s ^ 2 := by positivity
  unfold capDepthToNeck depthAtRadius
  rw [show 1 + (2 * s / Real.sqrt (3 + s ^ 2) - 1) = 2 * s / Real.sqrt (3 + s ^ 2) by ring,
    div_pow, mul_pow, Real.sq_sqrt h.le]
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  field_simp [h.ne', show s ^ 2 + 1 ≠ 0 by positivity,
    show 4 * s ^ 2 / (3 + s ^ 2) + 2 ≠ 0 by positivity]
  ring

variable {n : ℕ} {k : ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- Reparametrize the retained collar for cap attachment so that inversion of the cap radius
reverses the signed depth of the original gluing. The original collar remains unchanged in the
boundary pushout atlas. -/
def reconstructionCollar (c : SmoothCollar n k M) : SmoothCollar n k M :=
  c.reparam capDepthDiffeomorph (IsLocalDiffeomorph.of_le capDepthDiffeomorph.isLocalDiffeomorph
    ENat.LEInfty.out)
    capDepthDiffeomorph.injective capDepthDiffeomorph_zero

/-- Reparametrization for reconstruction preserves the open image of the original collar. -/
@[simp]
theorem opensRange_reconstructionCollar (c : SmoothCollar n k M) :
    (reconstructionCollar c).opensRange = c.opensRange :=
  c.opensRange_reparam _ _ _ capDepthDiffeomorph.surjective

private theorem reconstructionCollar_apply_capDepthToNeck (c : SmoothCollar n k M)
    (x : (𝓡∂ (n + 1)).boundary M) (t : Ico (0 : ℝ) 1) :
    reconstructionCollar c (x, (homeomorphNormalIioOpens 1).symm t) =
      c (x, (homeomorphNormalIioOpens 1).symm
        ⟨capDepthToNeck t, capDepthToNeck_mem t.property⟩) := by
  rw [reconstructionCollar, SmoothCollar.reparam_apply]
  apply congrArg (fun z : normalIioOpens 1 ↦ c (x, z))
  apply normalIioOpens_ext
  simp only [val_zero_capDepthDiffeomorph, val_zero_homeomorphNormalIioOpens_symm]

/-- In half-open interval coordinates, the reconstruction collar at depth `t` is the original
collar `c` at depth `(2 * (1 + t)^2 - 2) / ((1 + t)^2 + 2)`. -/
theorem reconstructionCollar_apply (c : SmoothCollar n k M)
    (x : (𝓡∂ (n + 1)).boundary M) (t : Ico (0 : ℝ) 1) :
    reconstructionCollar c (x, (homeomorphNormalIioOpens 1).symm t) =
      c (x, (homeomorphNormalIioOpens 1).symm
        ⟨(2 * (1 + (t : ℝ)) ^ 2 - 2) / ((1 + (t : ℝ)) ^ 2 + 2),
          by exact capDepthToNeck_mem t.property⟩) := by
  simpa only [capDepthToNeck] using reconstructionCollar_apply_capDepthToNeck c x t

end RadialDepth

open CapAttachment

universe u

section Puncture
variable {n : ℕ} {k : ℕ∞ω} {V ι M : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = n + 1)] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  (p : (Σ _ : ι, ↥(sphere (0 : V) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M))
  (c : SmoothCollar n k M)

/-- A retained point misses the centre of every attached cap. -/
theorem retainedInclusion_mem_puncture (i : ι) (x : M) :
    retainedInclusion p x ∈ puncture (capBall p c i) := by
  rw [mem_puncture, capBall_zero]
  intro he
  have h := (capInclusion_mem_range_retainedInclusion_iff p i ⟨0, by simp⟩).1 ⟨x, he⟩
  simp at h

end Puncture

section AttachedCaps

variable {n : ℕ} {k : ℕ∞} {V ι M N : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Unique ι]
  [Fact (Module.finrank ℝ V = n + 1)] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

variable
  (p : (Σ _ : ι, ↥(sphere (0 : V) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M))
  (q : (Σ _ : ι, ↥(sphere (0 : V) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N))
  (c : SmoothCollar n k M) (d : SmoothCollar n k N)

local notation "capIndex" => (default : ι)
local notation "seam" => Diffeomorph.toHomeomorph (Diffeomorph.trans (Diffeomorph.symm p) q)
local notation "l" => BoundaryPushout.seamInl (n := n) M
local notation "r" => BoundaryPushout.seamInr seam
local notation "b₁" => capBall p c capIndex
local notation "b₂" => capBall q d capIndex

omit [Unique ι] in
private theorem boundaryIdentification_apply (v : Σ _ : ι, ↥(sphere (0 : V) 1)) :
    seam (p v) = q v := by
  rw [Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_apply_apply]

private def retainedPuncture (x : M) : puncture b₁ :=
  ⟨retainedInclusion p x, retainedInclusion_mem_puncture p c capIndex x⟩

private theorem coe_retainedPuncture (x : M) :
    (retainedPuncture p c x : Capped p) = retainedInclusion p x := (rfl)

private theorem continuous_retainedPuncture : Continuous (retainedPuncture p c) :=
  (isClosedEmbedding_retainedInclusion p).continuous.subtype_mk _

private theorem inl_retainedPuncture_eq_inr (v : sphere (0 : V) 1) :
    inl b₁ b₂ (retainedPuncture p c (p ⟨capIndex, v⟩).val) =
      inr b₁ b₂ (retainedPuncture q d (q ⟨capIndex, v⟩).val) := by
  apply (inl_eq_inr_iff (capBall_injective p c capIndex)).2
  refine ⟨v.val, ne_zero_of_mem_unit_sphere v, capBall_sphere p c capIndex v, ?_⟩
  rw [inversion_of_mem_sphere v.property]
  exact capBall_sphere q d capIndex v

include c d in
private theorem retainedInclusions_agree (x : (𝓡∂ (n + 1)).boundary M) :
    inl b₁ b₂ (retainedPuncture p c (l x)) = inr b₁ b₂ (retainedPuncture q d (r x)) := by
  obtain ⟨⟨j, v⟩, hx⟩ := p.surjective x
  have hj : j = capIndex := Unique.eq_default j
  subst j
  have hx' : p ⟨capIndex, v⟩ = x := hx
  rw [BoundaryPushout.seamInl_apply, BoundaryPushout.seamInr_apply, ← hx',
    boundaryIdentification_apply]
  exact inl_retainedPuncture_eq_inr p q c d v

private def originalToConnectedSum : C(BoundaryPushout seam, ConnectedSum b₁ b₂) :=
  (IsPushout.of_hasPushout l r).continuousMapDesc
    ⟨inl b₁ b₂ ∘ retainedPuncture p c, (continuous_inl b₁ b₂).comp
      (continuous_retainedPuncture p c)⟩
    ⟨inr b₁ b₂ ∘ retainedPuncture q d, (continuous_inr b₁ b₂).comp
      (continuous_retainedPuncture q d)⟩
    (retainedInclusions_agree p q c d)

private theorem originalToConnectedSum_inl (x : M) :
    originalToConnectedSum p q c d (pushout.inl l r x) = inl b₁ b₂ (retainedPuncture p c x) :=
  (IsPushout.of_hasPushout l r).continuousMapDesc_inl _ _ _ x

private theorem originalToConnectedSum_inr (y : N) :
    originalToConnectedSum p q c d (pushout.inr l r y) = inr b₁ b₂ (retainedPuncture q d y) :=
  (IsPushout.of_hasPushout l r).continuousMapDesc_inr _ _ _ y

private theorem pushout_inl_eq_inr_of_retained_eq (x : M) (y : N)
    (h : inl b₁ b₂ (retainedPuncture p c x) = inr b₁ b₂ (retainedPuncture q d y)) :
    pushout.inl l r x = pushout.inr l r y := by
  obtain ⟨v, hv, hx, hy⟩ := (inl_eq_inr_iff (capBall_injective p c capIndex)).1 h
  have hx' := hx.trans (coe_retainedPuncture p c x)
  have hy' := hy.trans (coe_retainedPuncture q d y)
  have h₁ := (capBall_mem_range_retainedInclusion_iff p c capIndex v).1 ⟨x, hx'.symm⟩
  have h₂ :=
    (capBall_mem_range_retainedInclusion_iff q d capIndex (inversion 0 1 v)).1 ⟨y, hy'.symm⟩
  have hn : ‖v‖ ≤ 1 :=
    (inv_le_norm_inversion_iff zero_lt_one hv).1 (by simpa only [inv_one] using h₂)
  let w : sphere (0 : V) 1 := ⟨v, mem_sphere_zero_iff_norm.2 (le_antisymm hn h₁)⟩
  -- Use the new sphere witness to apply the cap boundary formulas on both sides.
  change b₁ w.val = retainedInclusion p x at hx'
  change b₂ (inversion 0 1 w.val) = retainedInclusion q y at hy'
  rw [capBall_sphere] at hx'
  rw [inversion_of_mem_sphere w.property, capBall_sphere] at hy'
  have hxl := (isClosedEmbedding_retainedInclusion p).injective hx'
  have hyr := (isClosedEmbedding_retainedInclusion q).injective hy'
  rw [← hxl, ← hyr, ← boundaryIdentification_apply p q ⟨capIndex, w⟩]
  exact BoundaryPushout.inl_boundary_eq_inr seam (p ⟨capIndex, w⟩)

private theorem injective_originalToConnectedSum :
    Injective (originalToConnectedSum p q c d) := by
  intro a b hab
  have hcover := (BoundaryPushout.range_inl_union_range_inr seam).symm
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hcover ▸ mem_univ a <;>
    obtain ⟨x', rfl⟩ | ⟨y', rfl⟩ := hcover ▸ mem_univ b
  · rw [originalToConnectedSum_inl, originalToConnectedSum_inl] at hab
    have hh := inl_injective (capBall_injective q d capIndex) hab
    exact congrArg (pushout.inl l r) ((isClosedEmbedding_retainedInclusion p).injective
      (by simpa only [coe_retainedPuncture] using congrArg Subtype.val hh))
  · rw [originalToConnectedSum_inl, originalToConnectedSum_inr] at hab
    exact pushout_inl_eq_inr_of_retained_eq p q c d x y' hab
  · rw [originalToConnectedSum_inr, originalToConnectedSum_inl] at hab
    exact (pushout_inl_eq_inr_of_retained_eq p q c d x' y hab.symm).symm
  · rw [originalToConnectedSum_inr, originalToConnectedSum_inr] at hab
    have hh := inr_injective (capBall_injective p c capIndex) hab
    exact congrArg (pushout.inr l r) ((isClosedEmbedding_retainedInclusion q).injective
      (by simpa only [coe_retainedPuncture] using congrArg Subtype.val hh))

private theorem mem_range_retainedInclusion_of_notMem_image_ball {z : Capped p}
    (hz : z ∉ capBall p c capIndex '' ball 0 1) : z ∈ range (retainedInclusion p) := by
  rw [range_retainedInclusion_eq_compl_iUnion p c, mem_compl_iff]
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  rw [Unique.eq_default i] at hi
  exact hz hi

private theorem surjective_originalToConnectedSum :
    Surjective (originalToConnectedSum p q c d) := by
  intro z
  have hcover := image_inl_union_image_inr_of_injective
    (capBall_injective p c capIndex) (capBall_injective q d capIndex)
  obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hcover.symm ▸ mem_univ z
  · obtain ⟨a, ha⟩ := mem_range_retainedInclusion_of_notMem_image_ball p c hx
    exact ⟨pushout.inl l r a, (originalToConnectedSum_inl p q c d a).trans
      (congrArg (inl b₁ b₂) (Subtype.ext ((coe_retainedPuncture p c a).trans ha)))⟩
  · obtain ⟨b, hb⟩ := mem_range_retainedInclusion_of_notMem_image_ball q d hy
    exact ⟨pushout.inr l r b, (originalToConnectedSum_inr p q c d b).trans
      (congrArg (inr b₁ b₂) (Subtype.ext ((coe_retainedPuncture q d b).trans hb)))⟩

private theorem bijective_originalToConnectedSum :
    Bijective (originalToConnectedSum p q c d) :=
  ⟨injective_originalToConnectedSum p q c d, surjective_originalToConnectedSum p q c d⟩

open _root_.TauCeti.EuclideanHalfSpace

local notation "c₁" => reconstructionCollar c
local notation "c₂" => reconstructionCollar d
local notation "a₁" => capBall p c₁ capIndex
local notation "a₂" => capBall q c₂ capIndex
local notation "seamDiff" => Diffeomorph.trans (Diffeomorph.symm p) q

private theorem capBall_radiusAtDepth (v : sphere (0 : V) 1) {t : BoundaryPushout.signedDepth}
    (ht : 0 ≤ (t : ℝ)) :
    a₁ (radiusAtDepth t • v.val) = retainedInclusion p (c (p ⟨capIndex, v⟩,
      (homeomorphNormalIioOpens 1).symm ⟨t, ht, BoundaryPushout.signedDepth_lt_one t⟩)) := by
  rw [capBall_smul_eq_retainedInclusion p c₁ capIndex v (one_le_radiusAtDepth ht),
    reconstructionCollar_apply_capDepthToNeck]
  have hs : capDepthToNeck (2 * radiusAtDepth t / Real.sqrt (3 + radiusAtDepth t ^ 2) - 1) =
      (t : ℝ) :=
    (capDepthToNeck_rescaled_radius _).trans (depthAtRadius_radiusAtDepth t)
  congr 1
  apply congrArg (fun z : Ico (0 : ℝ) 1 ↦ c (p ⟨capIndex, v⟩, (homeomorphNormalIioOpens 1).symm z))
  exact Subtype.ext hs

private def collarVector :
    (sphere (0 : V) 1 × BoundaryPushout.signedDepth) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ), 𝓘(ℝ, V)⟯
      puncturedSpace V :=
  ((Diffeomorph.prodComm (𝓡 n) 𝓘(ℝ) (sphere (0 : V) 1) BoundaryPushout.signedDepth ∞).trans
      (signedDepthDiffeomorph.prodCongr (Diffeomorph.refl (𝓡 n) (sphere (0 : V) 1) ∞))).trans
    radialPolarDiffeomorph

private theorem coe_collarVector (v : sphere (0 : V) 1) (t : BoundaryPushout.signedDepth) :
    (collarVector (n := n) (v, t) : V) = radiusAtDepth t • v.val := by
  simp only [collarVector, Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_prodCongr,
    Diffeomorph.coe_prodComm, Prod.map_apply', Prod.swap, Diffeomorph.coe_refl, id_eq,
    coe_radialPolarDiffeomorph_apply, coe_signedDepthDiffeomorph_apply]

private theorem inversion_collarVector (v : sphere (0 : V) 1) (t : BoundaryPushout.signedDepth) :
    inversion (0 : V) 1 (collarVector (n := n) (v, t) : V) = radiusAtDepth (-(t : ℝ)) • v.val := by
  rw [coe_collarVector, radiusAtDepth_neg]
  rw [inversion_zero_smul, inversion_of_mem_sphere v.property]

omit [InnerProductSpace ℝ V] in
private theorem puncturedSpace_le_puncture_id : puncturedSpace V ≤ puncture (id : V → V) :=
  fun _ h ↦ mem_puncture.2 (mem_puncturedSpace.1 h)

private def capPuncture (v : puncturedSpace V) : puncture b₁ :=
  punctureMap b₁ (capBall_injective p c capIndex) (e := id) rfl
    (TopologicalSpace.Opens.inclusion puncturedSpace_le_puncture_id v)

private theorem coe_capPuncture (v : puncturedSpace V) :
    (capPuncture p c v : Capped p) = b₁ v.val := by
  rw [capPuncture, coe_punctureMap]

private theorem originalToConnectedSum_seam
    (v : sphere (0 : V) 1) (t : BoundaryPushout.signedDepth) :
    originalToConnectedSum p q c₁ c₂
      (BoundaryPushout.seamCollar c d seamDiff (p ⟨capIndex, v⟩, t)) =
      inl a₁ a₂ (capPuncture p c₁ (collarVector (n := n) (v, t))) := by
  rcases le_total 0 (t : ℝ) with ht | ht
  · rw [BoundaryPushout.seamCollar_of_nonneg c d seamDiff (p ⟨capIndex, v⟩, t) ht,
      originalToConnectedSum_inl]
    apply congrArg (inl a₁ a₂)
    apply Subtype.ext
    -- Compare the two representatives in the first capped side before taking the quotient.
    rw [coe_retainedPuncture, coe_capPuncture]
    rw [coe_collarVector, capBall_radiusAtDepth p c v ht]
  · rw [BoundaryPushout.seamCollar_of_nonpos c d seamDiff (p ⟨capIndex, v⟩, t) ht,
      originalToConnectedSum_inr]
    have hv : seamDiff (p ⟨capIndex, v⟩) = q ⟨capIndex, v⟩ := boundaryIdentification_apply p q _
    rw [show (p ⟨capIndex, v⟩, t).1 = p ⟨capIndex, v⟩ from rfl, hv]
    symm
    apply (inl_eq_inr_iff (capBall_injective p c₁ capIndex)).2
    refine ⟨(collarVector (n := n) (v, t) : V), mem_puncturedSpace.1 (collarVector (v, t)).property,
      (coe_capPuncture p c₁ _).symm, ?_⟩
    -- The right representative uses the inversion of the first cap coordinate.
    rw [coe_retainedPuncture, inversion_collarVector]
    exact capBall_radiusAtDepth q d v (t := ⟨-(t : ℝ), BoundaryPushout.neg_mem_signedDepth t⟩)
      (neg_nonneg.2 ht)

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]

local notation "ha₁" => isOpenEmbedding_capBall p c₁ capIndex
local notation "ha₂" => isOpenEmbedding_capBall q c₂ capIndex

private theorem isLocalDiffeomorph_capPuncture :
    let := CapAttachment.chartedSpace p c
    IsLocalDiffeomorph 𝓘(ℝ, V) (𝓡 (n + 1)) k (capPuncture p c) := by
  let := CapAttachment.chartedSpace p c
  dsimp only
  intro v
  exact (isLocalDiffeomorph_inclusion puncturedSpace_le_puncture_id v).comp
    (hg := isLocalDiffeomorph_punctureMap (e := id) (capBall_injective p c capIndex) rfl
      (isLocalDiffeomorph_capBall p c capIndex ENat.LEInfty.out) _)

private theorem isLocalDiffeomorph_retainedPuncture :
    let := CapAttachment.chartedSpace p c
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (((𝓡∂ (n + 1)).interior M).domRestrict (retainedPuncture p c)) := by
  let := CapAttachment.chartedSpace p c
  dsimp only
  intro x
  have h : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (Subtype.val ∘ ((𝓡∂ (n + 1)).interior M).domRestrict (retainedPuncture p c)) x := by
    simp only [Function.comp_def, Set.domRestrict_apply, coe_retainedPuncture]
    exact isLocalDiffeomorph_retainedInclusion_interior p c x
  exact h.of_comp_left (isLocalDiffeomorph_subtype_val _) <|
    ((continuous_retainedPuncture p c).comp continuous_subtypeVal).continuousAt

private theorem isLocalDiffeomorphAt_reconstruction_interior
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y]
    (f : X → Y) (source : (𝓡∂ (n + 1)).interior M → X) (target : puncture b₁ → Y)
    (h : ∀ x, f (source x) = target (retainedPuncture p c x.val))
    (htarget : let := CapAttachment.chartedSpace p c
      IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k target)
    (x : (𝓡∂ (n + 1)).interior M)
    (hsource : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) k source x) :
    IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) k f (source x) := by
  let := CapAttachment.chartedSpace p c
  have he : f ∘ source = target ∘ ((𝓡∂ (n + 1)).interior M).domRestrict (retainedPuncture p c) :=
    funext h
  have hlocal := (isLocalDiffeomorph_retainedPuncture p c x).comp (hg := htarget _)
  exact (he.symm ▸ hlocal).of_comp_right hsource

private theorem isLocalDiffeomorph_originalToConnectedSum :
    let := BoundaryPushout.chartedSpace c d seamDiff
    let := CapAttachment.chartedSpace p c₁
    let := CapAttachment.chartedSpace q c₂
    let := chartedSpace (H := EuclideanSpace ℝ (Fin (n + 1))) ha₁ ha₂
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k (originalToConnectedSum p q c₁ c₂) := by
  let := BoundaryPushout.chartedSpace c d seamDiff
  let := CapAttachment.chartedSpace p c₁
  let := CapAttachment.chartedSpace q c₂
  let := CapAttachment.isManifold p c₁
  let := CapAttachment.isManifold q c₂
  let := chartedSpace (H := EuclideanSpace ℝ (Fin (n + 1))) ha₁ ha₂
  dsimp only
  let F := originalToConnectedSum p q c₁ c₂
  have hcap₁ := isLocalDiffeomorph_capBall p c₁ capIndex ENat.LEInfty.out
  have hcap₂ := isLocalDiffeomorph_capBall q c₂ capIndex ENat.LEInfty.out
  have h₁ := isLocalDiffeomorph_inl (E := V) (I := 𝓡 (n + 1)) (M := Capped p) (N := Capped q)
    ha₁ ha₂ hcap₁ hcap₂
  have h₂ := isLocalDiffeomorph_inr (E := V) (I := 𝓡 (n + 1)) (M := Capped p) (N := Capped q)
    ha₁ ha₂ hcap₁ hcap₂
  intro z
  by_cases hz : z ∈ SmoothCollar.opensGlue c d seam
  · obtain ⟨⟨v, t⟩, rfl⟩ := BoundaryPushout.exists_seamCollar_eq c d seamDiff hz
    obtain ⟨⟨j, u⟩, hu⟩ := p.surjective v
    rw [Unique.eq_default j] at hu
    rw [← hu]
    have hsource := (isLocalDiffeomorph_boundaryCollarParam p capIndex (u, t)).comp
      (hg := BoundaryPushout.isLocalDiffeomorph_seamCollar c d seamDiff _)
    have hF : (F : BoundaryPushout seam → ConnectedSum a₁ a₂) ∘
        (BoundaryPushout.seamCollar c d seamDiff ∘ boundaryCollarParam p capIndex) =
        inl a₁ a₂ ∘ capPuncture p c₁ ∘ collarVector (n := n) := by
      funext w
      simpa only [Function.comp_apply, boundaryCollarParam_apply] using
        originalToConnectedSum_seam p q c d w.1 w.2
    have htarget := (IsLocalDiffeomorph.of_le (collarVector (n := n)).isLocalDiffeomorph
      ENat.LEInfty.out (u, t)).comp
      (hg := ((isLocalDiffeomorph_capPuncture p c₁ _).comp (hg := h₁ _)))
    have hlocal := (hF.symm ▸ htarget).of_comp_right hsource
    simpa only [F, Function.comp_apply, boundaryCollarParam_apply, Diffeomorph.coe_toEquiv]
      using hlocal
  · have hs : z ∈ (range fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl l r (x : M))ᶜ := by
      rintro ⟨x, rfl⟩
      exact hz (SmoothCollar.inl_boundary_mem_opensGlue c d seam x)
    rw [BoundaryPushout.compl_seam_eq_union_interiors] at hs
    rcases hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact isLocalDiffeomorphAt_reconstruction_interior p c₁ F _ (inl a₁ a₂)
        (fun w ↦ originalToConnectedSum_inl p q c₁ c₂ w.val) h₁ ⟨x, hx⟩
        (BoundaryPushout.isLocalDiffeomorph_inl_interior c d seamDiff ⟨x, hx⟩)
    · exact isLocalDiffeomorphAt_reconstruction_interior q c₂ F _ (inr a₁ a₂)
        (fun w ↦ originalToConnectedSum_inr p q c₁ c₂ w.val) h₂ ⟨y, hy⟩
        (BoundaryPushout.isLocalDiffeomorph_inr_interior c d seamDiff ⟨y, hy⟩)

/-- Reversing a separating cut by connected sum of the two capped sides restores the original
smooth boundary gluing (Morgan–Tian, Proposition 15.3). The source uses the boundary pushout atlas
of `c` and `d`; the capped sides use the atlases of `reconstructionCollar c` and
`reconstructionCollar d`. -/
def diffeomorphOfSingleCapAttachments :
    letI := BoundaryPushout.chartedSpace c d seamDiff
    letI := CapAttachment.chartedSpace p c₁
    letI := CapAttachment.chartedSpace q c₂
    letI := chartedSpace (H := EuclideanSpace ℝ (Fin (n + 1))) ha₁ ha₂
    BoundaryPushout seam ≃ₘ^k⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ ConnectedSum a₁ a₂ := by
  letI := BoundaryPushout.chartedSpace c d seamDiff
  letI := CapAttachment.chartedSpace p c₁
  letI := CapAttachment.chartedSpace q c₂
  letI := chartedSpace (H := EuclideanSpace ℝ (Fin (n + 1))) ha₁ ha₂
  exact (isLocalDiffeomorph_originalToConnectedSum p q c d).diffeomorphOfBijective
    (bijective_originalToConnectedSum p q c₁ c₂)

private theorem coe_diffeomorphOfSingleCapAttachments :
    ⇑(diffeomorphOfSingleCapAttachments p q c d) = ⇑(originalToConnectedSum p q c₁ c₂) := by
  let := BoundaryPushout.chartedSpace c d seamDiff
  let := CapAttachment.chartedSpace p c₁
  let := CapAttachment.chartedSpace q c₂
  let := chartedSpace (H := EuclideanSpace ℝ (Fin (n + 1))) ha₁ ha₂
  unfold diffeomorphOfSingleCapAttachments
  exact IsLocalDiffeomorph.coe_diffeomorphOfBijective ..

/-- On the first retained side, reconstruction is inclusion in the first punctured summand. -/
@[simp↓]
theorem diffeomorphOfSingleCapAttachments_apply_inl (x : M) :
    diffeomorphOfSingleCapAttachments p q c d (pushout.inl l r x) =
      inl a₁ a₂ ⟨retainedInclusion p x, retainedInclusion_mem_puncture p c₁ capIndex x⟩ := by
  rw [coe_diffeomorphOfSingleCapAttachments]
  exact originalToConnectedSum_inl p q c₁ c₂ x

/-- On the second retained side, reconstruction is inclusion in the second punctured summand. -/
@[simp↓]
theorem diffeomorphOfSingleCapAttachments_apply_inr (y : N) :
    diffeomorphOfSingleCapAttachments p q c d (pushout.inr l r y) =
      inr a₁ a₂ ⟨retainedInclusion q y, retainedInclusion_mem_puncture q c₂ capIndex y⟩ := by
  rw [coe_diffeomorphOfSingleCapAttachments]
  exact originalToConnectedSum_inr p q c₁ c₂ y

/-- On the original signed collar, the first cap represents depth `t` by radius
`√((1 + t) / (1 - t))` at every signed depth. -/
theorem diffeomorphOfSingleCapAttachments_apply_seamCollar_eq_inl
    (v : sphere (0 : V) 1) (t : BoundaryPushout.signedDepth) :
    diffeomorphOfSingleCapAttachments p q c d
      (BoundaryPushout.seamCollar c d seamDiff (p ⟨capIndex, v⟩, t)) =
        inl a₁ a₂ ⟨a₁ (Real.sqrt ((1 + (t : ℝ)) / (1 - (t : ℝ))) • v.val), by
          refine mem_puncture.2 ((capBall_injective p c₁ capIndex).ne ?_)
          exact smul_ne_zero (radiusAtDepth_pos t).ne'
            (ne_zero_of_mem_sphere one_ne_zero v)⟩ := by
  rw [coe_diffeomorphOfSingleCapAttachments, originalToConnectedSum_seam]
  apply congrArg (inl a₁ a₂)
  apply Subtype.ext
  rw [coe_capPuncture, coe_collarVector, radiusAtDepth]

/-- On the original signed collar, the second cap represents depth `t` by radius
`√((1 - t) / (1 + t))` at every signed depth. -/
theorem diffeomorphOfSingleCapAttachments_apply_seamCollar_eq_inr
    (v : sphere (0 : V) 1) (t : BoundaryPushout.signedDepth) :
    diffeomorphOfSingleCapAttachments p q c d
      (BoundaryPushout.seamCollar c d seamDiff (p ⟨capIndex, v⟩, t)) =
        inr a₁ a₂ ⟨a₂ (Real.sqrt ((1 - (t : ℝ)) / (1 + (t : ℝ))) • v.val), by
          have h := radiusAtDepth_pos ⟨-(t : ℝ), BoundaryPushout.neg_mem_signedDepth t⟩
          rw [radiusAtDepth, Subtype.coe_mk, ← sub_eq_add_neg, sub_neg_eq_add] at h
          apply mem_puncture.2 ((capBall_injective q c₂ capIndex).ne ?_)
          exact smul_ne_zero h.ne' (ne_zero_of_mem_sphere one_ne_zero v)⟩ := by
  rw [coe_diffeomorphOfSingleCapAttachments, originalToConnectedSum_seam]
  apply (inl_eq_inr_iff (capBall_injective p c₁ capIndex)).2
  let w := collarVector (n := n) (v, t)
  refine ⟨w.val, mem_puncturedSpace.1 w.property, (coe_capPuncture p c₁ w).symm, ?_⟩
  rw [inversion_collarVector, radiusAtDepth, ← sub_eq_add_neg, sub_neg_eq_add]

end AttachedCaps

end TauCeti.ConnectedSum
