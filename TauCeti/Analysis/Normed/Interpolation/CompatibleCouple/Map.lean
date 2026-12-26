/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple

/-!
# Maps of compatible intersections

Compatible bounded endpoint maps act on the intersection by applying each endpoint map to
its coordinate. This gives the intersection-valued action used to transport integral
representations in real interpolation.

Endpoint maps `T₀`, `T₁` that are both restrictions of one linear map `L` of the ambient spaces are
compatible (`TauCeti.CompatibleCouple.fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq`), and the
map of sum spaces they induce lies over `L`
(`TauCeti.CompatibleCouple.sumSpaceEmbed_sumLift_of_embed_eq`).
-/

public noncomputable section

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V Y₀ Y₁ W : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {D : CompatibleCouple 𝕜 Y₀ Y₁ W}

/-- Compatible endpoint maps induce a continuous linear map of intersections. Compatibility
is expressed in the sum space, as for the induced map of sum spaces. -/
def interMap (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x))) :
    C.inter →L[𝕜] D.inter :=
  ((T₀.comp C.interFst).prod (T₁.comp C.interSnd)).codRestrict D.inter fun x =>
    D.mem_inter_iff.2 (by
      simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum] using
        congrArg D.sumSpaceEmbed (h x))

@[simp]
theorem coe_interMap_fst (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
    (x : C.inter) : (C.interMap T₀ T₁ h x).val.1 = T₀ x.val.1 := by
  simp [interMap]

@[simp]
theorem coe_interMap_snd (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
    (x : C.inter) : (C.interMap T₀ T₁ h x).val.2 = T₁ x.val.2 := by
  simp [interMap]

variable {C} in
/-- If `T₀` and `T₁` are both restrictions of one linear map `L` of the ambient spaces, they agree
on the intersection, as the induced maps of intersections and of sum spaces require. -/
theorem fstToSum_interFst_eq_sndToSum_interSnd_of_embed_eq (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
    (L : V →ₗ[𝕜] W) (h₀ : ∀ x, D.embed₀ (T₀ x) = L (C.embed₀ x))
    (h₁ : ∀ x, D.embed₁ (T₁ x) = L (C.embed₁ x)) (x : C.inter) :
    D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)) := by
  rw [fstToSum_eq_sndToSum_iff, h₀, h₁, C.embed₀_interFst]

variable [ContinuousAdd V]

variable {C} in
/-- If `T₀` and `T₁` are both restrictions of one linear map `L` of the ambient spaces, the
induced map `x₀ + x₁ ↦ T₀ x₀ + T₁ x₁` of sum spaces lies over `L`. -/
theorem sumSpaceEmbed_sumLift_of_embed_eq (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁) (L : V →ₗ[𝕜] W)
    (h₀ : ∀ x, D.embed₀ (T₀ x) = L (C.embed₀ x)) (h₁ : ∀ x, D.embed₁ (T₁ x) = L (C.embed₁ x))
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
    (w : C.SumSpace) :
    D.sumSpaceEmbed (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h w) =
      L (C.sumSpaceEmbed w) := by
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq w
  rw [map_add, C.sumLift_fstToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h,
    C.sumLift_sndToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h, map_add, map_add, map_add]
  simp [h₀, h₁]

/-- The intersection map intertwines the first intersection-to-sum inclusion with the sum map. -/
theorem sumLift_fstToSum_interFst_interMap (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
    (x : C.inter) :
    C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (C.fstToSum (C.interFst x)) =
      D.fstToSum (D.interFst (C.interMap T₀ T₁ h x)) := by
  simpa only [interFst_apply, coe_interMap_fst, ContinuousLinearMap.comp_apply] using
    C.sumLift_fstToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (C.interFst x)

/-- The intersection map intertwines the second intersection-to-sum inclusion with the sum map. -/
theorem sumLift_sndToSum_interSnd_interMap (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
    (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
    (x : C.inter) :
    C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (C.sndToSum (C.interSnd x)) =
      D.sndToSum (D.interSnd (C.interMap T₀ T₁ h x)) := by
  simpa only [interSnd_apply, coe_interMap_snd, ContinuousLinearMap.comp_apply] using
    C.sumLift_sndToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (C.interSnd x)

end TauCeti.CompatibleCouple
