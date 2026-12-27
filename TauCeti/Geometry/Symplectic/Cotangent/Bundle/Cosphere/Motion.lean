/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.PositiveIsotopy
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Line

/-!
# Positive motion on the cosphere bundle of the line

For the coorientation given by the restriction of `p dq`, positive contact velocity
forces the base point to move strictly to the right on the positive sheet and strictly
to the left on the negative sheet. The initial covector signs the base coordinate
throughout the motion since a continuous path cannot switch sheets.
-/

public section

open Bundle Manifold Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothIsotopy

open CotangentBundle

local notation "S" => cosphereBundle 𝓘(ℝ) ℝ
local notation "K" => 𝓘(ℝ, Fin (finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) - 1) → ℝ)
local notation "α" => SmoothForm.mpullback (Subtype.val : S → CotangentBundle 𝓘(ℝ) ℝ)
  (Manifold.IsSmoothEmbedding.contMDiff
    (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)))
  (liouvilleForm 𝓘(ℝ) ℝ)

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {n : ℕ∞ω} {f g : C^n⟮J, N; K, S⟯} (F : SmoothIsotopy f g)

/-- Each point stays on its initial sheet of the real cosphere bundle. -/
theorem snd_cosphereBundle_real_eq (s t : unitInterval) (x : N) :
    (F (s, x)).val.snd (1 : ℝ) = (F (t, x)).val.snd (1 : ℝ) := by
  have hc : Continuous fun r : unitInterval ↦ (F (r, x)).val.snd (1 : ℝ) := by
    simpa only [Function.comp_apply, lineDiffeomorph_apply, id_eq] using
      ((lineDiffeomorph ℝ).continuous.comp
        (F.contMDiff.continuous.comp (continuous_id.prodMk
          (continuous_const (y := x)))).subtypeVal).snd
  exact isPreconnected_univ.constant_of_mapsTo (toFinite ({1, -1} : Set ℝ)).isDiscrete
    hc.continuousOn (fun r _ ↦ mem_cosphereBundle_real_iff.mp (F (r, x)).property)
    (mem_univ s) (mem_univ t)

/-- Contact velocity is the signed time derivative of the base coordinate, including
the one-sided derivatives at the two endpoints. -/
theorem contactVelocity_cosphereBundle_real (t : unitInterval) (x : N) :
    F.contactVelocity α t x = (F (t, x)).val.snd (1 : ℝ) *
      derivWithin (fun r ↦ (F (projIcc 0 1 zero_le_one r, x)).val.proj) (Icc 0 1) t := by
  let γ := fun r : unitInterval ↦ F (r, x)
  let base := fun z : S ↦ z.val.proj
  have hp : MDifferentiableAt K 𝓘(ℝ) base (γ t) := by
    have h : ContMDiff K 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : S ↦ lineDiffeomorph ℝ z.val) :=
      (lineDiffeomorph ℝ).contMDiff.comp
        (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
    have hb : ContMDiff K 𝓘(ℝ) ∞ base := by
      simpa only [Function.comp_def, lineDiffeomorph_apply, base] using
        contDiff_fst.contMDiff.comp h
    exact hb.mdifferentiableAt (by simp)
  rw [contactVelocity_def, mpullback_liouvilleForm_cosphereBundle_real_apply]
  congr 1
  change mvfderiv K base (γ t) (mfderiv (𝓡∂ 1) K γ t 1) = _
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  have he : mfderiv (𝓡∂ 1) 𝓘(ℝ) (base ∘ γ) t 1 =
      mfderiv K 𝓘(ℝ) base (γ t) (mfderiv (𝓡∂ 1) K γ t 1) := by
    by_cases hc : MDifferentiableAt (𝓡∂ 1) K γ t
    · exact mfderiv_comp_apply t hp hc _
    -- The second coordinate is constant, so differentiability of the first would
    -- recover differentiability of the whole curve.
    have hbase : ¬ MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (base ∘ γ) t := by
      intro h
      apply hc
      rw [(isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).mdifferentiableAt_iff_comp
        (by simp)]
      have hγ : Subtype.val ∘ γ = (lineDiffeomorph ℝ).symm ∘
          (fun r ↦ (base (γ r), (γ t).val.snd (1 : ℝ))) := by
        funext r
        apply (lineDiffeomorph ℝ).injective
        refine Eq.trans ?_ ((lineDiffeomorph ℝ).apply_symm_apply
          (base (γ r), (γ t).val.snd (1 : ℝ))).symm
        change lineDiffeomorph ℝ (γ r).val = _
        rw [lineDiffeomorph_apply]
        exact Prod.ext rfl (F.snd_cosphereBundle_real_eq r t x)
      rw [hγ]
      have hd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
          (lineDiffeomorph ℝ).symm :=
        (lineDiffeomorph ℝ).symm.contMDiff.mdifferentiable (by simp)
      exact (hd _).comp t (h.prodMk_space mdifferentiableAt_const)
    rw [mfderiv_zero_of_not_mdifferentiableAt hc, mfderiv_zero_of_not_mdifferentiableAt hbase,
      zero_apply, zero_apply, map_zero]
  rw [← he, ← mfderivWithin_comp_projIcc_one, mfderivWithin_eq_fderivWithin]
  rfl

/-- A positive contact velocity at interior times makes the base coordinate strictly
increasing after multiplication by the initial sign of the covector. -/
theorem strictMono_snd_mul_proj_cosphereBundle_real (x : N)
    (h : ∀ t : unitInterval, 0 < t → t < 1 → 0 < F.contactVelocity α t x) :
    StrictMono fun t : unitInterval ↦ (F (0, x)).val.snd (1 : ℝ) * (F (t, x)).val.proj := by
  let q := fun r ↦ (F (projIcc 0 1 zero_le_one r, x)).val.proj
  have hq : Continuous q := by
    simpa only [q, Function.comp_apply, lineDiffeomorph_apply] using
      ((lineDiffeomorph ℝ).continuous.comp (F.contMDiff.continuous.comp
        ((show Continuous (projIcc (0 : ℝ) 1 zero_le_one) from continuous_projIcc).prodMk
          (continuous_const (y := x)))).subtypeVal).fst
  have hm : StrictMonoOn (fun r ↦ (F (0, x)).val.snd (1 : ℝ) * q r) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_const.mul hq).continuousOn fun r hr ↦ ?_
    have hi := mem_interior_iff_mem_nhds.mp hr
    rw [interior_Icc] at hr
    let t : unitInterval := ⟨r, Ioo_subset_Icc_self hr⟩
    have ht := h t hr.1 hr.2
    rw [F.contactVelocity_cosphereBundle_real, F.snd_cosphereBundle_real_eq t 0 x,
      derivWithin_of_mem_nhds hi] at ht
    rw [deriv_const_mul_field]
    exact ht
  intro s t hst
  simpa [q] using hm s.property t.property hst

end TauCeti.SmoothIsotopy
