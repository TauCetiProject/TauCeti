/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Legendrian.PositiveIsotopy
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Line
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Positive motion in the cosphere bundle of the line

For the contact form `p dq`, positivity along a trajectory makes its base coordinate
strictly increasing on the positive sheet and strictly decreasing on the negative sheet.
In particular the two ends of a cotangent fibre move apart under a positive Legendrian
isotopy. We use the signed base coordinate to state both conclusions at once.
-/

public section

open Manifold Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothIsotopy

open CotangentBundle

local notation "S" => cosphereBundle 𝓘(ℝ) ℝ
local notation "K" => 𝓘(ℝ, Fin (finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) - 1) → ℝ)

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {n : ℕ∞ω} {f g : C^n⟮J, N; K, S⟯} {F : SmoothIsotopy f g}

/-- In the unit cosphere bundle of the line, positive contact velocity at interior times
implies strict motion to the right on the positive sheet and to the left on the negative
sheet, even when comparing endpoints. Apply this to each point
of a positive Legendrian isotopy using `IsPositiveLegendrian.contactVelocity_pos`. -/
theorem strictMono_signedProj_of_contactVelocity_pos (x : N)
    (h : ∀ t : unitInterval, 0 < t → t < 1 → 0 < F.contactVelocity
      (SmoothForm.mpullback (Subtype.val : S → CotangentBundle 𝓘(ℝ) ℝ)
        (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
        (liouvilleForm 𝓘(ℝ) ℝ)) t x) :
    StrictMono fun t : unitInterval ↦ (F (0, x)).val.snd (1 : ℝ) * (F (t, x)).val.proj := by
  let γ := fun t : unitInterval ↦ F (t, x)
  let q := fun z : S ↦ z.val.proj
  let p := fun t ↦ (γ t).val.snd (1 : ℝ)
  have hc : Continuous γ := F.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous p := by
    simpa only [Function.comp_apply, lineDiffeomorph_apply, p] using
      ((lineDiffeomorph ℝ).continuous.comp (continuous_subtypeVal.comp hc)).snd
  have hconst (t) : p t = p 0 :=
    isPreconnected_univ.constant_of_mapsTo (T := ({1, -1} : Set ℝ))
      (finite_singleton _ |>.insert _).isDiscrete hp.continuousOn
      (fun s _ ↦ mem_cosphereBundle_real_iff.mp (γ s).property) (mem_univ t) (mem_univ 0)
  have hq : ContMDiff K 𝓘(ℝ) ∞ q :=
    (Bundle.contMDiff_proj (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)).comp
      (isSmoothEmbedding_coe_cosphereBundle (I := 𝓘(ℝ)) (M := ℝ)).contMDiff
  let Q := (q ∘ γ) ∘ projIcc 0 1 zero_le_one
  have hd (t : unitInterval) (ht₀ : 0 < t) (ht₁ : t < 1) : 0 < p 0 * derivWithin Q (Icc 0 1) t := by
    have ht := h t ht₀ ht₁
    rw [contactVelocity_def, mpullback_liouvilleForm_cosphereBundle_real_apply,
      Matrix.cons_val_zero] at ht
    -- Fold the trajectory γ, base projection q and covector coordinate p.
    change 0 < p t * mvfderiv K q (γ t) (mfderiv (𝓡∂ 1) K γ t 1) at ht
    have hγ : MDifferentiableAt (𝓡∂ 1) K γ t := by
      by_contra hn
      simp [mfderiv_zero_of_not_mdifferentiableAt hn] at ht
    rw [hconst, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply] at ht
    rw [← mfderiv_comp_apply t (hq.mdifferentiableAt (by simp)) hγ,
      ← mfderivWithin_comp_projIcc_one, mfderivWithin_eq_fderivWithin] at ht
    rw [← fderivWithin_derivWithin]
    -- On the real line both tangent space identifications act by the identity.
    exact ht
  have hm : StrictMonoOn (fun r ↦ p 0 * Q r) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_const.mul
      ((hq.continuous.comp hc).comp continuous_projIcc)).continuousOn ?_
    intro r hr
    rw [deriv_const_mul_field, ← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)]
    rw [interior_Icc] at hr
    exact hd ⟨r, Ioo_subset_Icc_self hr⟩ hr.1 hr.2
  intro s t hst
  simpa only [Q, Function.comp_apply, projIcc_val] using hm s.property t.property hst

end TauCeti.SmoothIsotopy
