/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Complex
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The flat test for holomorphic differentials

`mpullback_complexDz_isOfType_one_zero_iff_conjWirtingerDeriv_apply_one_eq_zero` characterizes
when the pointwise pullback of `SmoothForm.complexDz` along a map between planar open sets
has type `(1,0)`: exactly when the conjugate Wirtinger coefficient vanishes.
-/

public section

open scoped Manifold Topology
open TopologicalSpace

namespace TauCeti.Complex

/-- Evaluation of the pointwise pullback of the target coordinate differential `dz`
on a tangent vector. -/
theorem mpullback_complexDz_apply_one {U V : Opens ℂ} (f : U → V) {A : ℂ → ℂ} {x : U}
    (hA : (Subtype.val ∘ f) =ᶠ[𝓝 x] (A ∘ Subtype.val))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ) SmoothForm.complexDz.val) x ![v] =
      fderiv ℝ A (x : ℂ) v := by
  simp only [mpullback_apply_one, SmoothForm.complexDz_apply,
    Manifold.mfderiv_subtype_val_apply]
  rw [← Manifold.mfderiv_subtype_val_comp_apply]
  rw [hA.mfderiv_eq, ContinuousLinearMap.comp_apply, Manifold.mfderiv_comp_subtype_val_apply,
    mfderiv_eq_fderiv]
  rfl

/-- At `x`, the pullback of the target coordinate form `dz` has type `(1,0)` for multiplication
by `I` exactly when the conjugate Wirtinger coefficient of a local ambient representative
`A` vanishes. The pointwise pullback and the Wirtinger derivative both use the zero
differential at a point of non-differentiability. -/
theorem mpullback_complexDz_isOfType_one_zero_iff_conjWirtingerDeriv_apply_one_eq_zero
    {U V : Opens ℂ} (f : U → V) {A : ℂ → ℂ} {x : U}
    (hA : (Subtype.val ∘ f) =ᶠ[𝓝 x] (A ∘ Subtype.val)) :
    (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ) SmoothForm.complexDz.val) x).IsOfType
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ U).toEndomorphism x) 1 0 ↔
      conjWirtingerDeriv A (x : ℂ) 1 = 0 := by
  have he := mpullback_complexDz_apply_one f hA
  have hcrit :
      (∀ v : ℂ, fderiv ℝ A (x : ℂ) (_root_.Complex.I • v) =
        _root_.Complex.I • fderiv ℝ A (x : ℂ) v) ↔ conjWirtingerDeriv A (x : ℂ) 1 = 0 := by
    rw [← ContinuousLinearMap.complexAntilinearPartL_eq_zero_iff,
      ← conjWirtingerDeriv_eq_zero_iff_apply_one_eq_zero]
    simp only [ContinuousLinearMap.ext_iff, zero_apply,
      conjWirtingerDeriv_apply_eq_complexAntilinearPartL]
  rw [ContinuousAlternatingMap.isOfType_one_zero_iff]
  simp only [he]
  refine Iff.trans ?_ hcrit
  have hJ (v : ℂ) := congrArg (fderiv ℝ A (x : ℂ))
    (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := U) x v)
  exact ⟨fun h v ↦ (hJ v).symm.trans (h v), fun h v ↦ (hJ v).trans (h v)⟩

end TauCeti.Complex
