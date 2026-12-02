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
# The holomorphic differential test in planar coordinates

For a map `f` between planar open sets with local ambient representative `A` at `x`,
`mpullback_mpullback_subtype_val_complexDz_apply_one_eq_fderiv` identifies the pointwise
pullback of `SmoothForm.complexDz` evaluated on a tangent vector with the real derivative
`fderiv ℝ A x` applied to that vector.

The criterion `
isOfType_one_zero_mpullback_mpullback_subtype_val_complexDz_iff_conjWirtingerDeriv_apply_one_eq_zero
` tests complex-linearity of the same differential: the pullback has type `(1,0)` exactly when
the conjugate Wirtinger coefficient of `A` at `x` vanishes. At a real-differentiability
point this gives a test for complex differentiability.
-/

public section

open scoped Manifold Topology
open TopologicalSpace

namespace TauCeti.Complex

/-- For a map between planar open sets, the pointwise pullback of the restricted coordinate
form `SmoothForm.complexDz` evaluates on a tangent vector as the real derivative of a local
ambient representative `A`. -/
theorem mpullback_mpullback_subtype_val_complexDz_apply_one_eq_fderiv
    {U V : Opens ℂ} (f : U → V) {A : ℂ → ℂ} {x : U}
    (hA : (Subtype.val ∘ f) =ᶠ[𝓝 x] (A ∘ Subtype.val))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ) SmoothForm.complexDz.val) x ![v] =
      fderiv ℝ A (x : ℂ) v := by
  simp only [mpullback_apply_one, SmoothForm.complexDz_apply, Manifold.mfderiv_subtype_val_apply]
  rw [← Manifold.mfderiv_subtype_val_comp_apply, hA.mfderiv_eq, ContinuousLinearMap.comp_apply,
    Manifold.mfderiv_comp_subtype_val_apply, Matrix.cons_val_zero]
  calc
    _ = NormedSpace.fromTangentSpace (𝕜 := ℝ) (A (x : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A (x : ℂ) v) :=
      (apply_eq_of_tangentSpaceCast (fun z w ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) z w)
        hA.eq_of_nhds.symm (heq_tangentSpaceCast hA.eq_of_nhds.symm _).eq).symm
    _ = mvfderiv 𝓘(ℝ, ℂ) A (x : ℂ) v :=
      (NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (A (x : ℂ)) _).trans
        (mvfderiv_apply_eq_mfderiv_apply A (x : ℂ) v).symm
    _ = _ := mvfderiv_eq_fderiv_apply A (x : ℂ) v

/-- At `x`, the pullback of the target coordinate form `dz` has type `(1,0)` for multiplication
by `I` exactly when the conjugate Wirtinger coefficient of a local ambient representative
`A` vanishes. The pointwise pullback and the Wirtinger derivative both use the zero
differential at a point of non-differentiability. -/
theorem
isOfType_one_zero_mpullback_mpullback_subtype_val_complexDz_iff_conjWirtingerDeriv_apply_one_eq_zero
    {U V : Opens ℂ} (f : U → V) {A : ℂ → ℂ} {x : U}
    (hA : (Subtype.val ∘ f) =ᶠ[𝓝 x] (A ∘ Subtype.val)) :
    (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f
      (mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : V → ℂ) SmoothForm.complexDz.val) x).IsOfType
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ U).toEndomorphism x) 1 0 ↔
      conjWirtingerDeriv A (x : ℂ) 1 = 0 := by
  have he := mpullback_mpullback_subtype_val_complexDz_apply_one_eq_fderiv f hA
  have hcrit :
      (∀ v : TangentSpace 𝓘(ℝ, ℂ) x, fderiv ℝ A (x : ℂ)
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ U).toEndomorphism x v) =
        _root_.Complex.I • fderiv ℝ A (x : ℂ) v) ↔ conjWirtingerDeriv A (x : ℂ) 1 = 0 := by
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
    -- The model tangent space at `x` is definitionally `ℂ`.
    change (∀ v : ℂ, fderiv ℝ A (x : ℂ) ((_root_.Complex.I • ContinuousLinearMap.id ℝ ℂ) v) =
      _root_.Complex.I • fderiv ℝ A (x : ℂ) v) ↔ _
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    rw [← ContinuousLinearMap.complexAntilinearPartL_eq_zero_iff,
      ← conjWirtingerDeriv_eq_zero_iff_apply_one_eq_zero]
    simp only [ContinuousLinearMap.ext_iff, zero_apply,
      conjWirtingerDeriv_apply_eq_complexAntilinearPartL]
  simpa only [ContinuousAlternatingMap.isOfType_one_zero_iff, he] using hcrit

end TauCeti.Complex
