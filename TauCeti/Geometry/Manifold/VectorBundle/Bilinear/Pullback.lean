/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Differentiability of the pullback of a bilinear field

Let `f : M → N` be a map between manifolds and `b'` a field of bilinear maps on the tangent spaces
of `N`. If `f` is `C²` and `b'` is differentiable at `f x`, then the field `f^* b'` on `M`,
`(v, w) ↦ b' (df v, df w)`, is differentiable at `x`. Differentiability of a bilinear field is
expressed through its pairings with differentiable vector fields.

## Main results

* `TauCeti.Manifold.mdifferentiableAt_apply₂_mfderiv`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- If a bilinear field `b'` on `N` pairs vector fields differentiable at `f x` to functions
differentiable at `f x`, then its pullback along a map `f` which is `C²` at `x` pairs vector fields
differentiable at `x` to functions differentiable at `x`. -/
theorem mdifferentiableAt_apply₂_mfderiv {f : M → N} {x : M} (hf : ContMDiffAt I J 2 f x)
    {b' : (y : N) → TangentSpace J y →L[𝕜] TangentSpace J y →L[𝕜] G}
    (hb' : ∀ ⦃σ τ : Π y : N, TangentSpace J y⦄, MDiffAt (T% σ) (f x) → MDiffAt (T% τ) (f x) →
      MDiffAt (fun y ↦ b' y (σ y) (τ y)) (f x))
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ b' (f y) (mfderiv I J f y (σ y)) (mfderiv I J f y (τ y))) x := by
  -- The differential applied to a differentiable field is the tangent map after that field.
  have hpush {ρ : Π y : M, TangentSpace I y} (hρ : MDiffAt (T% ρ) x) :
      MDifferentiableAt I (J.prod 𝓘(𝕜, F))
        (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (ρ y))) x :=
    ((hf.contMDiffAt_tangentMap (X := ⟨x, ρ x⟩) (m := 1) le_rfl).mdifferentiableAt
      one_ne_zero).comp x hρ
  exact MDifferentiableAt.clm_bundle_apply₂_trivial
    ((mdifferentiableAt_bilinearField_of_apply₂ hb').comp x (hf.mdifferentiableAt two_ne_zero))
    (hpush hσ) (hpush hτ)

end TauCeti.Manifold
