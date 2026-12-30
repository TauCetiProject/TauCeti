/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Derivatives on disjoint unions of manifolds

The derivative of each component inclusion is the identity on the model space.
The chain rule then computes derivatives of maps out of a disjoint union componentwise.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {ι : Type*} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]

/-- The derivative of a component inclusion into a disjoint union is the identity on the model
space. -/
@[simp, mfld_simps]
theorem mfderiv_sigmaMk {i : ι} (x : M i) :
    mfderiv I I (Sigma.mk i : M i → Σ j, M j) x =
      ContinuousLinearMap.id 𝕜 (TangentSpace I x) := by
  have hchart : writtenInExtChartAt I I x (Sigma.mk i : M i → Σ j, M j) =
      writtenInExtChartAt I I x (id : M i → M i) :=
    funext fun _ ↦ extChartAt_sigmaMk_apply
  rw [((contMDiff_sigmaMk (I := I) (n := 1) i x).mdifferentiableAt one_ne_zero).mfderiv_abuse,
    hchart, ← mdifferentiableAt_id.mfderiv_abuse, mfderiv_id]

/-- Restricting a differentiable map on a disjoint union to one component computes its
derivative at the corresponding point of the disjoint union. -/
theorem mfderiv_comp_sigmaMk_apply {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
    {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {g : (Σ i, M i) → N} {i : ι} {x : M i}
    (hg : MDifferentiableAt I J g ⟨i, x⟩) (v : TangentSpace I x) :
    mfderiv I J (g ∘ Sigma.mk i) x v = mfderiv I J g ⟨i, x⟩ v := by
  rw [mfderiv_comp x hg ((contMDiff_sigmaMk (I := I) (n := 1) i x).mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, mfderiv_sigmaMk]
  -- The two tangent fibers reduce to the same model space, and `id` evaluates to `v` there.
  rfl

end TauCeti
