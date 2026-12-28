/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section

/-!
# Differentiability of a bilinear field from its pairings

A field of continuous bilinear maps on a vector bundle with finite-dimensional model fibre is
differentiable at a point, as a section of the bundle of bilinear maps, when it pairs sections
differentiable there to functions differentiable there. This is
`TauCeti.Manifold.mdifferentiableAt_bilinearField_of_apply₂`, the analogue for differentiability of
`TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂` and a converse of
`MDifferentiableAt.clm_bundle_apply₂_trivial`.
-/

public section

open Bundle FiberBundle
open scoped Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A field `β` of bilinear maps on a bundle with finite-dimensional model fibre is differentiable
at `x` when it pairs any two sections differentiable at `x` to a function differentiable at `x`. -/
theorem mdifferentiableAt_bilinearField_of_apply₂
    {β : ∀ x, V x →L[𝕜] V x →L[𝕜] G} {x : B}
    (hβ : ∀ ⦃U W : Π y, V y⦄, MDiffAt (T% U) x → MDiffAt (T% W) x →
      MDiffAt (fun y ↦ β y (U y) (W y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] G)
      (E := fun z ↦ V z →L[𝕜] V z →L[𝕜] G) y (β y)) x := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V x
  -- The inverse trivialization applied to a fixed model vector is differentiable at `x`.
  have hsec (c : F) : MDiffAt (T% (fun y ↦ e.symm y c)) x := by
    rw [mdifferentiableAt_section_iff]
    refine (mdifferentiableAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact congr(Prod.snd $(e.apply_mk_symm hy c))
  rw [mdifferentiableAt_hom_bundle]
  refine ⟨mdifferentiableAt_id, ?_⟩
  have key (u w : F) : MDiffAt (fun y ↦ ContinuousLinearMap.inCoordinates F V (F →L[𝕜] G)
      (fun z ↦ V z →L[𝕜] G) x y x y (β y) u w) x := by
    refine (hβ (hsec u) (hsec w)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    rw [inCoordinates_apply_eq₂ (F₃ := G) (E₃ := fun _ : B ↦ G) hy hy (by simp)]
    simp [e]
  -- Continuity and differentiability in the chart may be tested on pairs of model vectors.
  rw [mdifferentiableAt_iff]
  exact ⟨continuousAt_clm_apply.2 fun u ↦ continuousAt_clm_apply.2 fun w ↦ (key u w).continuousAt,
    differentiableWithinAt_clm_apply₂.2 fun u w ↦ ((mdifferentiableAt_iff _ _).1 (key u w)).2⟩

end TauCeti.Manifold
