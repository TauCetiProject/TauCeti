/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.InvarianceOfDomain
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Real

/-!
# Topological invariance of the boundary under homeomorphisms

`Homeomorph.image_boundary` states that a homeomorphism between spaces charted on models with
corners carries the boundary onto the boundary when the source model is finite-dimensional.
`Homeomorph.boundaryCongr` gives the resulting homeomorphism of the boundary subtypes. These
results apply to topological and piecewise linear (PL) manifolds with boundary using their
charted-space structures and the homeomorphism.

`ModelWithCorners.boundary_eq_boundary` specializes this to two models on the same topological
space, using the identity homeomorphism.
-/

open Set Module

public section

namespace Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- A homeomorphism between charted spaces modelled with corners maps the boundary onto the
boundary when the source model is finite-dimensional. -/
theorem image_boundary (e : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') :
    e '' I.boundary M = I'.boundary N := by
  by_cases h𝕜 : IsRCLikeNormedField 𝕜
  · let _ := IsRCLikeNormedField.rclike 𝕜
    let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    let _ : NormedSpace ℝ E' := NormedSpace.restrictScalars ℝ 𝕜 E'
    have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
    have _ : IsScalarTower ℝ 𝕜 E' := .restrictScalars ℝ 𝕜 E'
    have _ : FiniteDimensional ℝ E := .trans ℝ 𝕜 E
    have hM : LocallyCompactSpace M :=
      Manifold.locallyCompact_of_finiteDimensional (M := M) I.toRealModel
    have _ : LocallyCompactSpace N := e.locallyCompactSpace_iff.mp hM
    rw [e.image_eq_preimage_symm]
    refine Set.ext fun y ↦ ?_
    have : Nonempty N := ⟨y⟩
    have _ : FiniteDimensional 𝕜 E' := FiniteDimensional.of_locallyCompact_manifold N I'
    have _ : FiniteDimensional ℝ E' := .trans ℝ 𝕜 E'
    have hdim := e.symm.finrank_eq_of_chartedSpace I'.toRealModel I.toRealModel
    rw [← Module.finrank_mul_finrank ℝ 𝕜 E', ← Module.finrank_mul_finrank ℝ 𝕜 E] at hdim
    have hfinrank : finrank 𝕜 E' = finrank 𝕜 E :=
      Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℝ) (M := 𝕜)) hdim
    have hy : y ∈ e.symm.toOpenPartialHomeomorph.source := by
      simp only [toOpenPartialHomeomorph_source, mem_univ]
    simpa only [mem_preimage, ModelWithCorners.boundary, mem_ofPred_eq,
      toOpenPartialHomeomorph_apply] using
      (e.symm.toOpenPartialHomeomorph.isBoundaryPoint_iff I' I hfinrank hy).symm
  · have : I.Boundaryless := ⟨I.range_eq_univ_of_not_isRCLikeNormedField h𝕜⟩
    have : I'.Boundaryless := ⟨I'.range_eq_univ_of_not_isRCLikeNormedField h𝕜⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := I),
      ModelWithCorners.Boundaryless.boundary_eq_empty (I := I'), Set.image_empty]

/-- A homeomorphism between charted spaces modelled with corners restricts to a homeomorphism of
their boundaries when the source model is finite-dimensional. -/
def boundaryCongr (e : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') :
    I.boundary M ≃ₜ I'.boundary N :=
  e.sets ((e.toEquiv.eq_preimage_iff_image_eq _ _).mpr (e.image_boundary I I'))

/-- The boundary homeomorphism acts by the original homeomorphism on the underlying point. -/
@[simp]
theorem coe_boundaryCongr_apply (e : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H)
    (I' : ModelWithCorners 𝕜 E' H') (x : I.boundary M) :
    (e.boundaryCongr I I' x : N) = e x :=
  (rfl)

end Homeomorph

namespace ModelWithCorners

/-- Two models with corners for the same topological space give equal boundaries when the first
model is finite-dimensional. -/
theorem boundary_eq_boundary {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H E' H' M : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [ChartedSpace H' M]
    (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H') :
    I.boundary M = I'.boundary M := by
  simpa only [Homeomorph.refl_apply, Set.image_id] using (Homeomorph.refl M).image_boundary I I'

end ModelWithCorners
