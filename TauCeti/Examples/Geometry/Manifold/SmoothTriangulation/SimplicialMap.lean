/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Basic
public import TauCeti.Geometry.Manifold.SmoothTriangulation.SimplicialMap.Basic

/-!
# Degenerate simplicial maps between triangulated manifolds

Checks for the simplicial maps `κ₂ ∘ |s| ∘ κ₁⁻¹` of triangulated manifolds
(`TauCeti.simplicialManifoldMap`) when `s` identifies vertices.

* Identifying exactly one pair of vertices of a top simplex drops the rank of the derivative by one
  (`TauCeti.SimplicialMapChecks.finrank_range_mfderivWithin_add_one`). For a triangle the rank is
  then `1`, and it is `0` if all three vertices are sent to one vertex.
* A simplicial map sending all vertices to one vertex induces a constant map. For oriented
  Riemannian manifolds of positive dimension it is `1`-quasiregular although it is degenerate
  (`TauCeti.SimplicialMapChecks.isKQuasiregularMap_one`): its derivative vanishes, so its norm and
  Jacobian do.
-/

public section

open Set Module MeasureTheory AbstractSimplicialComplex TauCeti.SetLike Bundle
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped Manifold

namespace TauCeti.SimplicialMapChecks

variable {α β : Type*} [DecidableEq β]
  {K₁ : AbstractSimplicialComplex α} {K₂ : AbstractSimplicialComplex β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n m : WithTop ℕ∞}
  {κ₁ : Realization K₁ ≃ₜ M} {κ₂ : Realization K₂ ≃ₜ N}
  {s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}

/-- A simplicial map identifying exactly one pair of vertices of a top simplex `σ`, so that the
image of `σ` has one vertex less, has derivative of rank `dim M - 1` at every point of `κ₁(σ)`. -/
theorem finrank_range_mfderivWithin_add_one (h₁ : IsSmoothTriangulation I n κ₁)
    (h₂ : IsSmoothTriangulation J m κ₂) (σ : Face K₁) (hcard : σ.val.card = finrank ℝ E + 1)
    (hs : (σ.val.image s).card + 1 = σ.val.card) {y : M}
    (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    finrank ℝ (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
      (κ₁ '' range (faceInclusion K₁ σ)) y).range + 1 = finrank ℝ E := by
  have hpos : 0 < (σ.val.image s).card :=
    Finset.card_pos.2 ((Finset.card_pos.1 (by omega)).image s)
  rw [h₁.finrank_range_mfderivWithin_simplicialManifoldMap h₂ σ hcard hy]
  omega

/-- On a triangle, identifying exactly two vertices gives a derivative of rank `1`. -/
theorem finrank_range_mfderivWithin_eq_one (h₁ : IsSmoothTriangulation I n κ₁)
    (h₂ : IsSmoothTriangulation J m κ₂) (hE : finrank ℝ E = 2) (σ : Face K₁)
    (hcard : σ.val.card = 3) (hs : (σ.val.image s).card = 2) {y : M}
    (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    finrank ℝ (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
      (κ₁ '' range (faceInclusion K₁ σ)) y).range = 1 := by
  rw [h₁.finrank_range_mfderivWithin_simplicialManifoldMap h₂ σ (by omega) hy, hs]

/-- Sending all vertices of a top simplex to one vertex gives a derivative of rank `0`. -/
theorem finrank_range_mfderivWithin_eq_zero (h₁ : IsSmoothTriangulation I n κ₁)
    (h₂ : IsSmoothTriangulation J m κ₂) (σ : Face K₁) (hcard : σ.val.card = finrank ℝ E + 1)
    (hs : (σ.val.image s).card = 1) {y : M} (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    finrank ℝ (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
      (κ₁ '' range (faceInclusion K₁ σ)) y).range = 0 := by
  rw [h₁.finrank_range_mfderivWithin_simplicialManifoldMap h₂ σ hcard hy, hs]

omit [FiniteDimensional ℝ E] in
/-- A simplicial map sending every vertex to one vertex has vanishing derivative everywhere. -/
theorem mfderiv_simplicialManifoldMap_eq_zero {b : β} (hs : ∀ a, s a = b) (y : M) :
    mfderiv I J (simplicialManifoldMap κ₁ κ₂ s) y = 0 := by
  rw [simplicialManifoldMap_eq_const hs]
  exact mfderiv_const

/-- **A constant simplicial map is `1`-quasiregular.** A simplicial map sending every vertex to one
vertex, between triangulated oriented Riemannian manifolds of positive dimension, is
`1`-quasiregular, although it is degenerate. -/
theorem isKQuasiregularMap_one [FiniteDimensional ℝ E'] [IsManifold I 1 M]
    [IsManifold J 1 N]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {n : ℕ} [NeZero n]
    {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
    {b : β} (hs : ∀ a, s a = b) :
    IsKQuasiregularMap oM oN 1 (simplicialManifoldMap κ₁ κ₂ s) := by
  rw [simplicialManifoldMap_eq_const hs]
  exact (isKQuasiregularMap_const_iff _).2 le_rfl

end TauCeti.SimplicialMapChecks
