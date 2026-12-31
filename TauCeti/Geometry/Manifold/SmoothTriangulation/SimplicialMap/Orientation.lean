/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.SmoothTriangulation.SimplicialMap.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Manifold
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.OpenSimplex.Closure
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.SmoothTriangulation.TopSimplex

/-!
# Orientation-preserving simplicial maps between triangulated manifolds

Let `κ₁` and `κ₂` be triangulations of oriented manifolds `M` and `N` of the same dimension and `s`
a simplicial map of the triangulating complexes. The simplicial map of manifolds
`p = κ₂ ∘ |s| ∘ κ₁⁻¹` is orientation preserving when it is orientation preserving at every point of
every open top simplex (`TauCeti.IsOrientationPreservingSimplicialMap`). At the other points `p`
need not be differentiable.

If the triangulations are smooth and `p` is orientation preserving, then `s` is non-degenerate: the
derivative of `p` is invertible at the points of the open top simplices, so `s` is injective on the
vertices of every top simplex, and every simplex is a face of a top simplex. If the triangulations
are `C¹`, then on every closed top simplex `κ₁(σ)` the derivative of `p` within `κ₁(σ)` preserves
the orientations at every point, boundary points included: it varies continuously, is invertible,
and preserves the orientations on the dense open simplex. For Riemannian metrics on `M` and `N` this
says that the Jacobian of `p` is positive on the whole of `κ₁(σ)`.

Composites of non-degenerate orientation-preserving simplicial maps are again such maps, and so is
the identity. These two facts hold without regularity of the triangulations.

## Main definitions

* `TauCeti.IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s`: the map `κ₂ ∘ |s| ∘ κ₁⁻¹` preserves
  the orientations at every point of every open top simplex.

## Main results

* `TauCeti.IsOrientationPreservingSimplicialMap.isNondegenerate`: an orientation-preserving
  simplicial map of smoothly triangulated manifolds is non-degenerate.
* `TauCeti.IsOrientationPreservingSimplicialMap.exists_map_orientationAt_eq`: the derivative
  within a closed top simplex preserves the orientations at every point of it.
* `TauCeti.IsOrientationPreservingSimplicialMap.orientedJacobian_mfderivWithin_pos`: the Jacobian is
  positive on every closed top simplex.
* `TauCeti.IsOrientationPreservingSimplicialMap.comp`,
  `TauCeti.isOrientationPreservingSimplicialMap_id`: composites and identities.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, Proposition B.1.
-/

public section

open Set Function Module AbstractSimplicialComplex TauCeti.SetLike Bundle
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.Manifold.Orientation
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {K₁ : AbstractSimplicialComplex α} {K₂ : AbstractSimplicialComplex β}
  {K₃ : AbstractSimplicialComplex γ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold J' 1 P]
  {ι : Type*} [Fintype ι]
  {oM : Manifold.Orientation I M ι} {oN : Manifold.Orientation J N ι}
  {oP : Manifold.Orientation J' P ι}
  {κ₁ : Realization K₁ ≃ₜ M} {κ₂ : Realization K₂ ≃ₜ N} {κ₃ : Realization K₃ ≃ₜ P}
  {s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex}

/-- The simplicial map `κ₂ ∘ |s| ∘ κ₁⁻¹` of triangulated oriented manifolds is **orientation
preserving** when it preserves the orientations at every point of the open simplex of every simplex
with `dim M + 1` vertices. -/
def IsOrientationPreservingSimplicialMap (oM : Manifold.Orientation I M ι)
    (oN : Manifold.Orientation J N ι) (κ₁ : Realization K₁ ≃ₜ M) (κ₂ : Realization K₂ ≃ₜ N)
    (s : SimplicialMap K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex) :
    Prop :=
  ∀ x : Realization K₁, x.val.support.card = finrank ℝ E + 1 →
    IsOrientationPreservingAt oM oN (simplicialManifoldMap κ₁ κ₂ s) (κ₁ x)

/-- Unfold `TauCeti.IsOrientationPreservingSimplicialMap`: for every simplex `σ` with `dim M + 1`
vertices, the map preserves the orientations on the open simplex `κ₁(σ°)`. -/
theorem isOrientationPreservingSimplicialMap_iff :
    IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s ↔
      ∀ σ : Face K₁, σ.val.card = finrank ℝ E + 1 →
        ∀ y ∈ κ₁ '' {x : Realization K₁ | x.val.support = σ.val},
          IsOrientationPreservingAt oM oN (simplicialManifoldMap κ₁ κ₂ s) y := by
  refine ⟨?_, fun h x hx ↦ h ⟨x.val.support, support_mem K₁ x⟩ hx _ ⟨x, rfl, rfl⟩⟩
  rintro h σ hcard _ ⟨x, hx, rfl⟩
  exact h x (hx ▸ hcard)

/-- The identity is an orientation-preserving simplicial map. -/
theorem isOrientationPreservingSimplicialMap_id [DecidableEq α]
    (oM : Manifold.Orientation I M ι) (κ₁ : Realization K₁ ≃ₜ M) :
    IsOrientationPreservingSimplicialMap oM oM κ₁ κ₁
      (.id K₁.toPreAbstractSimplicialComplex) := fun x _ ↦ by
  rw [simplicialManifoldMap_id, ContinuousMap.coe_id]
  exact isOrientationPreservingAt_id oM _

namespace IsOrientationPreservingSimplicialMap

/-- A composite of orientation-preserving simplicial maps of triangulated manifolds is orientation
preserving, if the map applied first is non-degenerate, so that it maps open top simplices into open
top simplices. The composite is non-degenerate if both maps are, by
`PreAbstractSimplicialComplex.SimplicialMap.IsNondegenerate.comp`. -/
theorem comp {t : SimplicialMap K₂.toPreAbstractSimplicialComplex K₃.toPreAbstractSimplicialComplex}
    (ht : IsOrientationPreservingSimplicialMap oN oP κ₂ κ₃ t)
    (hs : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s) (hnd : s.IsNondegenerate) :
    IsOrientationPreservingSimplicialMap oM oP κ₁ κ₃ (t.comp s) := fun x hx ↦ by
  have hcard : (s.realizationMap x).val.support.card = finrank ℝ E' + 1 := by
    rw [PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      hnd.card_image (support_mem K₁ x), hx, ← oM.card_eq, oN.card_eq]
  rw [simplicialManifoldMap_comp κ₁ κ₂ κ₃, ContinuousMap.coe_comp]
  refine IsOrientationPreservingAt.comp (o' := oN) ?_ (hs x hx)
  rw [simplicialManifoldMap_apply_apply]
  exact ht _ hcard

/-- An orientation-preserving simplicial map of smoothly triangulated manifolds is injective on the
vertices of every top simplex, since its derivative is invertible on the open simplex. -/
theorem injOn (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s) {n m : WithTop ℕ∞}
    (h₁ : IsSmoothTriangulation I n κ₁) (h₂ : IsSmoothTriangulation J m κ₂) (σ : Face K₁)
    (hcard : σ.val.card = finrank ℝ E + 1) : InjOn s (σ.val : Set α) := by
  obtain ⟨x, hx⟩ := exists_support_eq σ.property
  have hy : κ₁ x ∈ κ₁ '' {x : Realization K₁ | x.val.support = σ.val} := mem_image_of_mem κ₁ hx
  have hnhds := image_range_faceInclusion_mem_nhds I κ₁ σ hcard hy
  obtain ⟨D, hD, -⟩ := (isOrientationPreservingAt_iff _ _ _ _).1
    (isOrientationPreservingSimplicialMap_iff.1 h σ hcard _ hy)
  refine (h₁.isInvertible_mfderivWithin_simplicialManifoldMap_iff h₂
    (oM.card_eq.symm.trans oN.card_eq) σ hcard (mem_of_mem_nhds hnhds)).1 ⟨D, ?_⟩
  rw [hD, mfderivWithin_of_mem_nhds hnhds]

/-- **Orientation-preserving simplicial maps are non-degenerate.** For smooth triangulations `κ₁`
and `κ₂`, of any class, a simplicial map `s` with `κ₂ ∘ |s| ∘ κ₁⁻¹` orientation preserving is
injective on the vertices of every simplex. -/
theorem isNondegenerate (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s) {n m : WithTop ℕ∞}
    (h₁ : IsSmoothTriangulation I n κ₁) (h₂ : IsSmoothTriangulation J m κ₂) :
    s.IsNondegenerate := by
  refine SimplicialMap.isNondegenerate_iff.2 fun σ hσ ↦ ?_
  let := κ₁.symm.chartedSpace (H := H)
  obtain ⟨τ, hτ, hστ, hcard⟩ := (isPure_of_chartedSpace I).exists_coface hσ
  exact (h.injOn h₁ h₂ ⟨τ, hτ⟩ hcard).mono (Finset.coe_subset.2 hστ)

/-- **An orientation-preserving simplicial map preserves orientations up to the boundary of every
top simplex.** Let `κ₁` and `κ₂` be `C¹` triangulations of oriented manifolds and `s` a simplicial
map with `κ₂ ∘ |s| ∘ κ₁⁻¹` orientation preserving. At every point `y` of a closed top simplex
`κ₁(σ)`, boundary points included, the derivative of `κ₂ ∘ |s| ∘ κ₁⁻¹` within `κ₁(σ)` is an
equivalence carrying the orientation of `M` to that of `N`. -/
theorem exists_map_orientationAt_eq (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s)
    (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂)
    (σ : Face K₁) (hcard : σ.val.card = finrank ℝ E + 1) {y : M}
    (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    ∃ D : TangentSpace I y ≃L[ℝ] TangentSpace J (simplicialManifoldMap κ₁ κ₂ s y),
      (D : TangentSpace I y →L[ℝ] TangentSpace J (simplicialManifoldMap κ₁ κ₂ s y)) =
        mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s) (κ₁ '' range (faceInclusion K₁ σ)) y ∧
      _root_.Orientation.map ι D.toLinearEquiv (oM.orientationAt y) =
        oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y) := by
  obtain ⟨D, hD⟩ := (h₁.isInvertible_mfderivWithin_simplicialManifoldMap_iff h₂
    (oM.card_eq.symm.trans oN.card_eq) σ hcard hy).2 (h.injOn h₁ h₂ σ hcard)
  have hsub : κ₁ '' {x : Realization K₁ | x.val.support = σ.val} ⊆
      κ₁ '' range (faceInclusion K₁ σ) :=
    image_mono fun x hx ↦ (mem_range_faceInclusion_iff K₁ σ x).2 (Eq.subset hx)
  refine ⟨D, hD, map_orientationAt_eq_of_mem_closure
    (h₁.uniqueMDiffOn_image_range_faceInclusion σ hcard) hsub hy ?_
    (h₁.contMDiffOn_simplicialManifoldMap (n := 1) h₂ σ hcard y hy) oM oN
    (fun z hz ↦ ?_) D hD⟩
  · rwa [← κ₁.image_closure, closure_setOf_support_eq]
  · -- On the open simplex, which is open in `M`, the derivative within `κ₁(σ)` is the derivative.
    rw [mfderivWithin_of_mem_nhds (image_range_faceInclusion_mem_nhds I κ₁ σ hcard hz)]
    exact (isOrientationPreservingAt_iff _ _ _ _).1
      (isOrientationPreservingSimplicialMap_iff.1 h σ hcard z hz)

/-- **The Jacobian of an orientation-preserving simplicial map is positive on closed top
simplices.** Let `κ₁` and `κ₂` be `C¹` triangulations of oriented Riemannian `n`-manifolds and `s` a
simplicial map with `κ₂ ∘ |s| ∘ κ₁⁻¹` orientation preserving. The Jacobian of the derivative of
`κ₂ ∘ |s| ∘ κ₁⁻¹` within the closed top simplex `κ₁(σ)` is positive at every point of `κ₁(σ)`,
boundary points included. -/
theorem orientedJacobian_mfderivWithin_pos [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun x : N ↦ TangentSpace J x)] {n : ℕ}
    {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
    (h : IsOrientationPreservingSimplicialMap oM oN κ₁ κ₂ s)
    (h₁ : IsSmoothTriangulation I 1 κ₁) (h₂ : IsSmoothTriangulation J 1 κ₂)
    (σ : Face K₁) (hcard : σ.val.card = finrank ℝ E + 1) {y : M}
    (hy : y ∈ κ₁ '' range (faceInclusion K₁ σ)) :
    letI := oM.fact_finrank_tangentSpace y
    letI := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
    0 < (oM.orientationAt y).orientedJacobian
      (oN.orientationAt (simplicialManifoldMap κ₁ κ₂ s y))
      (mfderivWithin I J (simplicialManifoldMap κ₁ κ₂ s)
        (κ₁ '' range (faceInclusion K₁ σ)) y).toLinearMap := by
  let := oM.fact_finrank_tangentSpace y
  let := oN.fact_finrank_tangentSpace (simplicialManifoldMap κ₁ κ₂ s y)
  obtain ⟨D, hD, ho⟩ := h.exists_map_orientationAt_eq h₁ h₂ σ hcard hy
  exact (_root_.Orientation.orientedJacobian_pos_iff _ _).2
    ⟨D.toLinearEquiv, congrArg (·.toLinearMap) hD, ho⟩

end IsOrientationPreservingSimplicialMap

end TauCeti
