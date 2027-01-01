/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Analysis.Convex.LocalToGlobal.Operations
import TauCeti.Geometry.Manifold.Etale.Proper.Coarse
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import TauCeti.Topology.CategoryTheory.Etale

/-!
# Convexity of torus moment maps on symplectic orbifolds

Let `C` be a proper étale Lie groupoid (`TauCeti.IsProperEtaleGroupoid`), a presentation of an
orbifold whose underlying space is the coarse space `|C|`, the quotient of the manifold of objects
by isomorphism. Let `σ` be a symplectic form on the objects and let a compact commutative Lie group
`G`, such as a torus, act smoothly on the objects, preserving `σ`, with a moment map `μ : C → 𝔤*`
that takes equal values on isomorphic objects. So `μ` is the pullback of a map `μ' : |C| → 𝔤*`, the
moment map of the orbifold. If `|C|` is compact and connected, this file proves the convexity
theorem of Lerman and Tolman:

* the image of `μ'` is convex;
* the fibres of `μ'` are connected;
* if `G` is connected and carries isomorphic objects to isomorphic objects, so that it acts on
  `|C|`, the image of `μ'` is the convex hull of its values at the points of `|C|` fixed by `G`.

The manifold of objects is usually neither compact nor connected, and the fibres of `μ` itself are
usually not connected, so these statements do not follow from the convexity theorem for `μ`.

## The hypotheses

* The symplectic form of an orbifold is a form on the objects invariant under all arrows. The
  invariance under arrows is not used in the proofs, so it is not assumed; nothing is assumed about
  the isotropy groups either, and ineffective isotropy is allowed.
* The group acts on the objects of the presentation by an honest group action. An action of a torus
  on an orbifold need not lift to a given presentation: in general it lifts only to a suitable
  presentation by slices, and only after the torus is replaced by a finite cover, which has the same
  Lie algebra and the same moment map. The existence of such presentations is not proved here.

## The proof

Every object `x` lies in a convexity chart of `μ`, by the local normal form of a torus moment map
on a symplectic manifold (`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`). The projection
`C → |C|` is continuous and open, so it maps this chart onto a convexity chart of `μ'` around the
class of `x`. The coarse space is Hausdorff since the groupoid is proper, so the local-to-global
principle applies to `μ'`.

For the convex hull, let `ξ ∈ 𝔤` generate a dense one-parameter subgroup of `G`. The component of
`μ'` along `ξ` attains its maximum on `|C|` at the class of an object `x`. Then `x` is a critical
point of `μ^ξ` on the objects, so it is fixed by `G`. The classes of the fixed objects form a closed
set (`TauCeti.isClosed_isomorphismClasses_image_fixedPoints`), because a connected group preserving
an isomorphism class of an étale groupoid with second countable arrows fixes each of its members
(`TauCeti.mem_fixedPoints_iff_forall_nonempty_hom`).

## Main results

The following declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_isConvexChart_isomorphismClasses`: every point of the coarse space lies in a convexity
  chart of `μ'`.
* `continuous_toContinuousLinearMap_isomorphismClasses`: `μ'` is continuous, read in the continuous
  dual `𝔤*`.
* `map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone`: the local cones of `μ'` are those of
  `μ`.
* `convex_range_isomorphismClasses`: the image of `μ'` is convex.
* `isPreconnected_preimage_singleton_isomorphismClasses`: the fibres of `μ'` are connected.
* `isMinOn_of_isLocalMin_isomorphismClasses`: local minima of the components of `μ'` are global.
* `range_subset_convexHull_image_fixedPoints_isomorphismClasses`: the image of `μ'` lies in the
  convex hull of its values at the points of the coarse space fixed by `G`; the coarse space need
  not be connected.
* `range_eq_convexHull_image_fixedPoints_isomorphismClasses`: the image of `μ'` is the convex hull
  of its values at the points of the coarse space fixed by `G`.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric varieties*,
  Transactions of the American Mathematical Society 349 (1997), 4201–4230.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Sections 2 and 3.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Mathematica 94 (1994), 129–180 (the local-to-global principle).
-/

public section

noncomputable section

open CategoryTheory Function MulAction Set Topology
open scoped ContDiff Manifold Pointwise

namespace TauCeti

namespace SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ F K) [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I' J C]
  {σ : SmoothTwoForm I' C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

include J

section Group

variable [Group G] [LieGroup I ∞ G] [MulAction G C] [ContMDiffSMul I I' ∞ G C]
  {μ : C → Module.Dual ℝ (GroupLieAlgebra I G)}
  {μ' : Quotient (isIsomorphicSetoid C) → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [I.Boundaryless] in
/-- **Continuity of the orbifold moment map.** Let a Lie group `G` act smoothly on the objects of a
proper étale Lie groupoid `C` with a two-form `σ`, with a moment map `μ` induced by a map `μ'` on
the coarse space of `C`. Then `μ'` is continuous, read in the continuous dual `𝔤*`. -/
theorem continuous_toContinuousLinearMap_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) :
    Continuous fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) := by
  rw [(IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk I' J C).isQuotientMap.continuous_iff]
  simpa only [comp_def, hμ'] using h.contMDiff_toContinuousLinearMap.continuous

end Group

variable [CommGroup G] [LieGroup I ∞ G] [CompactSpace G] [MulAction G C]
  [ContMDiffSMul I I' ∞ G C]
  {μ : C → Module.Dual ℝ (GroupLieAlgebra I G)}
  {μ' : Quotient (isIsomorphicSetoid C) → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Convexity charts on a symplectic orbifold.** Let `C` be a proper étale Lie groupoid with a
symplectic form `σ` on its objects, and let a compact commutative Lie group `G` act smoothly on the
objects, preserving `σ`, with a moment map `μ` induced by a map `μ'` on the coarse space of `C`.
Then every point of the coarse space lies in a convexity chart of `μ'`, read in the continuous dual
`𝔤*`. -/
theorem exists_isConvexChart_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (q : Quotient (isIsomorphicSetoid C)) :
    ∃ U, q ∈ U ∧
      IsConvexChart (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E)) U := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  have hπ := IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk I' J C
  obtain ⟨x, rfl⟩ := hπ.surjective q
  obtain ⟨U, hxU, hU⟩ := h.exists_isConvexChart hσ hG x
  refine ⟨_, mem_image_of_mem _ hxU,
    IsConvexChart.image_of_isOpenMap hπ.continuous hπ.isOpenMap ?_⟩
  simpa only [comp_def, hμ'] using hU

omit [IsProperEtaleGroupoid I' J C] in
/-- **The local cones of an orbifold moment map.** Let `C` be a Lie groupoid, not necessarily proper
or étale, with a symplectic form `σ` on its objects, and let a compact commutative Lie group `G` act
smoothly on the objects, preserving `σ`, with a moment map `μ` induced by a map `μ'` on the coarse
space of `C`. Then `μ'`, read in the continuous dual `𝔤*`, maps the neighbourhood filter of the
class of an object `x` onto the neighbourhood filter of `μ x` within `μ x + localCone I' μ x`. -/
theorem map_nhds_isomorphismClasses_eq_nhdsWithin_vadd_localCone [IsLieGroupoid I' J C]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (x : C) :
    Filter.map (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E))
        (𝓝 (Quotient.mk _ x)) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  rw [← h.map_nhds_eq_nhdsWithin_vadd_localCone hσ hG x,
    ← (IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk I' J C).map_nhds_eq, Filter.map_map]
  simp only [comp_def, hμ']

variable [CompactSpace (Quotient (isIsomorphicSetoid C))]

section Connected

variable [PreconnectedSpace (Quotient (isIsomorphicSetoid C))]

/-- **Convexity of torus moment maps on symplectic orbifolds** (Lerman–Tolman). Let `C` be a proper
étale Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects.
Let a compact commutative Lie group `G` act smoothly on the objects, preserving `σ`, with a moment
map `μ` induced by a map `μ'` on the coarse space. Then the image of `μ'` is convex. -/
theorem convex_range_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) :
    Convex ℝ (range μ') := by
  have := IsProperEtaleGroupoid.t2Space_isomorphismClasses I' J (C := C)
  -- `GroupLieAlgebra I G` is the tangent space of `G` at `1`, which is the model space `E` by
  -- definition, so the passage between the two duals is the one stated on `E`.
  exact (LinearMap.convex_range_toContinuousLinearMap_iff (W := E)).1 <|
    (h.continuous_toContinuousLinearMap_isomorphismClasses J hμ').isProperMap
      |>.convex_range_of_isConvexChart (h.exists_isConvexChart_isomorphismClasses J hσ hG hμ')

/-- **Connectedness of the fibres of torus moment maps on symplectic orbifolds** (Lerman–Tolman).
Let `C` be a proper étale Lie groupoid with compact preconnected coarse space and a symplectic form
`σ` on its objects. Let a compact commutative Lie group `G` act smoothly on the objects, preserving
`σ`, with a moment map `μ` induced by a map `μ'` on the coarse space. Then every fibre of `μ'` is
preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsPreconnected (μ' ⁻¹' {ν}) := by
  have := IsProperEtaleGroupoid.t2Space_isomorphismClasses I' J (C := C)
  convert (h.continuous_toContinuousLinearMap_isomorphismClasses J hμ').isProperMap
    |>.isPreconnected_preimage_singleton_of_isConvexChart
      (h.exists_isConvexChart_isomorphismClasses J hσ hG hμ')
      (LinearMap.toContinuousLinearMap ν) using 1
  ext q
  -- `GroupLieAlgebra I G` is the tangent space of `G` at `1`, which is `E` by definition.
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm

/-- **Local minima of the components of an orbifold moment map are global.** Let `C` be a proper
étale Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects.
Let a compact commutative Lie group `G` act smoothly on the objects, preserving `σ`, with a moment
map `μ` induced by a map `μ'` on the coarse space. If a component of `μ'` has a local minimum at
`q`, then it attains its minimum at `q`. -/
theorem isMinOn_of_isLocalMin_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) {ξ : E} {q : Quotient (isIsomorphicSetoid C)}
    (hq : IsLocalMin (fun q ↦ μ' q ξ) q) : IsMinOn (fun q ↦ μ' q ξ) univ q := by
  have := IsProperEtaleGroupoid.t2Space_isomorphismClasses I' J (C := C)
  let ℓ : StrongDual ℝ E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ξ).toLinearMap
  -- `μ'^ξ` is `ℓ ∘ μ'`: `LinearMap.toContinuousLinearMap` does not change values.
  have hcomp : (fun q ↦ μ' q ξ) =
      ℓ ∘ fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ E) := rfl
  rw [hcomp] at hq ⊢
  refine IsProperMap.isMinOn_of_isLocalMin_of_isConvexChart
    (ℓ.continuous_of_finiteDimensional.comp
      (h.continuous_toContinuousLinearMap_isomorphismClasses J hμ')).isProperMap (fun p ↦ ?_) hq
  obtain ⟨U, hpU, hU⟩ := h.exists_isConvexChart_isomorphismClasses J hσ hG hμ' p
  exact ⟨U, hpU, hU.linearMap_comp ℓ⟩

end Connected

variable [PreconnectedSpace G]

omit [I.Boundaryless] in
/-- **The moment image of a symplectic orbifold lies in the convex hull of the fixed-point images.**
Let `C` be a proper étale Lie groupoid with compact coarse space and a nondegenerate two-form `σ` on
its objects. Let a compact connected commutative Lie group `G`, a torus, act smoothly on the
objects, carrying isomorphic objects to isomorphic objects, with a moment map `μ` induced by a map
`μ'` on the coarse space. Then the image of `μ'` lies in the convex hull of its values at the points
of the coarse space fixed by `G`. -/
theorem range_subset_convexHull_image_fixedPoints_isomorphismClasses
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsNondegenerate)
    (hiso : ∀ (g : G) {x y : C}, (x ⟶ y) → Nonempty (g • x ⟶ g • y))
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) :
    range μ' ⊆ convexHull ℝ (μ' '' (Quotient.mk _ '' fixedPoints G C)) := by
  have := IsLieGroupoid.t2Space_objects (I := I') (J := J) (C := C)
  have := IsLieGroupoid.secondCountableTopology_objects I' J C
  have := IsLieGroupoid.secondCountableTopology_arrows (I := I') (J := J) (C := C)
  have : LocallyCompactSpace C := Manifold.locallyCompact_of_finiteDimensional I'
  -- A regular second countable space is normal, so the objects are completely regular.
  have : T4Space C := { }
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : ContinuousSMul G C := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hπ := IsLieGroupoid.isOpenQuotientMap_isomorphismClassesMk I' J C
  have hF := isClosed_isomorphismClasses_image_fixedPoints
    (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I') (J := J) (C := C)).isLocalHomeomorph
      hiso
  -- `ξ : GroupLieAlgebra I G` is a vector of the model space `E`, by definition of the tangent
  -- space at `1`, so it can be fed to the continuous functionals on `E`.
  have hcont (ξ : GroupLieAlgebra I G) : Continuous fun q ↦ μ' q ξ :=
    (ContinuousLinearMap.apply ℝ ℝ (show E from ξ)).continuous.comp
      (h.continuous_toContinuousLinearMap_isomorphismClasses J hμ')
  rintro _ ⟨p, rfl⟩
  refine hF.isCompact.mem_convexHull_image_of_dense (fun ξ ↦ (hcont ξ).continuousOn)
    (dense_setOf_criticalPoints_eq_fixedPoints G h hσ) fun ξ hξ ↦ ?_
  -- For generic `ξ`, the maximum of the component along `ξ` is attained at the class of a critical
  -- point of `μ^ξ`, which is a fixed object.
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ (hcont ξ).continuousOn
  obtain ⟨x, rfl⟩ := hπ.surjective q
  refine ⟨_, mem_image_of_mem _ ?_, hq (mem_univ p)⟩
  rw [← mem_ofPred_eq.mp hξ]
  have hx : IsMaxOn (fun y ↦ μ y ξ) univ x := fun y _ ↦ by
    simpa only [mem_ofPred_eq, hμ'] using hq (mem_univ (Quotient.mk _ y))
  exact hx.mem_criticalPoints BoundarylessManifold.isInteriorPoint

/-- **The convexity theorem for symplectic orbifolds** (Lerman–Tolman). Let `C` be a proper étale
Lie groupoid with compact preconnected coarse space and a symplectic form `σ` on its objects. Let a
compact connected commutative Lie group `G`, a torus, act smoothly on the objects, preserving `σ`
and carrying isomorphic objects to isomorphic objects, with a moment map `μ` induced by a map `μ'`
on the coarse space. Then the image of `μ'` is the convex hull of its values at the points of the
coarse space fixed by `G`; these are the classes of the objects fixed by `G`
(`TauCeti.mem_fixedPoints_iff_forall_nonempty_hom`). -/
theorem range_eq_convexHull_image_fixedPoints_isomorphismClasses
    [PreconnectedSpace (Quotient (isIsomorphicSetoid C))]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' C) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : C ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hiso : ∀ (g : G) {x y : C}, (x ⟶ y) → Nonempty (g • x ⟶ g • y))
    (hμ' : ∀ x : C, μ' (Quotient.mk _ x) = μ x) :
    range μ' = convexHull ℝ (μ' '' (Quotient.mk _ '' fixedPoints G C)) :=
  (h.range_subset_convexHull_image_fixedPoints_isomorphismClasses J hσ.isNondegenerate hiso
    hμ').antisymm
    (convexHull_min (image_subset_range μ' _) (h.convex_range_isomorphismClasses J hσ hG hμ'))

end SmoothTwoForm.IsMomentMap

end TauCeti
