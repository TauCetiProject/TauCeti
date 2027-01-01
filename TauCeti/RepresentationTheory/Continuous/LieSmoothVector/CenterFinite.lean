/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
import TauCeti.Geometry.Lie.EnvelopingAlgebra.Center
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Smooth vectors finite under the centre of the enveloping algebra

Let `π` be a representation of a real Lie group `G` on a complex normed space, and let `Z` be the
centre of the enveloping algebra of `ℂ ⊗ Lie(G)`, which acts on the smooth vectors of `π`. This file
studies the smooth vectors that are finite under `Z`: those killed by an ideal of `Z` of finite
codimension.

These vectors form a subspace stable under `G` and under continuous intertwining maps. The adjoint
action of the identity component of `G` on `Z` is trivial, so `Z` commutes with the identity
component. Consequently a single ideal of finite codimension kills all the translates of such a
vector by the elements of a subset of `G` that meets finitely many connected components, for
instance a compact subset.

## Main definitions

* `ContRepresentation.centerFiniteVectors I π`: the smooth vectors finite under the centre of the
  enveloping algebra, as a subspace of the representation space.

## Main results

* `ContRepresentation.centralAction_lieSmoothVectorsAction_of_mem_connectedComponent`: the centre of
  the enveloping algebra commutes with the identity component of `G` on the smooth vectors.
* `ContRepresentation.exists_ideal_forall_centralAction_lieSmoothVectorsAction_eq_zero`: one ideal
  of finite codimension kills the translates of a vector by finitely many components.
* `ContRepresentation.apply_mem_centerFiniteVectors`,
  `ContIntertwiningMap.apply_mem_centerFiniteVectors`: stability under the group and under
  continuous intertwining maps.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §§1.3 and 4.2.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), §1.6.
-/

public section

noncomputable section

open Manifold TauCeti.UniversalEnvelopingAlgebra
open scoped ContDiff ContRepresentation Manifold TensorProduct

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {π : ContRepresentation ℂ G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The centre of the enveloping algebra commutes with the identity component** on the smooth
vectors. -/
theorem centralAction_lieSmoothVectorsAction_of_mem_connectedComponent {g : G}
    (hg : g ∈ connectedComponent (1 : G))
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)))
    (v : lieSmoothVectors I π) :
    centralAction ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) _ z (lieSmoothVectorsAction I π g v) =
      lieSmoothVectorsAction I π g
        (centralAction ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) _ z v) := by
  have h := UniversalEnvelopingAlgebra.map_representation_of_map_lie
    ((TauCeti.Lie.Ad (I := I) g).baseChange ℂ).toLieHom (lieSmoothVectorsAction I π g)
    (lieSmoothVectorsAction_lie I π g) (z : UniversalEnvelopingAlgebra ℂ _) v
  rw [TauCeti.Lie.map_baseChange_Ad_eq_self_of_mem_connectedComponent_of_mem_center hg
    z.property] at h
  rw [centralAction_apply, centralAction_apply, h]

/-- The group preserves the smooth vectors that are finite under the centre of the enveloping
algebra. -/
theorem isCenterFinite_lieSmoothVectorsAction {v : lieSmoothVectors I π}
    (hv : IsCenterFinite ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) v) (g : G) :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (lieSmoothVectorsAction I π g v) :=
  hv.map_of_map_lie ((TauCeti.Lie.Ad (I := I) g).baseChange ℂ) (lieSmoothVectorsAction I π g)
    (lieSmoothVectorsAction_lie I π g)

/-- Let `v` be a smooth vector finite under the centre `Z` of the enveloping algebra, and let `s` be
a subset of `G` that meets finitely many connected components. Then one ideal of `Z` of finite
codimension kills all the translates `π g v`, for `g ∈ s`. -/
theorem exists_ideal_forall_centralAction_lieSmoothVectorsAction_eq_zero
    {v : lieSmoothVectors I π} (hv : IsCenterFinite ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) v)
    {s : Set G} (hs : (ConnectedComponents.mk '' s).Finite) :
    ∃ J : Ideal (Subalgebra.center ℂ
        (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G))),
      Module.Finite ℂ (_ ⧸ J) ∧ ∀ z ∈ J, ∀ g ∈ s,
        centralAction ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) _ z
          (lieSmoothVectorsAction I π g v) = 0 := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨t, _, ht⟩ := Set.exists_subset_bijOn s (ConnectedComponents.mk (X := G))
  obtain ⟨J, hJ, h⟩ := exists_ideal_forall_mem_span_centralAction_eq_zero (R := ℂ)
    (L := ℂ ⊗[ℝ] LeftInvariantDerivation I G)
    (((ht.finite_iff_finite).2 hs).image fun g ↦ lieSmoothVectorsAction I π g v)
    (Set.forall_mem_image.2 fun g _ ↦ isCenterFinite_lieSmoothVectorsAction hv g)
  refine ⟨J, hJ, fun z hz g hg ↦ ?_⟩
  obtain ⟨g', hg', hgg'⟩ := ht.surjOn (Set.mem_image_of_mem _ hg)
  have hc : g * g'⁻¹ ∈ connectedComponent (1 : G) := by
    have h := ConnectedComponents.coe_eq_coe'.1 hgg'.symm
    rw [← Subgroup.smul_connectedComponentOfOne, mem_leftCoset_iff] at h
    exact Subgroup.mem_connectedComponentOfOne_iff.1
      (Subgroup.normal_connectedComponentOfOne.mem_comm h)
  rw [← inv_mul_cancel_right g g', map_mul, mul_apply_eq_comp,
    centralAction_lieSmoothVectorsAction_of_mem_connectedComponent hc,
    h z hz _ (Submodule.subset_span (Set.mem_image_of_mem _ hg')), map_zero]

variable (I π) in
/-- The smooth vectors of a representation `π` of a real Lie group that are **finite under the
centre** `Z` of the enveloping algebra of `ℂ ⊗ 𝔤`, that is, killed by an ideal of `Z` of finite
codimension, as a subspace of the representation space. -/
def centerFiniteVectors : Submodule ℂ V :=
  (centerFiniteSubmodule ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G)
    (lieSmoothVectors I π)).toSubmodule.map (lieSmoothVectors I π).subtype

theorem mem_centerFiniteVectors {v : V} :
    v ∈ centerFiniteVectors I π ↔ ∃ hv : v ∈ lieSmoothVectors I π,
      IsCenterFinite ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) (⟨v, hv⟩ : lieSmoothVectors I π) := by
  simp [centerFiniteVectors]

@[simp]
theorem coe_mem_centerFiniteVectors {v : lieSmoothVectors I π} :
    (v : V) ∈ centerFiniteVectors I π ↔
      IsCenterFinite ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation I G) v := by
  simp [mem_centerFiniteVectors]

/-- The vectors finite under the centre are smooth. -/
theorem centerFiniteVectors_le_lieSmoothVectors : centerFiniteVectors I π ≤ lieSmoothVectors I π :=
  fun _ hv ↦ (mem_centerFiniteVectors.1 hv).1

/-- The space of smooth vectors finite under the centre is invariant under the group. -/
theorem apply_mem_centerFiniteVectors {v : V} (hv : v ∈ centerFiniteVectors I π) (g : G) :
    π g v ∈ centerFiniteVectors I π := by
  obtain ⟨hv, h⟩ := mem_centerFiniteVectors.1 hv
  simpa using coe_mem_centerFiniteVectors.2 (isCenterFinite_lieSmoothVectorsAction h g)

/-- Continuous intertwining maps preserve the smooth vectors finite under the centre. -/
theorem _root_.ContIntertwiningMap.apply_mem_centerFiniteVectors {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {ρ : ContRepresentation ℂ G W} (f : π →ⁱL ρ) {v : V}
    (hv : v ∈ centerFiniteVectors I π) : f v ∈ centerFiniteVectors I ρ := by
  obtain ⟨hv, h⟩ := mem_centerFiniteVectors.1 hv
  rw [← f.coe_mapLieSmoothVectors_apply (I := I) ⟨v, hv⟩, coe_mem_centerFiniteVectors]
  refine h.map_of_intertwining f.mapLieSmoothVectors Function.surjective_id fun z ↦ ?_
  simpa only [centralAction_apply, id] using f.mapLieSmoothVectors_representation _ _

end ContRepresentation
