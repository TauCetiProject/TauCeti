/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.ProjectionTorsor
public import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Orbit
import TauCeti.Topology.Algebra.PointTopology.Scheme.Orbit

/-!
# The rational points of a homogeneous space

Let `G = Spec H` be an affine group scheme over a commutative ring `k`, let `N` be the closed
subgroup cut out by a Hopf ideal, and let the scheme `X` represent the fppf quotient `G/N`. For a
topological `k`-algebra `K`, the projection `G ⟶ X` induces a continuous injection
`G(K)/N(K) → X(K)`. It is usually not surjective: a point of `X` lifts to `G` only after an fppf
extension, and the obstruction lies in the cohomology of `N`.

Suppose that `N` is smooth and that smooth morphisms induce open maps on `K`-points, which holds for
complete nontrivially normed fields (`TauCeti.SchemePointTopology.isOpenMap_map_of_smooth`) and for
nonarchimedean local fields
(`TauCeti.SchemePointTopology.isOpenMap_map_of_smooth_of_isNonarchimedeanLocalField`). Then the
injection is an open embedding. If moreover `K` is the base ring `k`, its image is also closed:
`X(K)` is a disjoint union of orbits of `G(K)`, all of which are open, because the orbit map
of every `K`-point of `X` is smooth, even if the point does not lift to `G(K)`.

## Main declarations

* `CommHopfAlgCat.quotientPointsMap`: the injection `G(K)/N(K) → X(K)`.
* `CommHopfAlgCat.isOpenEmbedding_quotientPointsMap`: it is an open embedding for smooth `N`.
* `CommHopfAlgCat.isClosedEmbedding_quotientPointsMap`: it is a closed embedding for smooth `N`
  and `k = K`.

## References

* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory*, §3.1.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §4.4–4.5.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti TauCeti.CommHopfAlgCat TauCeti.SchemePointTopology
open scoped CategoryTheory.MonObj TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace CommHopfAlgCat

section Map

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (H : CommHopfAlgCat.{u} k) (I : HopfIdeal k H) {X : Over (Spec (CommRingCat.of k))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

/-- The map `G(K)/N(K) → X(K)` induced by the projection `G ⟶ X`, for a scheme `X` representing the
fppf quotient `G/N`. -/
noncomputable def quotientPointsMap :
    WithConv (H →ₐ[k] K) ⧸ quotientPointsSubgroup H I (CommAlgCat.of k K) →
      Points (R := K) X.hom :=
  Quotient.lift
    (fun g ↦ overHomEquiv K X (Spec.mapMulEquiv g ≫ representedQuotientProjection H I e))
    fun g g' h ↦ congrArg _ <|
      (mapMulEquiv_comp_representedQuotientProjection_eq_iff H I e (A := CommAlgCat.of k K) g g').2
        (QuotientGroup.leftRel_apply.1 h)

/-- The map `G(K)/N(K) → X(K)` sends the coset of `g` to the image of `g` under `G ⟶ X`. -/
@[simp]
theorem quotientPointsMap_mk (g : WithConv (H →ₐ[k] K)) :
    quotientPointsMap K H I e (QuotientGroup.mk g) =
      overHomEquiv K X (Spec.mapMulEquiv g ≫ representedQuotientProjection H I e) :=
  (rfl)

/-- The map `G(K)/N(K) → X(K)` is injective for every `k`-algebra `K`: points of `G` with the same
image in `G/N` lie in the same coset of `N(K)`. -/
theorem quotientPointsMap_injective : Function.Injective (quotientPointsMap K H I e) := by
  rintro ⟨g⟩ ⟨g'⟩ h
  exact QuotientGroup.eq.2 ((mapMulEquiv_comp_representedQuotientProjection_eq_iff H I e
    (A := CommAlgCat.of k K) g g').1 ((overHomEquiv K X).injective h))

/-- The image of `G(K)/N(K) → X(K)` consists of the `K`-points of `X` that lift to `G`. -/
theorem range_quotientPointsMap :
    Set.range (quotientPointsMap K H I e) =
      Set.range (map (R := K) (representedQuotientProjection H I e).left (Over.w _)) := by
  ext x
  constructor
  · rintro ⟨⟨g⟩, rfl⟩
    exact ⟨_, (overHomEquiv_comp (Spec.mapMulEquiv g) _).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨g, rfl⟩ := (overHomEquiv K _).surjective g
    obtain ⟨g, rfl⟩ := Spec.mapMulEquiv.surjective g
    exact ⟨QuotientGroup.mk g, overHomEquiv_comp (Spec.mapMulEquiv g) _⟩

variable [TopologicalSpace K]

/-- In terms of the topological group `G(K)`, the map `G(K)/N(K) → X(K)` is induced by the map on
points of the projection `G ⟶ X`. -/
theorem quotientPointsMap_comp_mk :
    quotientPointsMap K H I e ∘ QuotientGroup.mk =
      map (R := K) (representedQuotientProjection H I e).left (Over.w _) ∘
        affineContinuousMulEquiv H := by
  refine funext fun g ↦ (overHomEquiv_comp (Spec.mapMulEquiv g) _).trans (congrArg _ ?_)
  exact Subtype.ext ((overHomEquiv_apply_val _).trans ((CommHopfAlgCat.mapMulEquiv_left g).trans
    (((congrArg Subtype.val (affineContinuousMulEquiv_apply g)).trans
      (Spec.homEquivAlgHom_symm_apply_val g.ofConv)).symm)))

variable [IsTopologicalRing K] [IsLocalRing K] [IsOpenUnits K]

/-- The map `G(K)/N(K) → X(K)` is continuous for the topologies on `K`-points. -/
theorem continuous_quotientPointsMap : Continuous (quotientPointsMap K H I e) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff, quotientPointsMap_comp_mk]
  exact (continuous_map _ _).comp (affineContinuousMulEquiv (R := K) H).continuous

/-- **The rational points of a homogeneous space contain `G(K)/N(K)` as an open subspace.** Let `N`
be a smooth closed subgroup of `G`, and let `X` represent `G/N`. If smooth morphisms induce open
maps on `K`-points, then `G(K)/N(K) → X(K)` is an open embedding. -/
theorem isOpenEmbedding_quotientPointsMap [Smooth (quotientSpec H I).X.hom]
    (hK : ∀ ⦃Y Z : Over (Spec (CommRingCat.of k))⦄ (g : Y ⟶ Z) [Smooth g.left],
      IsOpenMap (map (R := K) g.left (Over.w g))) :
    Topology.IsOpenEmbedding (quotientPointsMap K H I e) := by
  refine .of_continuous_injective_isOpenMap (continuous_quotientPointsMap K H I e)
    (quotientPointsMap_injective K H I e)
      (.of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective ?_)
  rw [quotientPointsMap_comp_mk]
  exact (hK (representedQuotientProjection H I e)).comp
    (affineContinuousMulEquiv (R := K) H).toHomeomorph.isOpenMap

end Map

section Closed

variable {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [IsLocalRing K]
  [IsOpenUnits K] (H : CommHopfAlgCat.{u} K) (I : HopfIdeal K H)
  {X : Over (Spec (CommRingCat.of K))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

/-- **`G(K)/N(K)` is closed in the rational points of `G/N`.** Let `N` be a smooth closed subgroup
of an affine group scheme `G` over `K`, and let `X` represent `G/N`. If smooth morphisms induce open
maps on `K`-points, then `G(K)/N(K) → X(K)` is a closed embedding. Its image is an orbit of `G(K)`
on `X(K)`, and all orbits are open, since all orbit maps are smooth. -/
theorem isClosedEmbedding_quotientPointsMap [Smooth (quotientSpec H I).X.hom]
    (hK : ∀ ⦃Y Z : Over (Spec (CommRingCat.of K))⦄ (g : Y ⟶ Z) [Smooth g.left],
      IsOpenMap (map (R := K) g.left (Over.w g))) :
    Topology.IsClosedEmbedding (quotientPointsMap K H I e) := by
  refine ⟨(isOpenEmbedding_quotientPointsMap K H I e hK).isEmbedding, ?_⟩
  let := representedQuotientModObj H I e
  have := isModHom_representedQuotientProjection H I e
  rw [range_quotientPointsMap, ← orbitMap_representedQuotientProjection_one e]
  refine isClosed_range_map_orbitMap _ (fun y ↦ ?_) _
  have := smooth_orbitMap_left e y
  exact (hK (orbitMap _ y)).isOpen_range

end Closed

end CommHopfAlgCat
