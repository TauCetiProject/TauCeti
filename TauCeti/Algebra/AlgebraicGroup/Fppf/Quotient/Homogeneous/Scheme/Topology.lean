/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Equivariant
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.ProjectionTorsor
public import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Orbit
import TauCeti.Topology.Algebra.PointTopology.Scheme.Orbit

/-!
# The rational points of a homogeneous space

Let `G = Spec H` be an affine group scheme over a commutative ring `k`, let `N` be the closed
subgroup cut out by a Hopf ideal, and let the scheme `X` represent the fppf quotient `G/N`. For
every `k`-algebra `K`, the projection `G ⟶ X` induces an injection `G(K)/N(K) → X(K)`, equivariant
for `G(K)`. It is usually not surjective: a point of `X` lifts to `G` only after an fppf extension,
and the obstruction lies in the cohomology of `N`. The injection is continuous when `K` is a local
topological ring with open units and continuous inversion on them, for instance a topological field.

For such a `K`, suppose that `N` is smooth and that smooth morphisms induce open maps on `K`-points,
which holds for complete nontrivially normed fields
(`TauCeti.SchemePointTopology.isOpenMap_map_of_smooth`) and for nonarchimedean local fields
(`TauCeti.SchemePointTopology.isOpenMap_map_of_smooth_of_isNonarchimedeanLocalField`). Then the
injection is an open embedding. If moreover `K` is the base ring `k`, its image is also closed:
`X(K)` is a disjoint union of orbits of `G(K)`, all of which are open, because the orbit map of
every `K`-point of `X` is smooth, even if the point does not lift to `G(K)`.

## Main declarations

* `CommHopfAlgCat.representedQuotientPointsMap`: the injection `G(K)/N(K) → X(K)`.
* `CommHopfAlgCat.representedQuotientPointsMap_smul`: it is equivariant for `G(K)`.
* `CommHopfAlgCat.isOpenEmbedding_representedQuotientPointsMap`: it is an open embedding for smooth
  `N`.
* `CommHopfAlgCat.isClosedEmbedding_representedQuotientPointsMap`: it is a closed embedding for
  smooth `N` and `k = K`.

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
noncomputable def representedQuotientPointsMap :
    WithConv (H →ₐ[k] K) ⧸ quotientPointsSubgroup H I (CommAlgCat.of k K) →
      Points (R := K) X.hom :=
  -- The source `(Spec K).asOver (Spec k)` of `Spec.mapMulEquiv g` is by definition the source
  -- `Over.mk (Spec.algebraMap k K)` of the morphisms in `overHomEquiv`.
  Quotient.lift
    (fun g ↦ overHomEquiv K X (Spec.mapMulEquiv g ≫ representedQuotientProjection H I e))
    fun g g' h ↦ congrArg _ <|
      (mapMulEquiv_comp_representedQuotientProjection_eq_iff H I e (A := CommAlgCat.of k K) g g').2
        (QuotientGroup.leftRel_apply.1 h)

/-- The map `G(K)/N(K) → X(K)` sends the coset of `g` to the image of `g` under `G ⟶ X`. -/
@[simp]
theorem representedQuotientPointsMap_mk (g : WithConv (H →ₐ[k] K)) :
    representedQuotientPointsMap K H I e (QuotientGroup.mk g) =
      overHomEquiv K X (Spec.mapMulEquiv g ≫ representedQuotientProjection H I e) :=
  (rfl)

/-- The map `G(K)/N(K) → X(K)` is injective for every `k`-algebra `K`: points of `G` with the same
image in `G/N` lie in the same coset of `N(K)`. -/
theorem representedQuotientPointsMap_injective :
    Function.Injective (representedQuotientPointsMap K H I e) := by
  rintro ⟨g⟩ ⟨g'⟩ h
  exact QuotientGroup.eq.2 ((mapMulEquiv_comp_representedQuotientProjection_eq_iff H I e
    (A := CommAlgCat.of k K) g g').1 ((overHomEquiv K X).injective h))

section Action

attribute [local instance] ModObj.regular

/-- The map `G(K)/N(K) → X(K)` is equivariant: it carries left translation of cosets by a point `g`
of `G(K)` to the action of `g` on the `K`-points of `X`. -/
theorem representedQuotientPointsMap_smul
    [ModObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X]
    [IsModHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (representedQuotientProjection H I e)]
    (g : WithConv (H →ₐ[k] K))
    (x : WithConv (H →ₐ[k] K) ⧸ quotientPointsSubgroup H I (CommAlgCat.of k K)) :
    representedQuotientPointsMap K H I e (g • x) =
      overHomEquiv K X (Spec.mapMulEquiv g •
        Equiv.symm (α := (Spec (.of K)).asOver (Spec (.of k)) ⟶ X) (overHomEquiv K X)
          (representedQuotientPointsMap K H I e x)) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, representedQuotientPointsMap_mk,
    representedQuotientPointsMap_mk]
  -- As in the definition, the two forms of `Spec K` over `Spec k` agree only by unfolding, so
  -- `symm_apply_apply` is applied as a term.
  exact congrArg _ ((mapMulEquiv_smul_mapMulEquiv_comp_representedQuotientProjection e
    (A := CommAlgCat.of k K) g h).symm.trans
      (congrArg (Spec.mapMulEquiv g • ·) ((overHomEquiv K X).symm_apply_apply _).symm))

end Action

/-- The image of `G(K)/N(K) → X(K)` consists of the `K`-points of `X` that lift to `G`. -/
theorem range_representedQuotientPointsMap :
    Set.range (representedQuotientPointsMap K H I e) =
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
theorem representedQuotientPointsMap_comp_mk :
    representedQuotientPointsMap K H I e ∘ QuotientGroup.mk =
      map (R := K) (representedQuotientProjection H I e).left (Over.w _) ∘
        affineContinuousMulEquiv H := by
  exact funext fun g ↦ (overHomEquiv_comp (Spec.mapMulEquiv g) _).trans
    (congrArg _ ((overHomEquiv_mapMulEquiv g).trans (affineContinuousMulEquiv_apply g).symm))

variable [IsTopologicalRing K] [IsLocalRing K] [IsOpenUnits K]

/-- The map `G(K)/N(K) → X(K)` is continuous for the topologies on `K`-points, if `K` is a local
topological ring with open units and continuous inversion on them. -/
theorem continuous_representedQuotientPointsMap :
    Continuous (representedQuotientPointsMap K H I e) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff, representedQuotientPointsMap_comp_mk]
  exact (continuous_map _ _).comp (affineContinuousMulEquiv (R := K) H).continuous

/-- **The rational points of a homogeneous space contain `G(K)/N(K)` as an open subspace.** Let `N`
be a smooth closed subgroup of `G`, and let `X` represent `G/N`. Let `K` be a local topological ring
with open units and continuous inversion on them. If smooth morphisms induce open maps on
`K`-points, then `G(K)/N(K) → X(K)` is an open embedding. -/
theorem isOpenEmbedding_representedQuotientPointsMap [Smooth (quotientSpec H I).X.hom]
    (hK : ∀ ⦃Y Z : Over (Spec (CommRingCat.of k))⦄ (g : Y ⟶ Z) [Smooth g.left],
      IsOpenMap (map (R := K) g.left (Over.w g))) :
    Topology.IsOpenEmbedding (representedQuotientPointsMap K H I e) := by
  refine .of_continuous_injective_isOpenMap (continuous_representedQuotientPointsMap K H I e)
    (representedQuotientPointsMap_injective K H I e)
      (.of_comp QuotientGroup.continuous_mk QuotientGroup.mk_surjective ?_)
  rw [representedQuotientPointsMap_comp_mk]
  exact (hK (representedQuotientProjection H I e)).comp
    (affineContinuousMulEquiv (R := K) H).toHomeomorph.isOpenMap

end Map

section Closed

variable {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [IsLocalRing K]
  [IsOpenUnits K] (H : CommHopfAlgCat.{u} K) (I : HopfIdeal K H)
  {X : Over (Spec (CommRingCat.of K))}
  (e : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)

/-- **`G(K)/N(K)` is closed in the rational points of `G/N`.** Let `N` be a smooth closed subgroup
of an affine group scheme `G` over a local topological ring `K` with open units and continuous
inversion on them, and let `X` represent `G/N`. If smooth morphisms induce open maps on `K`-points,
then `G(K)/N(K) → X(K)` is a closed embedding. Its image is an orbit of `G(K)` on `X(K)`, and all
orbits are open, since all orbit maps are smooth. -/
theorem isClosedEmbedding_representedQuotientPointsMap [Smooth (quotientSpec H I).X.hom]
    (hK : ∀ ⦃Y Z : Over (Spec (CommRingCat.of K))⦄ (g : Y ⟶ Z) [Smooth g.left],
      IsOpenMap (map (R := K) g.left (Over.w g))) :
    Topology.IsClosedEmbedding (representedQuotientPointsMap K H I e) := by
  refine ⟨(isOpenEmbedding_representedQuotientPointsMap K H I e hK).isEmbedding, ?_⟩
  let := representedQuotientModObj H I e
  have := isModHom_representedQuotientProjection H I e
  rw [range_representedQuotientPointsMap, ← orbitMap_representedQuotientProjection_one e]
  refine isClosed_range_map_orbitMap_of_forall_isOpen _ (fun y ↦ ?_) _
  have := smooth_orbitMap_left e y
  exact (hK (orbitMap _ y)).isOpen_range

end Closed

end CommHopfAlgCat
