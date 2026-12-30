/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.BaseChange
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer.Basic
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer.Points
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Local

/-!
# Dimension of a geometric orbit closure

For an algebraic group acting on a scheme of finite type over a field, each fiber of the orbit
projection has the dimension of the scheme-theoretic stabilizer. The product with the stabilizer
is the kernel pair of the orbit projection, so the fiber comparison also applies at nonrational
points and to nonreduced group schemes.

A nonempty fiber of the orbit morphism into the ambient scheme has the dimension of a fiber of the
stabilizer over the base (`topologicalKrullDim_fiber_orbitMap_eq_fiber_stabilizer`). So each fiber
has at most the dimension of the stabilizer (`topologicalKrullDim_fiber_orbitMap_le`). These
statements hold over each base scheme, and they need only that the orbit morphism is locally of
finite type.

If the base has at most one point, then each nonempty fiber has the dimension of the stabilizer
(`topologicalKrullDim_fiber_orbitMap`), also if the base is not reduced. So the scheme-theoretic
orbit fiber over a section has at most this dimension (`topologicalKrullDim_orbitFiber_le`).

The dimension of the geometric orbit closure plus the dimension of the stabilizer is therefore
the dimension of the group. The comparison holds after every extension of the ground field,
including passage to an algebraic closure.

Over any field, a stabilizer of at most the same dimension gives an orbit of at least the same
dimension (`topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le`), also for points on
two different schemes. So an equivariant morphism does not increase the dimension of an orbit
(`topologicalKrullDim_orbit_comp_le`). Over an algebraically closed field, if each rational point of
`G` that fixes `x` also fixes `y`, then the orbit of `y` has at most the dimension of the orbit of
`x` (`topologicalKrullDim_orbit_le_of_forall_smul_eq`).

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.79 (transporters), Proposition 5.23
  (`dim G = dim H + dim G/H`) and A.72.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Topology
open scoped CategoryTheory.Obj

namespace TauCeti.SchemeAction

universe u

section Fibers

variable {S : Scheme.{u}} (G : Over S) {X : Over S} [GrpObj G] [ModObj G X] (x : 𝟙_ (Over S) ⟶ X)
  [LocallyOfFiniteType (orbitMap G x).left]

/-- The fiber of the orbit morphism `g ↦ g • x` through a point `g` has the dimension of the fiber
of the stabilizer of `x` over the image of `g` in the base. -/
theorem topologicalKrullDim_fiber_orbitMap_eq_fiber_stabilizer (g : G.left) :
    topologicalKrullDim ((orbitMap G x).left.fiber ((orbitMap G x).left g)) =
      topologicalKrullDim ((stabilizer G x).hom.fiber (G.hom g)) := by
  have : LocallyOfFiniteType (stabilizer G x).hom :=
    inferInstanceAs (LocallyOfFiniteType (orbitFiber G x x).hom)
  have h : IsPullback (fst G (stabilizer G x)).left
      (rightTranslationAlong (stabilizer.incl G x)).left
      (orbitMap G x).left (orbitMap G x).left := by
    simpa only [Over.forget_obj, Over.forget_map] using
      (stabilizer.isPullback_rightTranslationAlong_incl G x).map (Over.forget _)
  rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback h.flip g]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback
    (Over.isPullback_snd_left_fst_left G (stabilizer G x)) g

/-- Each fiber of the orbit morphism `g ↦ g • x` has at most the dimension of the stabilizer of
`x`. -/
theorem topologicalKrullDim_fiber_orbitMap_le (y : X.left) :
    topologicalKrullDim ((orbitMap G x).left.fiber y) ≤
      topologicalKrullDim (stabilizer G x).left := by
  by_cases hy : y ∈ orbit G x
  · obtain ⟨g, rfl⟩ := (mem_orbit G x y).mp hy
    rw [topologicalKrullDim_fiber_orbitMap_eq_fiber_stabilizer,
      ((stabilizer G x).hom.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq]
    exact topologicalKrullDim_subspace_le _ _
  · refine (TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_eq_bot_of_notMem_range
      (orbitMap G x).left (y := y) ?_).trans_le bot_le
    exact fun h ↦ hy ((mem_orbit G x y).mpr h)

/-- The fiber of the orbit morphism `g ↦ g • x` through a point `g` has the dimension of the
stabilizer of `x`, if the base has at most one point. -/
theorem topologicalKrullDim_fiber_orbitMap [Subsingleton S] (g : G.left) :
    topologicalKrullDim ((orbitMap G x).left.fiber ((orbitMap G x).left g)) =
      topologicalKrullDim (stabilizer G x).left :=
  (topologicalKrullDim_fiber_orbitMap_eq_fiber_stabilizer G x g).trans
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_subsingleton _ _)

/-- For the original orbit map into the ambient scheme, every point of its
geometric image has a scheme-theoretic fiber of stabilizer dimension, if the base has at most one
point. -/
theorem topologicalKrullDim_fiber_orbitMap_of_mem [Subsingleton S] {y : X.left}
    (hy : y ∈ orbit G x) :
    topologicalKrullDim ((orbitMap G x).left.fiber y) =
      topologicalKrullDim (stabilizer G x).left := by
  obtain ⟨g, rfl⟩ := (mem_orbit G x y).mp hy
  exact topologicalKrullDim_fiber_orbitMap G x g

/-- The orbit fiber over a section has at most the dimension of the stabilizer, if the base has at
most one point. -/
theorem topologicalKrullDim_orbitFiber_le [Subsingleton S] (y : 𝟙_ (Over S) ⟶ X) :
    topologicalKrullDim (orbitFiber G x y).left ≤ topologicalKrullDim (stabilizer G x).left := by
  rcases isEmpty_or_nonempty (orbitFiber G x y).left with h | ⟨⟨f⟩⟩
  · exact (topologicalKrullDim_eq_bot_iff.mpr h).trans_le bot_le
  have h : IsPullback (orbitFiber.incl G x y).left (toUnit (orbitFiber G x y)).left
      (orbitMap G x).left y.left := by
    simpa only [Over.forget_obj, Over.forget_map] using
      (orbitFiber.isPullback G x y).map (Over.forget _)
  let p := (toUnit (orbitFiber G x y)).left f
  -- The unit object is `S` by definition.
  have : Subsingleton (𝟙_ (Over S)).left := inferInstanceAs (Subsingleton S)
  rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_subsingleton
    (toUnit (orbitFiber G x y)).left p,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback h p]
  exact topologicalKrullDim_fiber_orbitMap_le G x _

end Fibers

variable {k : Type u} [Field k]
  (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)

variable [CompactSpace G.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]

/-- Every scheme-theoretic fiber of the orbit projection has the dimension of the
stabilizer, including fibers away from closed or rational points. -/
theorem topologicalKrullDim_fiber_toOrbit (y : orbitScheme G x) :
    topologicalKrullDim ((toOrbit G x).fiber y) =
      topologicalKrullDim (stabilizer G x).left := by
  have h : IsPullback (𝟙 G.left) (toOrbit G x) (orbitMap G x).left (orbitι G x) :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  have hy : orbitι G x y ∈ orbit G x := range_orbitι G x ▸ Set.mem_range_self y
  exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback h y).trans
    (topologicalKrullDim_fiber_orbitMap_of_mem G x hy)

/-- The orbit dimension and the scheme-theoretic stabilizer dimension add up to the
dimension of the acting group over any field. -/
theorem topologicalKrullDim_orbitScheme_add_stabilizer :
    topologicalKrullDim (orbitScheme G x) + topologicalKrullDim (stabilizer G x).left =
      topologicalKrullDim G.left := by
  let : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
  let : (orbitScheme G x).Over (Spec (.of k)) := ⟨orbitToBase G x⟩
  have : LocallyOfFiniteType (G.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.hom›
  have : LocallyOfFiniteType (orbitScheme G x ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (orbitToBase G x))
  have : (toOrbit G x).IsOver (Spec (.of k)) := ⟨toOrbit_toBase G x⟩
  exact ((toOrbit G x).topologicalKrullDim_eq_add_of_fiber k _
    (topologicalKrullDim_fiber_toOrbit G x)).symm

attribute [local instance] Functor.modObjObj

/-- The dimension of the orbit closure after extension of the ground field, plus the
dimension of the stabilizer over the original field, equals the dimension of the group. -/
theorem topologicalKrullDim_orbitClosure_baseChange_add_stabilizer
    (K : Type u) [Field K] [Algebra k K] :
    topologicalKrullDim (orbitClosure
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G)
      (Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map x)) +
      topologicalKrullDim (stabilizer G x).left = topologicalKrullDim G.left := by
  rw [topologicalKrullDim_orbitClosure, ← range_orbitι,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
      (isPullback_orbitToBase_baseChange (Spec.map (CommRingCat.ofHom (algebraMap k K))) G x).flip,
    topologicalKrullDim_orbitScheme_add_stabilizer]

/-- A geometric orbit closure after any extension of the ground field has dimension at most
the dimension of its acting group. -/
theorem topologicalKrullDim_orbitClosure_baseChange_le (K : Type u) [Field K] [Algebra k K] :
    topologicalKrullDim (orbitClosure
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G)
      (Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).map x)) ≤
      topologicalKrullDim G.left := by
  let z := η[stabilizer G x].left (IsLocalRing.closedPoint k)
  have h : 0 ≤ topologicalKrullDim (stabilizer G x).left :=
    (TauCeti.topologicalKrullDimAt_nonneg z).trans (TauCeti.topologicalKrullDimAt_le z)
  rw [← topologicalKrullDim_orbitClosure_baseChange_add_stabilizer G x K]
  exact le_add_of_nonneg_right h

section OrbitDimension

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X Y : Over (Spec (.of k))} [GrpObj G]
  [ModObj G X] [ModObj G Y] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left]

/-- The dimension of an orbit and the dimension of the closed subset that underlies the stabilizer
add up to the dimension of the group. -/
theorem topologicalKrullDim_orbit_add_range_stabilizer_incl (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    topologicalKrullDim (orbit G x) + topologicalKrullDim (Set.range (stabilizer.incl G x).left) =
      topologicalKrullDim G.left := by
  rw [← range_orbitι, TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion,
    topologicalKrullDim_orbitScheme_add_stabilizer]

variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]

/-- If the stabilizer of `x` has at most the dimension of the stabilizer of `y`, then the orbit of
`y` has at most the dimension of the orbit of `x`. The two points can lie on different schemes. -/
theorem topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (h : topologicalKrullDim (Set.range (stabilizer.incl G x).left) ≤
      topologicalKrullDim (Set.range (stabilizer.incl G y).left)) :
    topologicalKrullDim (orbit G y) ≤ topologicalKrullDim (orbit G x) := by
  have : Nonempty (Set.range (stabilizer.incl G x).left) :=
    ⟨⟨_, Set.mem_range_self (η[stabilizer G x].left (IsLocalRing.closedPoint k))⟩⟩
  -- The stabilizer has finite dimension, so it cancels in the two sums.
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast (ne_top_of_le_ne_top
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType G.hom)
    (topologicalKrullDim_subspace_le G.left (Set.range (stabilizer.incl G x).left)))
  rw [← ENat.WithBot.add_le_add_natCast_right_iff (c := n), ← hn,
    topologicalKrullDim_orbit_add_range_stabilizer_incl G x,
    ← topologicalKrullDim_orbit_add_range_stabilizer_incl G y]
  exact add_le_add_right h _

/-- An equivariant morphism does not increase the dimension of an orbit. -/
theorem topologicalKrullDim_orbit_comp_le (p : Y ⟶ X) [IsModHom G p]
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    topologicalKrullDim (orbit G (y ≫ p)) ≤ topologicalKrullDim (orbit G y) := by
  refine topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le G y (y ≫ p)
    (IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le
  rw [range_orbitFiber_incl, range_orbitFiber_incl, ← orbitMap_comp]
  rintro c ⟨b, hb⟩
  exact ⟨b, by simp only [Over.comp_left, Scheme.Hom.comp_apply, hb]⟩

/-- Over an algebraically closed field, if each rational point of `G` that fixes `x` also fixes `y`,
then the orbit of `y` has at most the dimension of the orbit of `x`. -/
theorem topologicalKrullDim_orbit_le_of_forall_smul_eq [IsAlgClosed k]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (h : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = x → g • y = y) :
    topologicalKrullDim (orbit G y) ≤ topologicalKrullDim (orbit G x) :=
  topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le G x y (IsEmbedding.inclusion
    ((range_stabilizer_incl_subset_iff G x y).mpr h)).isInducing.topologicalKrullDim_le

end OrbitDimension

end TauCeti.SchemeAction
