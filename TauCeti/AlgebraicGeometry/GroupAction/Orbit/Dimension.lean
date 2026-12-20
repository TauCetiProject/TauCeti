/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.BaseChange
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import TauCeti.Topology.KrullDimension.Local

/-!
# Dimension of a geometric orbit closure

For an algebraic group acting on a scheme of finite type over a field, each fiber of the orbit
projection has the dimension of the scheme-theoretic stabilizer. The product with the stabilizer
is the kernel pair of the orbit projection, so the fiber comparison also applies at nonrational
points and to nonreduced group schemes.

Each fiber of the orbit morphism into the ambient scheme is empty or has the dimension of the
stabilizer (`topologicalKrullDim_fiber_orbitMap`, `topologicalKrullDim_fiber_orbitMap_le`). So the
scheme-theoretic orbit fiber over a section has at most this dimension
(`topologicalKrullDim_orbitFiber_le`). These statements need no compactness, and they hold over each
base scheme with at most one point, also if it is not reduced.

The dimension of the geometric orbit closure plus the dimension of the stabilizer is therefore
the dimension of the group. The comparison holds after every extension of the ground field,
including passage to an algebraic closure.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.58, (9.40) and Appendix A.99.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace TauCeti.SchemeAction

universe u

section Subsingleton

variable {S : Scheme.{u}} [Subsingleton S] (G : Over S) {X : Over S} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] (x : 𝟙_ (Over S) ⟶ X)

/-- The fiber of the orbit morphism `g ↦ g • x` through a point `g` has the dimension of the
stabilizer of `x`. -/
theorem topologicalKrullDim_fiber_orbitMap (g : G.left) :
    topologicalKrullDim ((orbitMap G x).left.fiber ((orbitMap G x).left g)) =
      topologicalKrullDim (stabilizer G x).left := by
  have : LocallyOfFiniteType (stabilizer G x).hom := locallyOfFiniteType_orbitFiber G x x
  have h : IsPullback (fst G (stabilizer G x)).left (stabilizer.rightMul G x).left
      (orbitMap G x).left (orbitMap G x).left := by
    simpa only [Over.forget_obj, Over.forget_map] using
      (stabilizer.isPullback_rightMul G x).map (Over.forget _)
  rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback h.flip g, Over.fst_left]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_pullback_fst_of_subsingleton _ _ g

/-- For the original orbit map into the ambient scheme, every point of its
geometric image has a scheme-theoretic fiber of stabilizer dimension. -/
theorem topologicalKrullDim_fiber_orbitMap_of_mem {y : X.left} (hy : y ∈ orbit G x) :
    topologicalKrullDim ((orbitMap G x).left.fiber y) =
      topologicalKrullDim (stabilizer G x).left := by
  obtain ⟨g, rfl⟩ := (mem_orbit G x y).mp hy
  exact topologicalKrullDim_fiber_orbitMap G x g

/-- Each fiber of the orbit morphism `g ↦ g • x` has at most the dimension of the stabilizer of
`x`. -/
theorem topologicalKrullDim_fiber_orbitMap_le (y : X.left) :
    topologicalKrullDim ((orbitMap G x).left.fiber y) ≤
      topologicalKrullDim (stabilizer G x).left := by
  by_cases hy : y ∈ orbit G x
  · obtain ⟨g, rfl⟩ := (mem_orbit G x y).mp hy
    exact (topologicalKrullDim_fiber_orbitMap G x g).le
  · have : IsEmpty ((orbitMap G x).left.fiber y) :=
      ((orbitMap G x).left.fiberHomeo y).toEquiv.isEmpty_congr.mpr
        ⟨fun g ↦ hy ((mem_orbit G x y).mpr ⟨g.val, g.property⟩)⟩
    exact (topologicalKrullDim_eq_bot_iff.mpr this).trans_le bot_le

/-- The orbit fiber over a section has at most the dimension of the stabilizer. -/
theorem topologicalKrullDim_orbitFiber_le (y : 𝟙_ (Over S) ⟶ X) :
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

end Subsingleton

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

end TauCeti.SchemeAction
