/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.Singular.Acyclic.Map
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.ULift
import TauCeti.Topology.Homotopy.MappingPath.Exact

/-!
# Acyclic maps on fundamental groups

An acyclic map `f : X → Y`, one whose homotopy fibres are acyclic spaces, induces a bijection on
path components and a surjection `π₁(X, x) → π₁(Y, f x)` with **perfect kernel** at every base
point `x`. No CW hypothesis is needed.

The argument runs through the exact homotopy sequence of the homotopy fibre `F` of `f`,

`π₂(Y) → π₁(F) → π₁(X) → π₁(Y) → π₀(F)`.

Since `F` is path-connected, `f` is `1`-connected, so it is bijective on path components and
surjective on fundamental groups. Since `H₁(F; ℤ) = 0`, the group `π₁(F)` is perfect, and so is its
image in `π₁(X)`, which is the kernel of `π₁(X) → π₁(Y)`.

The same sequence shows that **an acyclic map which is injective on fundamental groups is a weak
homotopy equivalence**. In that case `π₁(F)` is commutative, being a quotient of `π₂(Y)`, as well as
perfect, so it is trivial; a simply connected space with the homology of a point has trivial
homotopy groups by the Hurewicz theorem, and a map with weakly contractible homotopy fibres is a
weak homotopy equivalence. By Whitehead's theorem it is a homotopy equivalence when its source and
target have CW type. If `π₁(X)` is solvable, for instance commutative, then its only perfect
subgroup is the trivial one, so every acyclic map out of a path-connected `X` is a weak homotopy
equivalence.

## Main results

* `TauCeti.IsAcyclicSpace.isPerfect_fundamentalGroup`: the fundamental group of an acyclic space
  is perfect.
* `TauCeti.IsAcyclicSpace.subsingleton_homotopyGroup`: an acyclic space with trivial fundamental
  group is weakly contractible.
* `ContinuousMap.IsAcyclicMap.isNConnected_one`: acyclic maps are `1`-connected. In particular they
  are bijective on path components (`ContinuousMap.IsAcyclicMap.joined_iff`,
  `ContinuousMap.IsAcyclicMap.pathConnectedSpace_iff`).
* `ContinuousMap.IsAcyclicMap.surjective_fundamentalGroupMap`,
  `ContinuousMap.IsAcyclicMap.isPerfect_ker_fundamentalGroupMap`: acyclic maps are surjective on
  fundamental groups, with perfect kernel.
* `ContinuousMap.IsAcyclicMap.isWeakHomotopyEquivalence_iff`,
  `ContinuousMap.IsAcyclicMap.isWeakHomotopyEquivalence_iff_injective`: an acyclic map is a weak
  homotopy equivalence exactly when it is injective on fundamental groups; for a path-connected
  source, one base point suffices.
* `ContinuousMap.IsAcyclicMap.exists_homotopyEquiv_iff_injective`: between spaces of CW type, it is
  then a homotopy equivalence.
* `ContinuousMap.IsAcyclicMap.isWeakHomotopyEquivalence_of_isSolvable`: an acyclic map out of a
  path-connected space with solvable fundamental group is a weak homotopy equivalence.

## References

* C. Weibel, *The K-book*, Chapter IV, Definition 1.4 and Exercise 1.2.
* J.-C. Hausmann and D. Husemoller, *Acyclic maps*, Enseign. Math. (2) 25 (1979), 53–75.
* A. Hatcher, *Algebraic Topology*, Section 4.3, Exercise 16.
-/

public section

open scoped Topology Topology.Homotopy
open TauCeti

universe u

namespace TauCeti.IsAcyclicSpace

variable {X : Type u} [TopologicalSpace X] [h : IsAcyclicSpace X] (x : X)

/-- **The fundamental group of an acyclic space is perfect**, since its abelianization is
`H₁(X; ℤ) = 0`. -/
instance isPerfect_fundamentalGroup : Group.IsPerfect (FundamentalGroup X x) :=
  (HurewiczOne.isPerfect_fundamentalGroup_iff_isZero_singularHomology
    (X := _root_.TopCat.of X) x).2 <|
    ((_root_.TopCat.of X).isZero_singularHomology_ulift_iff.{u, 0} ℤ 1).2
      (h.isZero_singularHomology 0)

/-- **An acyclic space with trivial fundamental group is weakly contractible**, by the Hurewicz
theorem. -/
theorem subsingleton_homotopyGroup [Subsingleton (FundamentalGroup X x)] (n : ℕ) :
    Subsingleton (π_ n X x) :=
  have : Subsingleton (π_ 1 X x) := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  subsingleton_homotopyGroup_of_isZero_singularHomologyFunctor_ulift x
    (fun n ↦ ((_root_.TopCat.of X).isZero_singularHomology_ulift_iff.{u, 0} ℤ (n + 2)).2
      (h.isZero_singularHomology (n + 1))) n

end TauCeti.IsAcyclicSpace

namespace ContinuousMap.IsAcyclicMap

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-! ### Path components and the fundamental group -/

/-- **Acyclic maps are `1`-connected**: they are bijective on path components and surjective on
fundamental groups, because their homotopy fibres are path-connected. -/
theorem isNConnected_one (hf : f.IsAcyclicMap) : f.IsNConnected 1 := by
  refine (isNConnected_iff_forall_mappingPathFiber f 1).2 fun y ↦ ?_
  have := hf.isAcyclicSpace y
  refine ⟨inferInstance, fun e k hk ↦ ?_⟩
  obtain rfl : k = 0 := by lia
  exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).1 inferInstance

/-- An acyclic map is injective on path components: two points of the source are joined by a path
exactly when their images are. -/
theorem joined_iff (hf : f.IsAcyclicMap) {a b : X} : Joined (f a) (f b) ↔ Joined a b :=
  f.joined_iff_of_injective_homotopyGroupMap (hf.isNConnected_one.injective 0 one_pos a)

/-- The source of an acyclic map is path-connected exactly when its target is. -/
theorem pathConnectedSpace_iff (hf : f.IsAcyclicMap) :
    PathConnectedSpace X ↔ PathConnectedSpace Y :=
  hf.isNConnected_one.pathConnectedSpace_iff le_rfl

/-- **Acyclic maps are surjective on fundamental groups**, at every base point. -/
theorem surjective_fundamentalGroupMap (hf : f.IsAcyclicMap) (x : X) :
    Function.Surjective (FundamentalGroup.map f x) := by
  rw [← FundamentalGroup.mapOfEq_rfl, ← HomotopyGroup.surjective_map_iff_surjective_mapOfEq]
  exact hf.isNConnected_one.surjective 1 le_rfl x

/-- **The kernel of an acyclic map on fundamental groups is perfect**, at every base point: it is
the image of the fundamental group of the homotopy fibre, which is perfect. -/
theorem isPerfect_ker_fundamentalGroupMap (hf : f.IsAcyclicMap) (x : X) :
    Group.IsPerfect (FundamentalGroup.map f x).ker := by
  -- At every point of a homotopy fibre, the kernel is the range of a map from a perfect group.
  have key (y : Y) (e : MappingPathFiber f y) :
      Group.IsPerfect (FundamentalGroup.map f (MappingPathFiber.proj f y e)).ker := by
    have := hf.isAcyclicSpace y
    rw [← MappingPathFiber.range_fundamentalGroupMap_proj]
    exact .range _
  -- Every point `x` underlies a point of a homotopy fibre, the one with the constant path.
  have h := key (f x) (MappingPathFiber.ofFiber f (f x) ⟨x, rfl⟩)
  have hx : MappingPathFiber.proj f (f x) (MappingPathFiber.ofFiber f (f x) ⟨x, rfl⟩) = x := by
    simp
  rwa [hx] at h

/-! ### Acyclic maps that are injective on fundamental groups -/

/-- **An acyclic map is a weak homotopy equivalence exactly when it is injective on fundamental
groups.** -/
theorem isWeakHomotopyEquivalence_iff (hf : f.IsAcyclicMap) :
    f.IsWeakHomotopyEquivalence ↔ ∀ x, Function.Injective (FundamentalGroup.map f x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦
    (isWeakHomotopyEquivalence_iff_forall_mappingPathFiber f).2 fun y ↦ ?_⟩
  · rw [← FundamentalGroup.mapOfEq_rfl]
    exact (h.mapOfEq_bijective rfl).injective
  -- The fundamental group of the homotopy fibre is perfect and commutative, hence trivial.
  have := hf.isAcyclicSpace y
  refine ⟨inferInstance, fun e ↦ ?_⟩
  have := MappingPathFiber.isMulCommutative_fundamentalGroup_of_injective f e (h _)
  have := Group.IsPerfect.subsingleton_of_isMulCommutative (G := FundamentalGroup _ e)
  exact IsAcyclicSpace.subsingleton_homotopyGroup e

/-- **An acyclic map out of a path-connected space is a weak homotopy equivalence exactly when it
is injective on the fundamental group at one base point.** -/
theorem isWeakHomotopyEquivalence_iff_injective [PathConnectedSpace X] (hf : f.IsAcyclicMap)
    (x : X) : f.IsWeakHomotopyEquivalence ↔ Function.Injective (FundamentalGroup.map f x) :=
  hf.isWeakHomotopyEquivalence_iff.trans ⟨fun h ↦ h x, fun h x' ↦
    FundamentalGroup.map_injective_of_path f (PathConnectedSpace.somePath x x') h⟩

/-- **An acyclic map between spaces of CW type, with path-connected source, is a homotopy
equivalence exactly when it is injective on the fundamental group at one base point.** -/
theorem exists_homotopyEquiv_iff_injective [PathConnectedSpace X] [CWType X] [CWType Y]
    (hf : f.IsAcyclicMap) (x : X) :
    (∃ e : X ≃ₕ Y, e.toFun = f) ↔ Function.Injective (FundamentalGroup.map f x) := by
  rw [← isWeakHomotopyEquivalence_iff_exists_homotopyEquiv,
    hf.isWeakHomotopyEquivalence_iff_injective x]

/-- **An acyclic map out of a path-connected space with solvable fundamental group is a weak
homotopy equivalence**: a solvable group has no nontrivial perfect subgroup. -/
theorem isWeakHomotopyEquivalence_of_isSolvable [PathConnectedSpace X] (hf : f.IsAcyclicMap)
    (x : X) [Group.IsSolvable (FundamentalGroup X x)] : f.IsWeakHomotopyEquivalence := by
  refine (hf.isWeakHomotopyEquivalence_iff_injective x).2 ?_
  have := hf.isPerfect_ker_fundamentalGroupMap x
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra h
  have := (Subgroup.nontrivial_iff_ne_bot _).2 h
  exact Group.IsPerfect.not_isSolvable (G := (FundamentalGroup.map f x).ker) inferInstance

end ContinuousMap.IsAcyclicMap
