/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.Topology.Category.BasedTopologicalSpace.HomotopyGroup

/-!
# Homotopy groups of pointed simplicial sets

The geometric realization `|X|` of a pointed simplicial set `X` is a based space, based at the
point of the basepoint vertex (`TauCeti.PointedSSet.toBasedTopologicalSpace`). The homotopy groups
of `X` are the homotopy groups of this based space, so they need no Kan condition on `X`. Composing
with the homotopy-group functors of based spaces gives them as functors on pointed simplicial sets,
indexed as in Mathlib by the type `N` of cube directions: `π_N` as a functor to groups
(`TauCeti.PointedSSet.homotopyGroupFunctor`) and, when `N` has two distinct directions, to
commutative groups (`TauCeti.PointedSSet.homotopyCommGroupFunctor`).

Weak equivalences of simplicial sets are the maps whose realization is a weak homotopy
equivalence, so for finite `N` a based map whose underlying map is a weak equivalence induces
isomorphisms of all these groups. These functors are the levelwise invariants that prolong to the
homotopy pro-groups of pointed pro-simplicial sets.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Section I.11.
* D. C. Isaksen, *A model structure on the category of pro-simplicial sets*, Trans. Amer. Math.
  Soc. 353 (2001), §§4–6.
-/

public section

noncomputable section

open CategoryTheory Opposite HomotopicalAlgebra
open scoped Simplicial

universe u v

namespace TauCeti.PointedSSet

/-- The point of the geometric realization of a pointed simplicial set given by its basepoint
vertex. -/
def realizationPoint (X : PointedSSet.{u}) : |X.right| :=
  SSet.toTopPoint (X.point (op ⦋0⦌))

/-- The point of the realization is the point of the basepoint vertex. -/
theorem realizationPoint_def (X : PointedSSet.{u}) :
    X.realizationPoint = SSet.toTopPoint (X.point (op ⦋0⦌)) := (rfl)

/-- The realization of a based map preserves the points of the basepoints. -/
@[simp]
theorem toTop_map_right_realizationPoint {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    SSet.toTop.map f.right X.realizationPoint = Y.realizationPoint := by
  rw [realizationPoint_def, SSet.toTop_map_toTopPoint, app_point, realizationPoint_def]

/-- The geometric realization of a pointed simplicial set, as a based space at the point of the
basepoint vertex. -/
-- Exposed so that the homotopy groups of the realization can be read off as the homotopy groups
-- of `|X.right|` at `X.realizationPoint`.
@[expose]
def toBasedTopologicalSpace : PointedSSet.{u} ⥤ BasedTopologicalSpace.{u} where
  obj X := ⟨|X.right|, X.realizationPoint⟩
  map f := ⟨(SSet.toTop.map f.right).hom, toTop_map_right_realizationPoint f⟩
  map_id X := BasedTopologicalSpace.Hom.ext (by simp)
  map_comp f g := BasedTopologicalSpace.Hom.ext (by simp)

/-- The realization of a pointed simplicial set is `|X.right|`, based at `X.realizationPoint`. -/
@[simp]
theorem toBasedTopologicalSpace_obj (X : PointedSSet.{u}) :
    toBasedTopologicalSpace.obj X = ⟨|X.right|, X.realizationPoint⟩ := (rfl)

/-- The realization of a based map is the realization of its underlying map. -/
@[simp]
theorem toBasedTopologicalSpace_map_toContinuousMap {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    (toBasedTopologicalSpace.map f).toContinuousMap = (SSet.toTop.map f.right).hom := (rfl)

variable (N : Type v) [DecidableEq N]

/-- The homotopy group `π_N(|X|, x)` of a pointed simplicial set, the homotopy group of its
geometric realization at the point of the basepoint, as a functor to groups. -/
abbrev homotopyGroupFunctor [Nonempty N] : PointedSSet.{u} ⥤ GrpCat.{max u v} :=
  toBasedTopologicalSpace ⋙ BasedTopologicalSpace.homotopyGroupFunctor N

/-- The homotopy group `π_N(|X|, x)` of a pointed simplicial set, as a functor to commutative
groups when `N` has two distinct directions. -/
abbrev homotopyCommGroupFunctor [Nontrivial N] : PointedSSet.{u} ⥤ CommGrpCat.{max u v} :=
  toBasedTopologicalSpace ⋙ BasedTopologicalSpace.homotopyCommGroupFunctor N

open SSet.modelCategoryQuillen

/-- **Weak equivalences induce isomorphisms on `π_N`.** -/
instance isIso_homotopyGroupFunctor_map_of_weakEquivalence [Finite N] [Nonempty N]
    {X Y : PointedSSet.{u}} (f : X ⟶ Y) [WeakEquivalence f.right] :
    IsIso ((homotopyGroupFunctor N).map f) :=
  BasedTopologicalSpace.isIso_homotopyGroupFunctor_map_of_isWeakHomotopyEquivalence _
    ((SSet.modelCategoryQuillen.weakEquivalence_iff f.right).1 ‹_›)

/-- **Weak equivalences induce isomorphisms on the commutative groups `π_N`.** -/
instance isIso_homotopyCommGroupFunctor_map_of_weakEquivalence [Finite N] [Nontrivial N]
    {X Y : PointedSSet.{u}} (f : X ⟶ Y) [WeakEquivalence f.right] :
    IsIso ((homotopyCommGroupFunctor N).map f) :=
  BasedTopologicalSpace.isIso_homotopyCommGroupFunctor_map_of_isWeakHomotopyEquivalence _
    ((SSet.modelCategoryQuillen.weakEquivalence_iff f.right).1 ‹_›)

end TauCeti.PointedSSet
