/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Homotopy groups of pointed simplicial sets

The homotopy groups of a pointed simplicial set `X` are the homotopy groups of its geometric
realization `|X|` at the point of the basepoint vertex. They need no Kan condition on `X`.
This file packages them as functors on pointed simplicial sets: `π_{n+1}` as a functor to groups
(`TauCeti.PointedSSet.homotopyGroupFunctor`) and `π_{n+2}` as a functor to commutative groups
(`TauCeti.PointedSSet.homotopyCommGroupFunctor`).

Weak equivalences of simplicial sets are the maps whose realization is a weak homotopy
equivalence, so a based map whose underlying map is a weak equivalence induces isomorphisms of
all these groups. These functors are the levelwise invariants that prolong to the homotopy
pro-groups of pointed pro-simplicial sets.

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

universe u

namespace TauCeti.PointedSSet

/-- The point of the geometric realization of a pointed simplicial set given by its basepoint
vertex. -/
def realizationPoint (X : PointedSSet.{u}) : |X.right| :=
  SSet.toTopPoint (X.point (op ⦋0⦌))

/-- The realization of a based map preserves the points of the basepoints. -/
@[simp]
theorem toTop_map_right_realizationPoint {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    SSet.toTop.map f.right X.realizationPoint = Y.realizationPoint := by
  rw [realizationPoint, SSet.toTop_map_toTopPoint, app_point, realizationPoint]

/-- The `(n + 1)`-st homotopy group `π_{n+1}(|X|, x)` of a pointed simplicial set, the homotopy
group of its geometric realization at the point of the basepoint, as a functor to groups. -/
@[expose]
def homotopyGroupFunctor (n : ℕ) : PointedSSet.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (HomotopyGroup (Fin (n + 1)) |X.right| X.realizationPoint)
  map f := GrpCat.ofHom (HomotopyGroup.mapHom (SSet.toTop.map f.right).hom
    (toTop_map_right_realizationPoint f))
  map_id X := GrpCat.hom_ext <| MonoidHom.ext fun a ↦ by
    simpa using HomotopyGroup.map_id_apply a
  map_comp f g := GrpCat.hom_ext <| MonoidHom.ext fun a ↦ by
    simp [HomotopyGroup.mapHom_apply]

/-- The group `π_{n+1}` of a pointed simplicial set is the homotopy group of its realization. -/
@[simp]
theorem homotopyGroupFunctor_obj (n : ℕ) (X : PointedSSet.{u}) :
    (homotopyGroupFunctor n).obj X =
      GrpCat.of (HomotopyGroup (Fin (n + 1)) |X.right| X.realizationPoint) := (rfl)

/-- A based map acts on `π_{n+1}` by the map its realization induces on homotopy groups. -/
@[simp]
theorem homotopyGroupFunctor_map_hom_apply (n : ℕ) {X Y : PointedSSet.{u}} (f : X ⟶ Y)
    (a : HomotopyGroup (Fin (n + 1)) |X.right| X.realizationPoint) :
    ((homotopyGroupFunctor n).map f).hom a =
      HomotopyGroup.map (SSet.toTop.map f.right).hom (toTop_map_right_realizationPoint f) a :=
  (rfl)

/-- The `(n + 2)`-nd homotopy group `π_{n+2}(|X|, x)` of a pointed simplicial set, as a functor to
commutative groups. -/
@[expose]
def homotopyCommGroupFunctor (n : ℕ) : PointedSSet.{u} ⥤ CommGrpCat.{u} where
  obj X := CommGrpCat.of (HomotopyGroup (Fin (n + 2)) |X.right| X.realizationPoint)
  map f := CommGrpCat.ofHom (HomotopyGroup.mapHom (SSet.toTop.map f.right).hom
    (toTop_map_right_realizationPoint f))
  map_id X := CommGrpCat.hom_ext <| MonoidHom.ext fun a ↦ by
    simpa using HomotopyGroup.map_id_apply a
  map_comp f g := CommGrpCat.hom_ext <| MonoidHom.ext fun a ↦ by
    simp [HomotopyGroup.mapHom_apply]

/-- The commutative group `π_{n+2}` of a pointed simplicial set is the homotopy group of its
realization. -/
@[simp]
theorem homotopyCommGroupFunctor_obj (n : ℕ) (X : PointedSSet.{u}) :
    (homotopyCommGroupFunctor n).obj X =
      CommGrpCat.of (HomotopyGroup (Fin (n + 2)) |X.right| X.realizationPoint) := (rfl)

/-- A based map acts on `π_{n+2}` by the map its realization induces on homotopy groups. -/
@[simp]
theorem homotopyCommGroupFunctor_map_hom_apply (n : ℕ) {X Y : PointedSSet.{u}} (f : X ⟶ Y)
    (a : HomotopyGroup (Fin (n + 2)) |X.right| X.realizationPoint) :
    ((homotopyCommGroupFunctor n).map f).hom a =
      HomotopyGroup.map (SSet.toTop.map f.right).hom (toTop_map_right_realizationPoint f) a :=
  (rfl)

open SSet.modelCategoryQuillen

/-- A based map whose realization is a weak homotopy equivalence induces bijections of the
homotopy groups of the realizations at the basepoints, in every degree. -/
theorem bijective_homotopyGroup_map_of_weakEquivalence (N : Type*) [Finite N]
    {X Y : PointedSSet.{u}} (f : X ⟶ Y) [WeakEquivalence f.right] :
    Function.Bijective (HomotopyGroup.map (N := N) (SSet.toTop.map f.right).hom
      (toTop_map_right_realizationPoint f)) :=
  (HomotopyGroup.bijective_map_congr rfl rfl _).1
    (((SSet.modelCategoryQuillen.weakEquivalence_iff f.right).1 ‹_›).map_bijective N
      X.realizationPoint)

/-- **Weak equivalences induce isomorphisms on `π_{n+1}`.** -/
instance isIso_homotopyGroupFunctor_map_of_weakEquivalence (n : ℕ) {X Y : PointedSSet.{u}}
    (f : X ⟶ Y) [WeakEquivalence f.right] : IsIso ((homotopyGroupFunctor n).map f) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homotopyGroup_map_of_weakEquivalence (Fin (n + 1)) f)

/-- **Weak equivalences induce isomorphisms on `π_{n+2}`.** -/
instance isIso_homotopyCommGroupFunctor_map_of_weakEquivalence (n : ℕ) {X Y : PointedSSet.{u}}
    (f : X ⟶ Y) [WeakEquivalence f.right] : IsIso ((homotopyCommGroupFunctor n).map f) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homotopyGroup_map_of_weakEquivalence (Fin (n + 2)) f)

end TauCeti.PointedSSet
