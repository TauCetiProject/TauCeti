/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.AffineSpace
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Category.Ring.Units

/-!
# The coordinate of `𝔸¹ ∖ 0` as a unit

On commutative `k`-algebras, the coordinate of a point of `𝔸¹ ∖ 0` (the unimodular vectors of
length one) is a unit (`TauCeti.CommAlgCat.isUnit_of_mem_unimodular_one`). It gives a map
`ℤ[𝔸¹ ∖ 0] ⟶ 𝔾_m` from the free abelian functor on `𝔸¹ ∖ 0` to the units, written additively.

## Main definitions and statements

* `TauCeti.CommAlgCat.unimodularCoordUnits`: the map `ℤ[𝔸¹ ∖ 0] ⟶ 𝔾_m`, determined on generators
  by `unimodularCoordUnits_app_freeMk`: `[v] ↦ v 0`.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti.CommAlgCat

variable (k : Type u) [CommRing k]

/-- The coordinate `ℤ[𝔸¹ ∖ 0] ⟶ 𝔾_m`, sending a generator `[v]` to the unit `v 0`. -/
def unimodularCoordUnits :
    (unimodular.{u, 0, u} k (Fin 1)).toFunctor ⋙ AddCommGrpCat.free ⟶
      forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} ⋙ CommRingCat.additiveUnits where
  app _ := AddCommGrpCat.freeDesc fun v ↦
    Additive.ofMul (isUnit_of_mem_unimodular_one k v.property).unit
  naturality _ _ f :=
    AddCommGrpCat.freeDesc_naturality (F := (unimodular.{u, 0, u} k (Fin 1)).toFunctor)
      (H := forget₂ (_root_.CommAlgCat.{u} k) CommRingCat.{u} ⋙ CommRingCat.additiveUnits)
      (fun _ v ↦ Additive.ofMul (isUnit_of_mem_unimodular_one k v.property).unit) f fun v ↦
        Additive.toMul.injective (Units.ext (unimodular_toFunctor_map_apply k f v 0))

/-- `unimodularCoordUnits` sends a generator `[v]` to the unit `v 0`. -/
theorem unimodularCoordUnits_app_freeMk (A : _root_.CommAlgCat.{u} k)
    (v : (unimodular.{u, 0, u} k (Fin 1)).toFunctor.obj A) :
    (unimodularCoordUnits k).app A (AddCommGrpCat.freeMk v) =
      Additive.ofMul (isUnit_of_mem_unimodular_one k v.property).unit :=
  AddCommGrpCat.freeDesc_apply _ v

end TauCeti.CommAlgCat

end
