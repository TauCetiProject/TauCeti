/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Transfer

import all TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence

/-!
# Additive structure on natural point representations

Equivariant linear maps between natural point representations form an additive group.
The point-representation--comodule equivalence transports this structure from comodules;
addition and zero are the usual operations on underlying linear maps. Both the comodule
functor and the forgetful functor to modules are additive. These structures let coefficient
sequences and cohomology be expressed directly on natural representations of an affine group.

No flatness or finite-generation hypothesis is required.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.PointRepresentationCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [CommRing H] [HopfAlgebra R H]

/-- Addition of equivariant maps makes natural point representations a preadditive category. -/
instance preadditive : Preadditive (PointRepresentationCat.{u, v, w} R H) :=
  .ofFullyFaithful (toComoduleFullyFaithful R H)

/-- Recovering the comodule of a natural point representation preserves addition. -/
instance : (toComodule.{u, v, w} R H).Additive :=
  (toComoduleFullyFaithful R H).additive_ofFullyFaithful

variable {R H}

/-- Forgetting the comodule of a point-representation map retains its underlying function. -/
theorem forget₂_map_toComodule_map_coe {V W : PointRepresentationCat.{u, v, w} R H}
    (f : V ⟶ W) :
    HEq (⇑((forget₂ (ComoduleCat R H) (ModuleCat R)).map ((toComodule R H).map f)).hom)
      (⇑f) := by
  rw [ComoduleCat.forget₂_moduleCat_map]
  exact heq_of_eq (congrArg DFunLike.coe (eq_of_heq (toComodule_map_toLinearMap R H f)))

/-- The sum of equivariant maps is the sum of their underlying linear maps. -/
@[simp]
theorem toLinearMap_add {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by
  exact (congrArg Comodule.Hom.toLinearMap
    ((toComodule R H).map_add (f := f) (g := g))).trans (ComoduleCat.toLinearMap_add R H _ _)

/-- The zero equivariant map has zero underlying linear map. -/
@[simp]
theorem toLinearMap_zero (V W : PointRepresentationCat.{u, v, w} R H) :
    (0 : V ⟶ W).toLinearMap = 0 := by
  exact (congrArg Comodule.Hom.toLinearMap
    ((toComodule R H).map_zero V W)).trans (ComoduleCat.toLinearMap_zero R H _ _)

/-- Negation of equivariant maps is negation of their underlying linear maps. -/
@[simp]
theorem toLinearMap_neg {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    (-f).toLinearMap = -f.toLinearMap := by
  exact (congrArg Comodule.Hom.toLinearMap
    ((toComodule R H).map_neg (f := f))).trans (ComoduleCat.toLinearMap_neg R H _)

/-- Subtraction of equivariant maps is subtraction of their underlying linear maps. -/
@[simp]
theorem toLinearMap_sub {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := by
  exact (congrArg Comodule.Hom.toLinearMap
    ((toComodule R H).map_sub (f := f) (g := g))).trans (ComoduleCat.toLinearMap_sub R H _ _)

/-- Forgetting a point representation to its underlying module is additive. -/
instance : (forget₂ (PointRepresentationCat.{u, v, w} R H) (ModuleCat.{w} R)).Additive where
  map_add := by
    intros
    apply ModuleCat.hom_ext
    exact toLinearMap_add _ _

end TauCeti.PointRepresentationCat
