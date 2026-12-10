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

/-- The underlying module of a point representation over a ring is an additive group. -/
instance (V : PointRepresentationCat.{u, v, w} R H) : AddCommGroup V :=
  Module.addCommMonoidToAddCommGroup R

/-- Addition of equivariant maps makes natural point representations a preadditive category. -/
instance preadditive : Preadditive (PointRepresentationCat.{u, v, w} R H) :=
  .ofFullyFaithful (toComoduleFullyFaithful R H)

/-- Recovering the comodule of a natural point representation preserves addition. -/
instance : (toComodule.{u, v, w} R H).Additive :=
  (toComoduleFullyFaithful R H).additive_ofFullyFaithful

variable {R H}

/-- The sum of equivariant maps is the sum of their underlying linear maps. -/
@[simp]
theorem toLinearMap_add {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := by
  exact congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_add (f := f) (g := g))

/-- The zero equivariant map has zero underlying linear map. -/
@[simp]
theorem toLinearMap_zero (V W : PointRepresentationCat.{u, v, w} R H) :
    (0 : V ⟶ W).toLinearMap = 0 := by
  exact congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_zero V W)

/-- Forget a natural point representation to its underlying module over the base ring. -/
instance hasForgetToModule :
    HasForget₂ (PointRepresentationCat.{u, v, w} R H) (ModuleCat.{w} R) where
  forget₂ :=
    { obj V := ModuleCat.of R V
      map f := ModuleCat.ofHom f.toLinearMap }

/-- The module forgetful functor sends a morphism to its underlying linear map. -/
@[simp]
theorem forget₂_moduleCat_map {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    (forget₂ _ (ModuleCat.{w} R)).map f = ModuleCat.ofHom f.toLinearMap := (rfl)

/-- Forgetting a point representation to its underlying module is additive. -/
instance : (forget₂ (PointRepresentationCat.{u, v, w} R H) (ModuleCat.{w} R)).Additive where
  map_add := by
    intros
    apply ModuleCat.hom_ext
    exact toLinearMap_add _ _

end TauCeti.PointRepresentationCat
