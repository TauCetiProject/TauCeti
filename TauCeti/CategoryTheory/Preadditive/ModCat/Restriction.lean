/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

/-!
# Restricting modules along an additive equivalence

An additive equivalence `e : S ≌ C` of preadditive categories induces equivalences
`CategoryTheory.Equivalence.restrictModCatLeft` and
`CategoryTheory.Equivalence.restrictModCatRight` from left and right `C`-modules to left and right
`S`-modules, given by precomposition with `e`.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type*} [Category* S] [Preadditive S]
  (e : S ≌ C) [e.functor.Additive]

/-- Restriction of left `C`-modules to left `S`-modules along an additive equivalence
`e : S ≌ C`. -/
@[expose] noncomputable def restrictModCatLeft : TauCeti.ModCat.{w} C ≌ TauCeti.ModCat.{w} S :=
  have : e.op.functor.Additive := Functor.op_additive e.functor
  e.op.additiveCongrLeft.symm

/-- Restriction of right `C`-modules to right `S`-modules along an additive equivalence
`e : S ≌ C`. -/
@[expose] noncomputable def restrictModCatRight : TauCeti.ModCat.{w} Cᵒᵖ ≌ TauCeti.ModCat.{w} Sᵒᵖ :=
  have : e.op.op.functor.Additive := Functor.op_additive e.functor.op
  e.op.op.additiveCongrLeft.symm

end CategoryTheory.Equivalence
