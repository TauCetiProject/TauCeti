/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Opposites

/-!
# Opposite constructions for isomorphisms of categories

Constructs the opposite variants `op`, `unop`, `rightOp`, and `leftOp` for
`CategoryTheory.IsoCat`, mirroring the corresponding operations on equivalences of
categories.

This file builds on Fernando Chu's strict category isomorphism API `IsoCat` and
Stephen Morgan and Kim Morrison's opposite-category API in Mathlib.
-/

@[expose] public section

namespace CategoryTheory.IsoCat

open CategoryTheory Opposite

variable {C : Type*} {D : Type*} [Category* C] [Category* D]

/-- An isomorphism of categories induces an isomorphism between the opposite categories. -/
@[simps]
def op (e : IsoCat C D) : IsoCat Cᵒᵖ Dᵒᵖ where
  functor := e.functor.op
  inverse := e.inverse.op
  -- Uses (F ⋙ G).op = F.op ⋙ G.op and (𝟭 _).op = 𝟭 _.
  unit_eq := congrArg Functor.op e.unit_eq
  -- Uses (F ⋙ G).op = F.op ⋙ G.op and (𝟭 _).op = 𝟭 _.
  counit_eq := congrArg Functor.op e.counit_eq

/-- An isomorphism between opposite categories induces an isomorphism between the original
categories. -/
@[simps]
def unop (e : IsoCat Cᵒᵖ Dᵒᵖ) : IsoCat C D where
  functor := e.functor.unop
  inverse := e.inverse.unop
  -- Uses (F ⋙ G).unop = F.unop ⋙ G.unop and (𝟭 _).unop = 𝟭 _.
  unit_eq := congrArg Functor.unop e.unit_eq
  -- Uses (F ⋙ G).unop = F.unop ⋙ G.unop and (𝟭 _).unop = 𝟭 _.
  counit_eq := congrArg Functor.unop e.counit_eq

/-- An isomorphism between `Cᵒᵖ` and `D` induces an isomorphism between `C` and `Dᵒᵖ`. -/
@[simps]
def rightOp (e : IsoCat Cᵒᵖ D) : IsoCat C Dᵒᵖ where
  functor := e.functor.rightOp
  inverse := e.inverse.leftOp
  -- Uses (F ⋙ G).unop = F.rightOp ⋙ G.leftOp and (𝟭 _).unop = 𝟭 _.
  unit_eq := congrArg Functor.unop e.unit_eq
  -- Uses (F ⋙ G).op = F.leftOp ⋙ G.rightOp and (𝟭 _).op = 𝟭 _.
  counit_eq := congrArg Functor.op e.counit_eq

/-- An isomorphism between `C` and `Dᵒᵖ` induces an isomorphism between `Cᵒᵖ` and `D`. -/
@[simps]
def leftOp (e : IsoCat C Dᵒᵖ) : IsoCat Cᵒᵖ D where
  functor := e.functor.leftOp
  inverse := e.inverse.rightOp
  -- Uses (F ⋙ G).op = F.leftOp ⋙ G.rightOp and (𝟭 _).op = 𝟭 _.
  unit_eq := congrArg Functor.op e.unit_eq
  -- Uses (F ⋙ G).unop = F.rightOp ⋙ G.leftOp and (𝟭 _).unop = 𝟭 _.
  counit_eq := congrArg Functor.unop e.counit_eq

end CategoryTheory.IsoCat
