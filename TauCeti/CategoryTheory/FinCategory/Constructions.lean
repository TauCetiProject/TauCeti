/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Basic.Finite.Prod

/-!
# Constructions of finite categories

* `CategoryTheory.Functor.finite`: there are finitely many functors between two categories with
  finitely many morphisms.
* `CategoryTheory.finCategoryCodiscrete`: the codiscrete category on a finite type is finite. In
  particular this applies to the walking isomorphism `CategoryTheory.WalkingIso`.
-/

public section

namespace CategoryTheory

/-- There are finitely many functors between two categories with finitely many morphisms. -/
instance Functor.finite {J : Type*} [Category* J] {C : Type*} [Category* C]
    [Finite (Arrow J)] [Finite (Arrow C)] : Finite (J ⥤ C) :=
  Finite.of_injective (fun F (f : Arrow J) ↦ F.mapArrow.obj f) fun _ _ h ↦
    Arrow.functor_ext fun _ _ f ↦ congrFun h (Arrow.mk f)

/-- The codiscrete category on a finite type is a finite category. -/
instance finCategoryCodiscrete (X : Type) [Fintype X] : FinCategory (Codiscrete X) where
  fintypeObj := Fintype.ofEquiv X codiscreteEquiv.symm
  fintypeHom _ _ := inferInstanceAs (Fintype Unit)

end CategoryTheory
