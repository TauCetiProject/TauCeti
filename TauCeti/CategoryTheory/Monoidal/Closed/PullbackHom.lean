/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Pullback-hom projections expressed using the curried internal hom
-/

public section

namespace CategoryTheory.Functor.PullbackObjObj

open MonoidalClosed

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
variable {X Y : C}

/-- The first projection of the pullback-hom comparison after precomposition. -/
@[reassoc]
lemma comp_π_ihom_fst {A B Z : C} {i : A ⟶ B} {p : X ⟶ Y}
    (P : internalHom.PullbackObjObj i p) (k : Z ⟶ (ihom B).obj X) :
    (k ≫ P.π) ≫ P.fst = k ≫ (pre i).app X :=
  (Category.assoc k P.π P.fst).trans (congrArg (k ≫ ·) P.π_fst)

/-- The second projection of the pullback-hom comparison after precomposition. -/
@[reassoc]
lemma comp_π_ihom_snd {A B Z : C} {i : A ⟶ B} {p : X ⟶ Y}
    (P : internalHom.PullbackObjObj i p) (k : Z ⟶ (ihom B).obj X) :
    (k ≫ P.π) ≫ P.snd = k ≫ (ihom B).map p :=
  (Category.assoc k P.π P.snd).trans (congrArg (k ≫ ·) P.π_snd)

end CategoryTheory.Functor.PullbackObjObj
