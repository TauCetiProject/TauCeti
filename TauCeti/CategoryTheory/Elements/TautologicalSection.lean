/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements

/-!
# The tautological section on a category of elements

For a set-valued functor `X : C ⥤ Type w` with projection
`π := Functor.Elements.π X : X.Elements ⥤ C`, the tautological section
`CategoryTheory.Functor.tautologicalSection X : const pt ⟶ π ⋙ X` sends the unique point over
`(c, x) : X.Elements` to `x : X.obj c`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/TorsionTheories.lean` (declaration `New.Variety.tautologicalSection`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary categories and
  universe levels.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- The tautological section `(c, x) ↦ x` of `Functor.Elements.π X ⋙ X` from the constant
one-point functor on `X.Elements`. -/
def tautologicalSection : (Functor.const X.Elements).obj PUnit.{w + 1} ⟶ Elements.π X ⋙ X where
  app a := TypeCat.ofHom fun _ ↦ a.val
  naturality _ _ f := by
    ext
    exact f.map_val.symm

/-- Evaluating `tautologicalSection X` at `(c, x)` returns `x`. -/
@[simp]
lemma tautologicalSection_app_apply (a : X.Elements) (p : PUnit.{w + 1}) :
    (show PUnit.{w + 1} ⟶ X.obj a.obj from (tautologicalSection X).app a) p = a.val := by
  rfl

end CategoryTheory.Functor
