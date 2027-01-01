/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Evaluations jointly reflect isomorphisms

A morphism of functors `J ⥤ C` is an isomorphism as soon as all its components are. In terms of
Mathlib's `CategoryTheory.JointlyReflectIsomorphisms`, the evaluation functors
`(evaluation J C).obj j : (J ⥤ C) ⥤ C` jointly reflect isomorphisms
(`CategoryTheory.jointlyReflectIsomorphisms_evaluation`).
-/

public section

namespace CategoryTheory

/-- The evaluation functors `(J ⥤ C) ⥤ C` at the objects of `J` jointly reflect isomorphisms. -/
lemma jointlyReflectIsomorphisms_evaluation (J C : Type*) [Category* J] [Category* C] :
    JointlyReflectIsomorphisms fun j : J ↦ (evaluation J C).obj j where
  isIso f h := (NatTrans.isIso_iff_isIso_app f).2 h

end CategoryTheory
