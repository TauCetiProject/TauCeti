/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Additivity of fully faithful functors
-/

public section

namespace CategoryTheory.Functor

open Limits

/-- A fully faithful functor between preadditive categories is additive if its source has
binary biproducts, since the source preadditive structure is then unique. -/
theorem additive_of_full_faithful
    {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Full] [F.Faithful] :
    F.Additive := by
  have hF := Functor.FullyFaithful.ofFullyFaithful F
  exact Subsingleton.elim (Preadditive.ofFullyFaithful hF) ‹Preadditive C› ▸
    hF.additive_ofFullyFaithful

end CategoryTheory.Functor
