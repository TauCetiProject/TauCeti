/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange

/-!
# Underlying modules of base changes

Forgetting the algebra structure commutes with extension of scalars.
-/

public section

open CategoryTheory

universe u

namespace CommAlgCat

/-- Extending scalars on algebras and then forgetting to modules agrees naturally with
extending scalars on the underlying modules. -/
noncomputable def extendScalarsForgetIso (R S : Type u) [CommRing R] [CommRing S]
    [alg : Algebra R S] :
    extendScalars.{u, u, u} R S ⋙ forget₂ _ (AlgCat S) ⋙ forget₂ _ (ModuleCat S) ≅
      (forget₂ _ (AlgCat R) ⋙ forget₂ _ (ModuleCat R)) ⋙
        ModuleCat.extendScalars (algebraMap R S) := by
  -- For the algebra induced by a ring map, both functors use the same tensor product
  -- and tensor each morphism with the identity on the new base.
  rw [← toAlgebra_algebraMap (R := R) (S := S)]
  exact Iso.refl _

end CommAlgCat
