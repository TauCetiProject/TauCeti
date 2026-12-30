/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.EquivariantModuleCat.Abelian

/-!
# Finite-dimensional spaces of equivariant maps

For an algebra finite over a field, equivariant maps between finite modules form
a finite-dimensional vector space over that field when the action commutes with scalars.
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace TauCeti.EquivariantModuleCat

universe v

variable {k A Γ : Type*} [Field k] [Ring A] [Algebra k A] [Monoid Γ]
  [MulSemiringAction Γ A] [SMulCommClass Γ k A]

/-- Equivariant maps between finite modules over a finite-dimensional algebra form
a finite-dimensional space over the base field. -/
instance finite_hom [Module.Finite k A] (X Y : EquivariantModuleCat.{v} A Γ)
    [Module.Finite A X] [Module.Finite A Y] : Module.Finite k (X ⟶ Y) := by
  let : Module.Finite A ((forget A Γ).obj X) := inferInstanceAs (Module.Finite A X)
  let : Module.Finite A ((forget A Γ).obj Y) := inferInstanceAs (Module.Finite A Y)
  have : Module.Finite k ((forget A Γ).obj X ⟶ (forget A Γ).obj Y) :=
    ModuleCat.finite_hom_of_finite (R := k) ((forget A Γ).obj X) ((forget A Γ).obj Y)
  exact Module.Finite.of_injective ((forget A Γ).mapLinearMap k (X := X) (Y := Y))
    (forget A Γ).map_injective

end TauCeti.EquivariantModuleCat
