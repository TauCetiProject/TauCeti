/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TauCeti.Algebra.Category.EquivariantModuleCat.Abelian

/-!
# Finite-dimensional spaces of equivariant maps

For an algebra finite over a field, equivariant maps between finite modules form
a finite-dimensional vector space over that field when the action commutes with scalars.
-/

public section

open CategoryTheory

namespace TauCeti.EquivariantModuleCat

universe v

variable {k A Γ : Type*} [Field k] [Ring A] [Algebra k A] [Monoid Γ]
  [MulSemiringAction Γ A] [SMulCommClass Γ k A]

/-- Equivariant maps between finite modules over a finite-dimensional algebra form
a finite-dimensional space over the base field. -/
instance finite_hom [Module.Finite k A] (X Y : EquivariantModuleCat.{v} A Γ)
    [Module.Finite A X] [Module.Finite A Y] : Module.Finite k (X ⟶ Y) := by
  let := Module.compHom X (algebraMap k A)
  let := Module.compHom Y (algebraMap k A)
  let : IsScalarTower k A X := IsScalarTower.of_compHom k A X
  let : IsScalarTower k A Y := IsScalarTower.of_compHom k A Y
  let : Module.Finite k X := Module.Finite.trans A X
  let : Module.Finite k Y := Module.Finite.trans A Y
  let j : (X ⟶ Y) →ₗ[k] (X →ₗ[k] Y) :=
    { toFun := fun g ↦ g.hom.restrictScalars k
      map_add' := fun g h ↦ by
        ext t
        simp only [add_hom, LinearMap.restrictScalars_apply, LinearMap.add_apply]
      map_smul' := fun c g ↦ by
        ext t
        simp only [LinearMap.restrictScalars_apply, smul_hom_apply, RingHom.id_apply,
          LinearMap.smul_apply, algebraMap_smul] }
  exact Module.Finite.of_injective j fun _ _ h ↦ hom_ext (LinearMap.restrictScalars_injective k h)

end TauCeti.EquivariantModuleCat
