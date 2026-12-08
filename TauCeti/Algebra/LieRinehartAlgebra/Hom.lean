/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# Extensionality for morphisms of Lie–Rinehart algebras

A morphism of Lie–Rinehart algebras `LieRinehartAlgebra.Hom σ L₁ L₂` over a fixed algebra map `σ`
is determined by its underlying morphism of Lie algebras
(`LieRinehartAlgebra.Hom.toLieHom_injective`), hence by its values (`LieRinehartAlgebra.Hom.ext`).
-/

public section

namespace LieRinehartAlgebra.Hom

variable {R A₁ L₁ A₂ L₂ : Type*} [CommRing R]
  [CommRing A₁] [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁]
  [CommRing A₂] [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂]
  [Algebra R A₁] [LieAlgebra R L₁] [Algebra R A₂] [LieAlgebra R L₂]
  {σ : A₁ →ₐ[R] A₂}

/-- A morphism of Lie–Rinehart algebras is determined by its underlying morphism of Lie algebras. -/
theorem toLieHom_injective :
    Function.Injective (Hom.toLieHom : LieRinehartAlgebra.Hom σ L₁ L₂ → L₁ →ₗ⁅R⁆ L₂)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- A morphism of Lie–Rinehart algebras is determined by its values. -/
@[ext]
theorem ext {f g : LieRinehartAlgebra.Hom σ L₁ L₂} (h : ∀ x, f x = g x) : f = g :=
  toLieHom_injective (LieHom.ext h)

end LieRinehartAlgebra.Hom
