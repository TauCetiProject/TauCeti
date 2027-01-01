/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.QuadraticCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

/-!
# Local components of the quadratic Hecke character

For a quadratic extension of number fields `E/F`, the finite and infinite components of
`quadraticHeckeCharacter F E` are the complex realizations of the local norm characters.

The arithmetic input is global reciprocity (Milne, *Class Field Theory*, Chapter V,
Proposition 5.2 and Theorem 5.3).
-/

public section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField GlobalNumberFields
open scoped TensorProduct

variable (F : Type) [Field F] [NumberField F]

variable (E : Type) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- At a finite place the quadratic Hecke character evaluates the local norm character in
the complex units. -/
@[simp↓]
theorem finiteComponent_quadraticHeckeCharacter_apply (v : HeightOneSpectrum (𝓞 F))
    (x : (v.adicCompletion F)ˣ) :
    (quadraticHeckeCharacter F E).finiteComponent v x =
      Units.map (Int.castRingHom ℂ).toMonoidHom
        (normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) x) := by
  have := NumberField.of_module_finite F E
  rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
    quadraticHeckeCharacter_apply, quadraticIdeleClassCharacter_mk,
    quadraticIdeleCharacter_ofAdicCompletion]

/-- At an infinite place the quadratic Hecke character evaluates the local norm character in
the complex units. -/
@[simp↓]
theorem infiniteComponent_quadraticHeckeCharacter_apply (w : InfinitePlace F)
    (x : w.Completionˣ) :
    (quadraticHeckeCharacter F E).infiniteComponent w x =
      Units.map (Int.castRingHom ℂ).toMonoidHom
        (normCharacter w.Completion (w.Completion ⊗[F] E) x) := by
  have := NumberField.of_module_finite F E
  rw [HeckeCharacter.infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply,
    quadraticHeckeCharacter_apply, quadraticIdeleClassCharacter_mk,
    quadraticIdeleCharacter_ofCompletion]

end TauCeti.ClassFieldTheory
