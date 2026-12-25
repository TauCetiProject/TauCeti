/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter

/-!
# The reflection of a character and a cocharacter with pairing two

Let `X` be the character group of a diagonalizable group, `α : X` a character and
`ψ : X → ℤ` a cocharacter with `⟨α, ψ⟩ = 2`. Then `χ ↦ χ / α ^ ⟨χ, ψ⟩` is an involution of `X`, the
reflection that sends `α` to `α⁻¹` and fixes the characters that pair to zero with `ψ`. In additive
notation it is `χ ↦ χ - ⟨χ, ψ⟩ α`, Mathlib's `Module.reflection` on the `ℤ`-module `Additive X`.

## Main declarations

* `TauCeti.DiagonalizableGroup.reflection`: the reflection, as an automorphism of `X`.
* `TauCeti.DiagonalizableGroup.reflection_apply` and
  `TauCeti.DiagonalizableGroup.reflection_symm`: its formula, and that it is an involution.
* `TauCeti.DiagonalizableGroup.ofAdd_div_zpow_pairing`: the formula in additive notation.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix C.
-/

public section

namespace TauCeti.DiagonalizableGroup

variable {X : Type*} [CommGroup X] {α : X} {ψ : X →* Multiplicative ℤ}

/-- The reflection `χ ↦ χ / α ^ ⟨χ, ψ⟩` of the character group, for a character `α` and a
cocharacter `ψ` with `⟨α, ψ⟩ = 2`. -/
noncomputable def reflection (h : pairing α ψ = 2) : MulAut X :=
  MulEquiv.toAdditive.symm (Module.reflection (x := Additive.ofMul α)
    (f := (MonoidHom.toAdditiveLeft ψ).toIntLinearMap)
      (by simpa [pairing_def] using h)).toAddEquiv

/-- The reflection sends `χ` to `χ / α ^ ⟨χ, ψ⟩`. -/
theorem reflection_apply (h : pairing α ψ = 2) (χ : X) :
    reflection h χ = χ / α ^ pairing χ ψ := by
  simp [reflection, Module.reflection_apply, pairing_def]

/-- The reflection is its own inverse. -/
@[simp]
theorem reflection_symm (h : pairing α ψ = 2) : (reflection h).symm = reflection h := by
  ext χ
  simp [reflection]

/-- The formula `χ / α ^ ⟨χ, ψ⟩` of the reflection in additive notation, for the character group of
an additive group `M` and the cocharacter given by an additive map `c : M → ℤ`. -/
theorem ofAdd_div_zpow_pairing {M : Type*} [AddCommGroup M] (α χ : M) (c : M →+ ℤ) :
    Multiplicative.ofAdd χ / Multiplicative.ofAdd α ^
        pairing (Multiplicative.ofAdd χ) c.toMultiplicative =
      Multiplicative.ofAdd (χ - c χ • α) := by
  rw [pairing_def, ofAdd_sub, ofAdd_zsmul]
  simp

end TauCeti.DiagonalizableGroup
