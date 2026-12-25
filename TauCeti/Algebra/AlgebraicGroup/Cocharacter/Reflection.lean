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
* `TauCeti.DiagonalizableGroup.reflection_apply`, `TauCeti.DiagonalizableGroup.reflection_symm` and
  `TauCeti.DiagonalizableGroup.reflection_inv`: its formula, and that it is an involution.
* `TauCeti.DiagonalizableGroup.reflection_apply_self` and
  `TauCeti.DiagonalizableGroup.reflection_apply_of_pairing_eq_zero`: it sends `α` to `α⁻¹` and fixes
  the characters that pair to zero with `ψ`.
* `TauCeti.DiagonalizableGroup.pairing_ofAdd_toMultiplicative`: the pairing in additive notation.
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

/-- The reflection sends `α` to `α⁻¹`. -/
@[simp]
theorem reflection_apply_self (h : pairing α ψ = 2) : reflection h α = α⁻¹ := by
  rw [reflection_apply, h, zpow_ofNat, pow_two, div_mul_cancel_left]

/-- The reflection fixes the characters that pair to zero with `ψ`. -/
theorem reflection_apply_of_pairing_eq_zero (h : pairing α ψ = 2) {χ : X}
    (hχ : pairing χ ψ = 0) : reflection h χ = χ := by
  rw [reflection_apply, hχ, zpow_zero, div_one]

/-- The reflection is its own inverse equivalence. -/
@[simp]
theorem reflection_symm (h : pairing α ψ = 2) : (reflection h).symm = reflection h := by
  ext χ
  simp [reflection]

/-- The reflection is its own inverse in the automorphism group of `X`. -/
@[simp]
theorem reflection_inv (h : pairing α ψ = 2) : (reflection h)⁻¹ = reflection h :=
  reflection_symm h

/-- The pairing in additive notation, for the character group of an additive group `M`: the
cocharacter given by an additive map `c : M → ℤ` pairs with the character `χ` to `c χ`. -/
@[simp]
theorem pairing_ofAdd_toMultiplicative {M : Type*} [AddCommGroup M] (χ : M) (c : M →+ ℤ) :
    pairing (Multiplicative.ofAdd χ) c.toMultiplicative = c χ := by
  simp [pairing_def]

/-- The formula `χ / α ^ ⟨χ, ψ⟩` of the reflection in additive notation, for the character group of
an additive group `M` and the cocharacter given by an additive map `c : M → ℤ`. -/
theorem ofAdd_div_zpow_pairing {M : Type*} [AddCommGroup M] (α χ : M) (c : M →+ ℤ) :
    Multiplicative.ofAdd χ / Multiplicative.ofAdd α ^
        pairing (Multiplicative.ofAdd χ) c.toMultiplicative =
      Multiplicative.ofAdd (χ - c χ • α) := by
  rw [pairing_ofAdd_toMultiplicative, ofAdd_sub, ofAdd_zsmul]

end TauCeti.DiagonalizableGroup
