/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.MulChar.Basic

/-!
# The Galois action on complex characters

The values of a multiplicative character `χ` of a monoid with finitely many units are `0` and
roots of unity, hence algebraic integers (`MulChar.isIntegral_apply`). So they lie in the field
`ℚᵃˡᵍ = algebraicClosure ℚ ℂ` of algebraic numbers in `ℂ`, and an automorphism `σ` of `ℚᵃˡᵍ` acts on
complex characters through their values: `(σ • χ)(a) = σ(χ(a))`. This is an action by group
automorphisms. It is defined by `σ` alone, not by a choice of an extension of `σ` to `ℂ`; every
such extension `τ` gives the same character `τ ∘ χ` (`MulChar.smul_eq_ringHomComp`).

## Main definitions

* `MulChar.instMulDistribMulActionAlgEquivAlgebraicClosure`: the action of `ℚᵃˡᵍ ≃ₐ[ℚ] ℚᵃˡᵍ` on the
  complex characters of a monoid with finitely many units.

## Main results

* `MulChar.apply_mem_algebraicClosure`: the values of a complex character are algebraic.
* `MulChar.smul_apply`: `(σ • χ)(a) = σ(χ(a))`.
* `MulChar.smul_eq_ringHomComp`: `σ • χ = τ ∘ χ` for every ring endomorphism `τ` of `ℂ`
  extending `σ`.
-/

public section

namespace MulChar

variable {M : Type*} [CommMonoid M] [Finite Mˣ]

/-- The values of a complex character of a monoid with finitely many units are algebraic. -/
theorem apply_mem_algebraicClosure (χ : MulChar M ℂ) (a : M) : χ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr ((χ.isIntegral_apply a).tower_top (A := ℚ)).isAlgebraic

/-- **The Galois action on complex characters.** An automorphism `σ` of the algebraic numbers
`ℚᵃˡᵍ ⊆ ℂ` acts on a character of a monoid with finitely many units through its values, which are
algebraic. -/
noncomputable instance instMulDistribMulActionAlgEquivAlgebraicClosure :
    MulDistribMulAction (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (MulChar M ℂ) where
  smul σ χ :=
    { toFun a := σ ⟨χ a, χ.apply_mem_algebraicClosure a⟩
      map_one' := by
        rw [show (⟨χ 1, _⟩ : algebraicClosure ℚ ℂ) = 1 from Subtype.ext (map_one χ), map_one]
        rfl
      map_mul' a b := by
        rw [show (⟨χ (a * b), _⟩ : algebraicClosure ℚ ℂ) =
          ⟨χ a, χ.apply_mem_algebraicClosure a⟩ * ⟨χ b, χ.apply_mem_algebraicClosure b⟩ from
            Subtype.ext (map_mul χ a b), map_mul]
        rfl
      map_nonunit' a ha := by
        rw [show (⟨χ a, _⟩ : algebraicClosure ℚ ℂ) = 0 from Subtype.ext (χ.map_nonunit ha),
          map_zero]
        rfl }
  one_smul _ := ext fun _ ↦ rfl
  mul_smul _ _ _ := ext fun _ ↦ rfl
  smul_one σ := ext fun u ↦ by
    change ((σ ⟨(1 : MulChar M ℂ) u, _⟩ : algebraicClosure ℚ ℂ) : ℂ) = (1 : MulChar M ℂ) u
    rw [show (⟨(1 : MulChar M ℂ) u, _⟩ : algebraicClosure ℚ ℂ) = 1 from
      Subtype.ext (one_apply_coe u), map_one, one_apply_coe]
    rfl
  smul_mul σ χ χ' := ext fun u ↦ by
    change ((σ ⟨(χ * χ') u, _⟩ : algebraicClosure ℚ ℂ) : ℂ) =
      ((σ ⟨χ u, _⟩ : algebraicClosure ℚ ℂ) : ℂ) * ((σ ⟨χ' u, _⟩ : algebraicClosure ℚ ℂ) : ℂ)
    rw [show (⟨(χ * χ') u, _⟩ : algebraicClosure ℚ ℂ) =
      ⟨χ u, χ.apply_mem_algebraicClosure u⟩ * ⟨χ' u, χ'.apply_mem_algebraicClosure u⟩ from
        Subtype.ext (mul_apply χ χ' u), map_mul]
    rfl

/-- The values of `σ • χ` are the conjugates by `σ` of the values of `χ`. -/
theorem smul_apply (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (χ : MulChar M ℂ)
    (a : M) : (σ • χ) a = σ ⟨χ a, χ.apply_mem_algebraicClosure a⟩ :=
  (rfl)

/-- The conjugate `σ • χ` is `χ` composed with any ring endomorphism of `ℂ` extending `σ`. -/
theorem smul_eq_ringHomComp (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : MulChar M ℂ) {τ : ℂ →+* ℂ} (hτ : ∀ x : algebraicClosure ℚ ℂ, τ x = σ x) :
    σ • χ = χ.ringHomComp τ :=
  ext fun u ↦ (hτ ⟨χ u, χ.apply_mem_algebraicClosure u⟩).symm

end MulChar
