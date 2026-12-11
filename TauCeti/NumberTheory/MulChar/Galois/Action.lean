/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.MulChar.Basic

/-!
# The Galois action on complex characters

The values of a multiplicative character `χ` of a monoid with finitely many units are `0` and
roots of unity, hence algebraic integers (`MulChar.isIntegral_apply`). So they lie in the field
`ℚᵃˡᵍ = algebraicClosure ℚ ℂ` of algebraic numbers in `ℂ`, and `χ` restricts to a character
`MulChar.toAlgebraicClosure χ` with values in `ℚᵃˡᵍ`. An automorphism `σ` of `ℚᵃˡᵍ` acts on
complex characters through their values: `σ • χ` is this restriction followed by `σ` and the
inclusion `ℚᵃˡᵍ ⊆ ℂ`, so `(σ • χ)(a) = σ(χ(a))`. This is an action by group automorphisms. It is
defined by `σ` alone, not by a choice of an extension of `σ` to `ℂ`; every such extension `τ`
gives the same character `τ ∘ χ` (`MulChar.smul_eq_ringHomComp`), and one exists
(`MulChar.exists_ringEquiv_smul_eq_ringHomComp`).

## Main definitions

* `MulChar.toAlgebraicClosure`: a complex character of a monoid with finitely many units, with
  values in `ℚᵃˡᵍ`.
* `MulChar.instMulDistribMulActionAlgEquivAlgebraicClosure`: the action of `ℚᵃˡᵍ ≃ₐ[ℚ] ℚᵃˡᵍ` on the
  complex characters of a monoid with finitely many units.

## Main results

* `MulChar.apply_mem_algebraicClosure`: the values of a complex character are algebraic.
* `MulChar.ringHomComp_toAlgebraicClosure_algebraMap`: including the values of
  `MulChar.toAlgebraicClosure χ` back into `ℂ` recovers `χ`.
* `MulChar.smul_apply`: `(σ • χ)(a) = σ(χ(a))`.
* `MulChar.smul_eq_ringHomComp`: `σ • χ = τ ∘ χ` for every ring endomorphism `τ` of `ℂ`
  extending `σ`.
* `MulChar.exists_ringEquiv_smul_eq_ringHomComp`: `σ` extends to an automorphism `τ` of `ℂ`, and
  then `σ • χ = τ ∘ χ` for every complex character `χ`.
-/

public section

universe u

namespace MulChar

variable {M : Type*} [CommMonoid M] [Finite Mˣ]

/-- The values of a complex character of a monoid with finitely many units are algebraic. -/
theorem apply_mem_algebraicClosure (χ : MulChar M ℂ) (a : M) : χ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr ((χ.isIntegral_apply a).tower_top (A := ℚ)).isAlgebraic

/-- A complex character of a monoid with finitely many units, with values in the algebraic
numbers `ℚᵃˡᵍ ⊆ ℂ`. -/
def toAlgebraicClosure (χ : MulChar M ℂ) : MulChar M (algebraicClosure ℚ ℂ) where
  toFun a := ⟨χ a, χ.apply_mem_algebraicClosure a⟩
  map_one' := Subtype.ext χ.map_one
  map_mul' a b := Subtype.ext (χ.map_mul a b)
  map_nonunit' _ ha := Subtype.ext (χ.map_nonunit ha)

/-- The values of `MulChar.toAlgebraicClosure χ` are those of `χ`. -/
@[simp]
theorem coe_toAlgebraicClosure_apply (χ : MulChar M ℂ) (a : M) :
    (χ.toAlgebraicClosure a : ℂ) = χ a :=
  (rfl)

/-- Including the values of `MulChar.toAlgebraicClosure χ` back into `ℂ` recovers `χ`. -/
@[simp]
theorem ringHomComp_toAlgebraicClosure_algebraMap (χ : MulChar M ℂ) :
    χ.toAlgebraicClosure.ringHomComp (algebraMap (algebraicClosure ℚ ℂ) ℂ) = χ :=
  ext fun a ↦ by
    rw [ringHomComp_apply, IntermediateField.algebraMap_apply, coe_toAlgebraicClosure_apply]

/-- The trivial character restricts to the trivial character. -/
@[simp]
theorem toAlgebraicClosure_one : (1 : MulChar M ℂ).toAlgebraicClosure = 1 :=
  ext fun _ ↦ Subtype.ext (by simp)

/-- Restricting the values to `ℚᵃˡᵍ` is multiplicative. -/
@[simp]
theorem toAlgebraicClosure_mul (χ χ' : MulChar M ℂ) :
    (χ * χ').toAlgebraicClosure = χ.toAlgebraicClosure * χ'.toAlgebraicClosure :=
  ext fun _ ↦ Subtype.ext (by simp)

/-- **Galois conjugation of complex characters.** An automorphism `σ` of `ℚᵃˡᵍ ⊆ ℂ` sends a
character `χ` to the character with values `σ(χ(a))`: the restriction of `χ` to `ℚᵃˡᵍ`, followed
by `σ` and the inclusion `ℚᵃˡᵍ ⊆ ℂ`. -/
noncomputable instance instSMulAlgEquivAlgebraicClosure :
    SMul (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (MulChar M ℂ) :=
  ⟨fun σ χ ↦ (χ.toAlgebraicClosure.ringHomComp (σ : algebraicClosure ℚ ℂ →+* _)).ringHomComp
    (algebraMap (algebraicClosure ℚ ℂ) ℂ)⟩

/-- `σ • χ` is the restriction of `χ` to `ℚᵃˡᵍ`, followed by `σ` and the inclusion into `ℂ`. -/
theorem smul_def (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (χ : MulChar M ℂ) :
    σ • χ = (χ.toAlgebraicClosure.ringHomComp (σ : algebraicClosure ℚ ℂ →+* _)).ringHomComp
      (algebraMap (algebraicClosure ℚ ℂ) ℂ) :=
  (rfl)

/-- The values of `σ • χ` are the conjugates by `σ` of the values of `χ`. -/
@[simp]
theorem smul_apply (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (χ : MulChar M ℂ)
    (a : M) : (σ • χ) a = σ (χ.toAlgebraicClosure a) := by
  rw [smul_def, ringHomComp_apply, ringHomComp_apply, IntermediateField.algebraMap_apply,
    RingHom.coe_coe]

/-- The values of `σ • χ` in `ℚᵃˡᵍ` are the conjugates by `σ` of those of `χ`. -/
@[simp]
theorem toAlgebraicClosure_smul (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : MulChar M ℂ) :
    (σ • χ).toAlgebraicClosure =
      χ.toAlgebraicClosure.ringHomComp (σ : algebraicClosure ℚ ℂ →+* _) :=
  ext fun _ ↦ Subtype.ext (by simp)

/-- **The Galois action on complex characters** is an action by group automorphisms. -/
noncomputable instance instMulDistribMulActionAlgEquivAlgebraicClosure :
    MulDistribMulAction (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) (MulChar M ℂ) where
  one_smul χ := ext fun u ↦ by
    simp only [smul_apply, AlgEquiv.one_apply, coe_toAlgebraicClosure_apply]
  mul_smul σ τ χ := ext fun u ↦ by
    simp only [smul_apply, toAlgebraicClosure_smul, ringHomComp_apply, RingHom.coe_coe,
      AlgEquiv.mul_apply]
  smul_one σ := by
    simp only [smul_def, toAlgebraicClosure_one, ringHomComp_one]
  smul_mul σ χ χ' := by
    simp only [smul_def, toAlgebraicClosure_mul, ringHomComp_mul]

/-- The conjugate `σ • χ` is `χ` composed with any ring endomorphism of `ℂ` extending `σ`. -/
theorem smul_eq_ringHomComp (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : MulChar M ℂ) {τ : ℂ →+* ℂ} (hτ : ∀ x : algebraicClosure ℚ ℂ, τ x = σ x) :
    σ • χ = χ.ringHomComp τ :=
  ext fun u ↦ by
    rw [smul_apply, ringHomComp_apply, ← coe_toAlgebraicClosure_apply χ, hτ]

/-- **Galois conjugation through `ℂ`.** An automorphism `σ` of `ℚᵃˡᵍ ⊆ ℂ` extends to a ring
automorphism `τ` of `ℂ`, and then `σ • χ = τ ∘ χ` for every complex character `χ` of a monoid with
finitely many units. -/
theorem exists_ringEquiv_smul_eq_ringHomComp
    (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) :
    ∃ τ : ℂ ≃+* ℂ, (∀ x : algebraicClosure ℚ ℂ, τ x = σ x) ∧
      ∀ {M : Type u} [CommMonoid M] [Finite Mˣ] (χ : MulChar M ℂ),
        σ • χ = χ.ringHomComp τ := by
  obtain ⟨τ, hτ⟩ := σ.toRingEquiv.exists_ringEquiv_apply_algebraMap (Ω := ℂ)
  have hτ' (x : algebraicClosure ℚ ℂ) : τ x = σ x := by
    simpa only [IntermediateField.algebraMap_apply, AlgEquiv.coe_toRingEquiv] using hτ x
  exact ⟨τ, hτ', fun χ ↦ smul_eq_ringHomComp σ χ fun x ↦ by
    rw [RingEquiv.coe_toRingHom, hτ']⟩

end MulChar
