/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal

/-!
# Anticyclotomic Hecke characters

Let `K` be a CM field and write `a ↦ ā` for complex conjugation of its fractional ideals
(`TauCeti.NumberField.IsCMField.conjugateFractionalIdeal`). A Hecke character `χ` of `K` is
*anticyclotomic* when its ideal character inverts under conjugation: `χ(ā) = χ(a)⁻¹` whenever `a`
and `ā` are both prime to the conductor of `χ`. The anticyclotomic characters of finite `p`-power
order that are unramified away from a prime `v` form the `p`-anticyclotomic family at `v`
(`HeckeCharacter.IsPAnticyclotomic`). For an imaginary quadratic field and an odd prime `p` inert
in it, with `v = p𝓞_K`, the central values of the twists of a CM character by this family are the
subject of the nonvanishing theorems of Rohrlich and Jia.

The condition says nothing on a conjugation-stable ideal `a = ā` except `χ(a)² = 1`; for a
character of odd order it forces `χ(a) = 1`
(`HeckeCharacter.IsAnticyclotomic.idealCharacter_eq_one_of_odd`). A character factoring through
the norm to `ℚ` satisfies `χ(ā) = χ(a)` instead.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.IsAnticyclotomic`: `χ(ā) = χ(a)⁻¹` on the
  fractional ideals prime to the conductor.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsPAnticyclotomic`: the characters of finite
  `p`-power order that are anticyclotomic and unramified away from a given prime.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.isAnticyclotomic_inv_iff`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.isPAnticyclotomic_inv_iff`: both conditions are
  stable under inversion.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsAnticyclotomic.idealCharacter_eq_one_of_odd`: an
  anticyclotomic character of odd order is trivial on every conjugation-stable ideal prime to its
  conductor;
  `TauCeti.GlobalNumberFields.HeckeCharacter.IsPAnticyclotomic.idealCharacter_eq_one_of_odd`
  applies this to the `p`-anticyclotomic family for odd `p`.

## References

* D. E. Rohrlich, *On L-functions of elliptic curves and anticyclotomic towers*, Invent. Math. 75
  (1984), 383–408.
* H. Jia, *On L-functions of Hecke characters and anticyclotomic towers*, Acta Arith. 224 (2026),
  99–116 (arXiv:2412.05867), Introduction.
-/

public section

open IsDedekindDomain NumberField
open TauCeti.NumberField.IsCMField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields
namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] [IsCMField K] {χ : HeckeCharacter K}

/-- A Hecke character `χ` of a CM field is **anticyclotomic** when its ideal character inverts
under complex conjugation: `χ(ā) = χ(a)⁻¹` for all fractional ideals `a` and `ā` prime to the
conductor of `χ`. -/
def IsAnticyclotomic (χ : HeckeCharacter K) : Prop :=
  ∀ a b : idealsPrimeTo χ.conductorModulus,
    ((b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        conjugateFractionalIdeal K (a : (FractionalIdeal (𝓞 K)⁰ K)ˣ) →
      χ.idealCharacter b = (χ.idealCharacter a)⁻¹

theorem isAnticyclotomic_iff :
    IsAnticyclotomic χ ↔ ∀ a b : idealsPrimeTo χ.conductorModulus,
      ((b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
          conjugateFractionalIdeal K (a : (FractionalIdeal (𝓞 K)⁰ K)ˣ) →
        χ.idealCharacter b = (χ.idealCharacter a)⁻¹ :=
  Iff.rfl

/-- The value of an anticyclotomic character at the conjugate of an ideal is the inverse of its
value at the ideal. -/
theorem IsAnticyclotomic.idealCharacter_eq_inv (h : IsAnticyclotomic χ)
    {a b : idealsPrimeTo χ.conductorModulus}
    (hab : ((b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      conjugateFractionalIdeal K (a : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) :
    χ.idealCharacter b = (χ.idealCharacter a)⁻¹ :=
  h a b hab

/-- The trivial character is anticyclotomic. -/
@[simp]
theorem isAnticyclotomic_one : IsAnticyclotomic (1 : HeckeCharacter K) := fun a b _ ↦ by
  simp

/-- The inverse of an anticyclotomic character is anticyclotomic. -/
theorem IsAnticyclotomic.inv (h : IsAnticyclotomic χ) : IsAnticyclotomic χ⁻¹ := fun a b hab ↦ by
  rw [idealCharacter_inv_apply, idealCharacter_inv_apply, inv_inv]
  exact congrArg Inv.inv (h.idealCharacter_eq_inv hab)

/-- A character is anticyclotomic exactly when its inverse is. -/
@[simp]
theorem isAnticyclotomic_inv_iff : IsAnticyclotomic χ⁻¹ ↔ IsAnticyclotomic χ :=
  ⟨fun h ↦ inv_inv χ ▸ h.inv, IsAnticyclotomic.inv⟩

/-- An anticyclotomic character takes values `±1` on the conjugation-stable ideals prime to its
conductor. -/
theorem IsAnticyclotomic.idealCharacter_sq_eq_one (h : IsAnticyclotomic χ)
    {a : idealsPrimeTo χ.conductorModulus}
    (ha : ((a : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      conjugateFractionalIdeal K (a : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) :
    χ.idealCharacter a ^ 2 = 1 := by
  rw [sq, ← inv_eq_iff_mul_eq_one, ← h.idealCharacter_eq_inv ha]

/-- **An anticyclotomic character of odd order is trivial on every conjugation-stable ideal prime
to its conductor**: its value there is a square root of unity whose odd power is `1`. -/
theorem IsAnticyclotomic.idealCharacter_eq_one_of_odd (h : IsAnticyclotomic χ) {n : ℕ}
    (hn : Odd n) (hχ : χ ^ n = 1) {a : idealsPrimeTo χ.conductorModulus}
    (ha : ((a : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      conjugateFractionalIdeal K (a : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) :
    χ.idealCharacter a = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hpow := idealCharacter_apply_pow_eq_one hχ a
  rwa [pow_succ, pow_mul, h.idealCharacter_sq_eq_one ha, one_pow, one_mul] at hpow

/-- A Hecke character `χ` of a CM field is in the **`p`-anticyclotomic family at the prime `v`**
when it has finite order a power of `p`, is anticyclotomic, and is unramified at every finite
prime other than `v`. -/
structure IsPAnticyclotomic (p : ℕ) (v : HeightOneSpectrum (𝓞 K)) (χ : HeckeCharacter K) :
    Prop where
  /-- The character has finite order. -/
  isFiniteOrder : χ.IsFiniteOrder
  /-- The order of the character is a power of `p`. -/
  exists_orderOf_eq_pow : ∃ n : ℕ, orderOf χ = p ^ n
  /-- The character is anticyclotomic. -/
  isAnticyclotomic : IsAnticyclotomic χ
  /-- The character is unramified at every finite prime other than `v`. -/
  conductorExponent_eq_zero : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → χ.conductorExponent w = 0

/-- The trivial character is in the `p`-anticyclotomic family at every prime. -/
theorem isPAnticyclotomic_one (p : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    IsPAnticyclotomic p v (1 : HeckeCharacter K) where
  isFiniteOrder := IsOfFinOrder.one
  exists_orderOf_eq_pow := ⟨0, by rw [orderOf_one, pow_zero]⟩
  isAnticyclotomic := isAnticyclotomic_one
  conductorExponent_eq_zero w _ := conductorExponent_one w

/-- The `p`-anticyclotomic family is closed under inversion. -/
theorem IsPAnticyclotomic.inv {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPAnticyclotomic p v χ) : IsPAnticyclotomic p v χ⁻¹ where
  isFiniteOrder := h.isFiniteOrder.inv
  exists_orderOf_eq_pow := by rw [orderOf_inv]; exact h.exists_orderOf_eq_pow
  isAnticyclotomic := h.isAnticyclotomic.inv
  conductorExponent_eq_zero w hw := by rw [conductorExponent_inv, h.conductorExponent_eq_zero w hw]

/-- A character is in the `p`-anticyclotomic family exactly when its inverse is. -/
@[simp]
theorem isPAnticyclotomic_inv_iff {p : ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    IsPAnticyclotomic p v χ⁻¹ ↔ IsPAnticyclotomic p v χ :=
  ⟨fun h ↦ inv_inv χ ▸ h.inv, IsPAnticyclotomic.inv⟩

/-- **For odd `p`, a character of the `p`-anticyclotomic family is trivial on every
conjugation-stable ideal prime to its conductor.** -/
theorem IsPAnticyclotomic.idealCharacter_eq_one_of_odd {p : ℕ} {v : HeightOneSpectrum (𝓞 K)}
    (h : IsPAnticyclotomic p v χ) (hp : Odd p) {a : idealsPrimeTo χ.conductorModulus}
    (ha : ((a : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      conjugateFractionalIdeal K (a : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) :
    χ.idealCharacter a = 1 := by
  obtain ⟨n, hn⟩ := h.exists_orderOf_eq_pow
  exact h.isAnticyclotomic.idealCharacter_eq_one_of_odd (hn ▸ hp.pow) (pow_orderOf_eq_one χ) ha

end HeckeCharacter
end TauCeti.GlobalNumberFields
