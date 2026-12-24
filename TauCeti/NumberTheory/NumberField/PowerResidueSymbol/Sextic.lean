/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# Sextic residue characters at composite moduli

For a number field containing the sixth roots of unity, `Ideal.sexticResidueSymbol 𝔞 ι`
is the sextic character modulo `𝔞` with values transported by `ι`. In particular, given a
complex embedding of the Eisenstein integers, take `𝔞 = Ideal.span {c}` to obtain `χ_c`.
Indexing by the ideal makes the symbol independent of the choice of generator. Its domain
is the residue ring, so numerator multiplicativity is `map_mul`. For `𝔞 ≠ ⊥`, the character
can be passed to `gaussSum` once a `Fintype (𝓞 K ⧸ 𝔞)` instance is supplied.

The square and cube are the cubic and quadratic characters when the modulus is prime to six.
These are equalities of `MulChar`s: even the zeroth and sixth powers take value zero on
nonunits. This convention matters when decomposing Gauss sums into local factors.

`Ideal.sexticResidueSymbol_four` evaluates the character at four via the cubic symbol of two
for every ideal, including ideals of even norm.

## Reference

OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*, §4.1.
-/

public section

open NumberField

namespace Ideal

variable {K R : Type*} [Field K] [NumberField K] [HasEnoughRootsOfUnity (𝓞 K) 6]
  [CommRing R] {𝔞 𝔟 : Ideal (𝓞 K)} (ι : 𝓞 K →+* R)

variable (𝔞) in
/-- The sextic residue character modulo `𝔞`, read through `ι`. As for
`Ideal.powerResidueSymbolIdeal`, primes over two and three contribute trivial characters. -/
noncomputable def sexticResidueSymbol : MulChar (𝓞 K ⧸ 𝔞) R :=
  (powerResidueSymbolIdeal 𝔞 6).ringHomComp ι

/-- The sextic character is the image of the integral sixth power residue symbol. -/
theorem sexticResidueSymbol_def :
    sexticResidueSymbol 𝔞 ι = (powerResidueSymbolIdeal 𝔞 6).ringHomComp ι := (rfl)

/-- The value of the sextic character in terms of the integral symbol. -/
theorem sexticResidueSymbol_apply (x : 𝓞 K ⧸ 𝔞) :
    sexticResidueSymbol 𝔞 ι x = ι (powerResidueSymbolIdeal 𝔞 6 x) := by
  rw [sexticResidueSymbol_def, MulChar.ringHomComp_apply]

/-- The sextic symbol at the unit ideal is one, even at zero. -/
@[simp]
theorem sexticResidueSymbol_top (x : 𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) :
    sexticResidueSymbol ⊤ ι x = 1 := by
  rw [sexticResidueSymbol_apply, powerResidueSymbolIdeal_top, map_one]

/-- At the zero ideal the sextic character is trivial by convention. -/
@[simp]
theorem sexticResidueSymbol_bot : sexticResidueSymbol (⊥ : Ideal (𝓞 K)) ι = 1 := by
  rw [sexticResidueSymbol_def, powerResidueSymbolIdeal_bot, MulChar.ringHomComp_one]

/-- The sextic symbol of `a` vanishes precisely when `(a)` is not coprime to the modulus. -/
theorem sexticResidueSymbol_mk_eq_zero_iff [Nontrivial R] {a : 𝓞 K} :
    sexticResidueSymbol 𝔞 ι (Quotient.mk 𝔞 a) = 0 ↔ ¬IsCoprime (span {a}) 𝔞 := by
  rw [MulChar.apply_eq_zero_iff, Quotient.isUnit_mk_iff, isCoprime_iff_sup_eq]

/-- Multiplicativity in the modulus, including pairs of moduli with common factors. -/
theorem sexticResidueSymbol_mul_right (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (a : 𝓞 K) :
    sexticResidueSymbol (𝔞 * 𝔟) ι (Quotient.mk (𝔞 * 𝔟) a) =
      sexticResidueSymbol 𝔞 ι (Quotient.mk 𝔞 a) * sexticResidueSymbol 𝔟 ι (Quotient.mk 𝔟 a) := by
  simp only [sexticResidueSymbol_apply, powerResidueSymbolIdeal_mul_right h𝔞 h𝔟, map_mul]

/-- Raising the modulus to a power raises the value of the symbol to that power. -/
theorem sexticResidueSymbol_pow_right (a : 𝓞 K) (k : ℕ) :
    sexticResidueSymbol (𝔞 ^ k) ι (Quotient.mk (𝔞 ^ k) a) =
      sexticResidueSymbol 𝔞 ι (Quotient.mk 𝔞 a) ^ k := by
  simp only [sexticResidueSymbol_apply, powerResidueSymbolIdeal_pow_right, map_pow]

/-- The sixth power is the coprimality indicator, not the constant function one. -/
@[simp]
theorem sexticResidueSymbol_pow_six : sexticResidueSymbol 𝔞 ι ^ 6 = 1 := by
  rw [sexticResidueSymbol_def, MulChar.ringHomComp_pow, powerResidueSymbolIdeal_pow_self,
    MulChar.ringHomComp_one]

/-- At a square modulus the quadratic part of the sextic character is trivial. -/
@[simp]
theorem sexticResidueSymbol_sq_right_pow_three : sexticResidueSymbol (𝔞 ^ 2) ι ^ 3 = 1 := by
  rw [sexticResidueSymbol_def, MulChar.ringHomComp_pow,
    powerResidueSymbolIdeal_pow_right_pow_eq_one (by decide : 6 ∣ 2 * 3), MulChar.ringHomComp_one]

/-- When `N 𝔞` is prime to six, the square of the sextic character is the cubic character. -/
theorem sexticResidueSymbol_sq (h𝔞 : (absNorm 𝔞).Coprime 6) :
    haveI := HasEnoughRootsOfUnity.of_dvd (𝓞 K) (by decide : 3 ∣ 6)
    sexticResidueSymbol 𝔞 ι ^ 2 = (powerResidueSymbolIdeal 𝔞 3).ringHomComp ι := by
  have := HasEnoughRootsOfUnity.of_dvd (𝓞 K) (by decide : 3 ∣ 6)
  rw [sexticResidueSymbol_def, MulChar.ringHomComp_pow]
  exact congrArg (MulChar.ringHomComp · ι) (powerResidueSymbolIdeal_pow_div h𝔞 (by decide : 3 ∣ 6))

/-- The sextic symbol of four equals the cubic symbol of two at the same ideal.
For even norm both sides vanish. -/
theorem sexticResidueSymbol_four :
    haveI := HasEnoughRootsOfUnity.of_dvd (𝓞 K) (by decide : 3 ∣ 6)
    sexticResidueSymbol 𝔞 ι 4 = ι (powerResidueSymbolIdeal 𝔞 3 (Quotient.mk 𝔞 2)) := by
  have := HasEnoughRootsOfUnity.of_dvd (𝓞 K) (by decide : 3 ∣ 6)
  have hfour : (4 : 𝓞 K ⧸ 𝔞) = Quotient.mk _ (2 : 𝓞 K) ^ 2 := by
    rw [map_ofNat]
    norm_num
  rw [hfour, map_pow]
  by_cases h : IsCoprime (span {(2 : 𝓞 K)}) 𝔞
  · have hN₂ : (absNorm 𝔞).Coprime 2 :=
      absNorm_coprime_of_isCoprime_span_natCast (by simpa using h.symm)
    clear h hfour
    rw [sexticResidueSymbol_apply, ← map_pow]
    apply congrArg ι
    induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp at hN₂
    | h₂ 𝔞 hu =>
      obtain rfl := isUnit_iff.mp hu
      simp
    | h₃ 𝔞 P h𝔞₀ hP ih =>
      have : P.IsMaximal := (isPrime_of_prime hP).isMaximal hP.ne_zero
      rw [map_mul, Nat.coprime_mul_iff_left] at hN₂
      rw [powerResidueSymbolIdeal_mul_right hP.ne_zero h𝔞₀,
        powerResidueSymbolIdeal_mul_right hP.ne_zero h𝔞₀, mul_pow, ih hN₂.2]
      congr 1
      rw [powerResidueSymbolIdeal_of_isMaximal, powerResidueSymbolIdeal_of_isMaximal]
      by_cases h₃ : (absNorm P).Coprime 3
      · exact powerResidueSymbol_pow_div (hN₂.1.mul_right h₃) (by decide : 3 ∣ 6) _
      · have h₆ : ¬(absNorm P).Coprime 6 := fun h₆ ↦ h₃ (h₆.of_dvd_right (by decide))
        rw [powerResidueSymbol_of_not_coprime h₆, powerResidueSymbol_of_not_coprime h₃,
          ← MulChar.pow_apply' _ (by decide : 2 ≠ 0), one_pow]
  · rw [sexticResidueSymbol_apply, powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h,
      powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h, map_zero, zero_pow (by decide)]

/-- When `N 𝔞` is prime to six, the cube of the sextic character is the quadratic character. -/
theorem sexticResidueSymbol_pow_three (h𝔞 : (absNorm 𝔞).Coprime 6) :
    sexticResidueSymbol 𝔞 ι ^ 3 = (powerResidueSymbolIdeal 𝔞 2).ringHomComp ι := by
  rw [sexticResidueSymbol_def, MulChar.ringHomComp_pow]
  exact congrArg (MulChar.ringHomComp · ι) (powerResidueSymbolIdeal_pow_div h𝔞 (by decide : 2 ∣ 6))

/-- Evaluation on sixth roots of unity for any modulus prime to six. -/
theorem sexticResidueSymbol_mk_of_pow_eq_one (h𝔞 : (absNorm 𝔞).Coprime 6) {ζ : 𝓞 K}
    (hζ : ζ ^ 6 = 1) :
    sexticResidueSymbol 𝔞 ι (Quotient.mk 𝔞 ζ) = ι ζ ^ ((absNorm 𝔞 - 1) / 6) := by
  rw [sexticResidueSymbol_apply, powerResidueSymbolIdeal_mk_of_pow_eq_one h𝔞 hζ, map_pow]

variable {ι} {P : Ideal (𝓞 K)} [P.IsMaximal]

/-- At a prime away from six, Euler's criterion identifies the value with the image of a
specified sixth root of unity exactly when the corresponding congruence holds. -/
theorem sexticResidueSymbol_eq_iff (hι : Function.Injective ι) (hP : (absNorm P).Coprime 6)
    {x : 𝓞 K ⧸ P} {ζ : 𝓞 K} (hζ : ζ ^ 6 = 1) :
    sexticResidueSymbol P ι x = ι ζ ↔ Quotient.mk P ζ = x ^ ((absNorm P - 1) / 6) := by
  rw [sexticResidueSymbol_apply, hι.eq_iff, powerResidueSymbolIdeal_of_isMaximal,
    powerResidueSymbol_eq_iff hP hζ]

/-- At a prime away from six the sextic character has exact order six. -/
theorem orderOf_sexticResidueSymbol (hι : Function.Injective ι) (hP : (absNorm P).Coprime 6) :
    orderOf (sexticResidueSymbol P ι) = 6 := by
  rw [sexticResidueSymbol_def, MulChar.orderOf_ringHomComp hι,
    powerResidueSymbolIdeal_of_isMaximal, orderOf_powerResidueSymbol hP]

end Ideal
