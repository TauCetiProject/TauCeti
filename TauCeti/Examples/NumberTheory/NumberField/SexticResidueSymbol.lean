/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Sextic
import TauCeti.NumberTheory.Cyclotomic.OddLevel
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic

/-!
# The sextic symbol at the Eisenstein prime of norm seven

The prime `1 + 3ω` sends `ω` to `2` in the residue field. The values at `2` and `3`
distinguish the character from its conjugate, and the values of its sixth power at `2` and `7`
distinguish the trivial character from the constant function one.
-/

public section

open NumberField Ideal

namespace TauCeti.SexticResidueSymbolExamples

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
  {ω : K} (hω : IsPrimitiveRoot ω 3)

/-- The third cyclotomic field is also the sixth cyclotomic field. -/
local instance instIsCyclotomicExtensionSix : IsCyclotomicExtension {6} ℚ K :=
  (IsCyclotomicExtension.singleton_two_mul_iff_of_odd (by decide : Odd 3)).mpr
    ⟨two_ne_zero, inferInstance⟩

/-- Sextic character values and zero extension modulo `1 + 3ω`. -/
example {ι : 𝓞 K →+* ℂ} (hι : Function.Injective ι) :
    let P := span {1 + 3 * hω.toInteger}
    let χ := sexticResidueSymbol P ι
    χ 2 = ι hω.toInteger ∧ χ 3 = ι (-hω.toInteger ^ 2) ∧ χ (-1) = -1 ∧
      (χ ^ 6) 2 = 1 ∧ (χ ^ 6) 7 = 0 := by
  intro P χ
  have hN : absNorm P = 7 := by
    have hn := hω.norm_intCast_add_intCast_mul_toInteger_of_three 1 3
    norm_num at hn
    norm_num [P, absNorm_span_singleton, hn]
  have : P.IsMaximal :=
    (isPrime_of_irreducible_absNorm (by rw [hN]; exact Nat.prime_seven)).isMaximal
      fun h ↦ by simp [h] at hN
  have hP : (absNorm P).Coprime 6 := by rw [hN]; decide
  have hrel := hω.toInteger_isPrimitiveRoot.one_add_add_sq
  have h₂ : Ideal.Quotient.mk P hω.toInteger = 2 := by
    rw [← map_ofNat (Ideal.Quotient.mk P) 2, Ideal.Quotient.eq, mem_span_singleton]
    exact ⟨1 + hω.toInteger, by linear_combination -3 * hrel⟩
  have h₃ : Ideal.Quotient.mk P (-hω.toInteger ^ 2) = 3 := by
    have heq : -hω.toInteger ^ 2 = 1 + hω.toInteger := by linear_combination -hrel
    rw [heq, map_add, map_one, h₂]
    norm_num
  have hval {ζ : 𝓞 K} (hz : ζ ^ 6 = 1) {x : 𝓞 K ⧸ P} (hx : Ideal.Quotient.mk P ζ = x) :
      χ x = ι ζ := by
    apply (sexticResidueSymbol_eq_iff hι hP hz).mpr
    norm_num [hN, hx]
  have hζ := (hω.toInteger_isPrimitiveRoot.pow_eq_one_iff_dvd 6).mpr (by decide)
  have hχ := hval hζ h₂
  refine ⟨hχ, hval ?_ h₃, ?_, ?_, ?_⟩
  · rw [Even.neg_pow (by decide : Even 6), ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  · simpa using hval (by norm_num : (-1 : 𝓞 K) ^ 6 = 1) (map_neg (Ideal.Quotient.mk P) 1)
  · rw [MulChar.pow_apply' _ (by decide : 6 ≠ 0), hχ, ← map_pow, hζ, map_one]
  · have h₇ := Ideal.Quotient.eq_zero_iff_mem.mpr (absNorm_mem P)
    rw [map_natCast, hN] at h₇
    norm_num at h₇
    rw [h₇, MulChar.map_zero]

end TauCeti.SexticResidueSymbolExamples
