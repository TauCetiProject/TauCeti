/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Primary
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Sextic
import TauCeti.NumberTheory.Cyclotomic.OddLevel
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.CubicReciprocity
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The sextic symbol of four in the Eisenstein integers

For `c ≡ 1 (mod 3)`, the sextic symbol of four equals the cubic symbol of two
modulo `c`. By cubic reciprocity this factor in the duplication formula depends
only on `c` modulo two.

## Reference

* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*,
  proof of Lemma 4.4.
-/

public section

open NumberField Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

namespace TauCeti

/-- The third cyclotomic field contains all sixth roots of unity. -/
local instance instIsCyclotomicExtensionSix : IsCyclotomicExtension {6} ℚ K :=
  (IsCyclotomicExtension.singleton_two_mul_iff_of_odd (by decide : Odd 3)).mpr
    ⟨two_ne_zero, inferInstance⟩

/-- At `c ≡ 1 (mod 3)`, the sextic symbol of four equals the cubic symbol of two
at the same modulus, including when both vanish for even `c`. -/
theorem IsOneModThree.sexticResidueSymbol_four_eq_cubic_two
    {c : 𝓞 K} (hc : IsOneModThree c) {R : Type*} [CommRing R] (ι : 𝓞 K →+* R) :
    sexticResidueSymbol (span {c}) ι 4 =
      ι (powerResidueSymbolIdeal (span {c}) 3 (Ideal.Quotient.mk _ 2)) := by
  have hfour : (4 : 𝓞 K ⧸ span {c}) = Ideal.Quotient.mk _ (2 : 𝓞 K) ^ 2 := by
    rw [map_ofNat]
    norm_num
  rw [hfour, map_pow]
  by_cases h : IsCoprime (span {(2 : 𝓞 K)}) (span {c})
  · have hN₂ : (absNorm (span {c})).Coprime 2 :=
      absNorm_coprime_of_isCoprime_span_natCast (by simpa using h.symm)
    have hN₃ := (isPrimaryEisenstein_neg_iff.mpr hc).absNorm_span_singleton_coprime_three
    rw [span_singleton_neg] at hN₃
    rw [← MulChar.pow_apply' _ (by decide : 2 ≠ 0),
      sexticResidueSymbol_sq ι (hN₂.mul_right hN₃), MulChar.ringHomComp_apply]
  · rw [sexticResidueSymbol_apply, powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h,
      powerResidueSymbolIdeal_mk_eq_zero_iff.mpr h, map_zero, zero_pow (by decide)]

/-- The sextic symbol of four at `c ≡ 1 (mod 3)` is the cubic symbol of `c` modulo two.
Both sides vanish when the denominator is even. -/
theorem IsOneModThree.sexticResidueSymbol_four
    {c : 𝓞 K} (hc : IsOneModThree c) {R : Type*} [CommRing R] (ι : 𝓞 K →+* R) :
    sexticResidueSymbol (span {c}) ι 4 =
      ι (powerResidueSymbolIdeal (span {(2 : 𝓞 K)}) 3 (Ideal.Quotient.mk _ c)) := by
  have h2 : IsOneModThree (-2 : 𝓞 K) :=
    isOneModThree_neg_iff.mpr (isPrimaryEisenstein_ofNat_iff.mpr (by decide))
  have hr := hc.cubic_reciprocity h2
  rw [map_neg, powerResidueSymbolIdeal_neg (by decide), powerResidueSymbolIdeal_span_singleton_neg]
    at hr
  rw [hc.sexticResidueSymbol_four_eq_cubic_two ι, hr]

end TauCeti
