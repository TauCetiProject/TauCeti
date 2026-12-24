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
  have hN₃ := (isPrimaryEisenstein_neg_iff.mpr hc).absNorm_span_singleton_coprime_three
  rw [span_singleton_neg] at hN₃
  rw [Ideal.sexticResidueSymbol_four ι hN₃, hr]

end TauCeti
