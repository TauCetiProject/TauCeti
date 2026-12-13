/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.FractionalIdeal.Basic
import TauCeti.RingTheory.FractionalIdeal.Torsion

/-!
# The `I`-torsion of `E ⧸ 𝓞_E`

For an ideal `I` of the ring of integers `𝓞_E` of a number field `E`, the elements of `E ⧸ 𝓞_E`
killed by `I` are as many as the absolute norm `N(I)`. For `I ≠ 0` they form `I⁻¹ ⧸ 𝓞_E`. For
`I = 0` they form all of `E ⧸ 𝓞_E`, which is infinite, so `Nat.card` gives `0 = N(0)`.

## Main results

* `Ideal.natCard_torsionBySet_quotient_one`: the `I`-torsion of `E ⧸ 𝓞_E` has `N(I)` elements.
-/

public section

open scoped nonZeroDivisors

namespace Ideal

open NumberField

variable {E : Type*} [Field E] [NumberField E]

/-- For a nonzero ideal `I`, the `I`-torsion of `E ⧸ 𝓞_E` is `I⁻¹ ⧸ 𝓞_E`, whose index is
`N(𝓞_E) / N(I⁻¹) = N(I)`. -/
private theorem natCard_torsionBySet_quotient_one_of_ne_bot {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    Nat.card (Submodule.torsionBySet (𝓞 E) (E ⧸ (1 : Submodule (𝓞 E) E)) I) = absNorm I := by
  have hI' : (I : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI
  have hle : ((1 : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : FractionalIdeal (𝓞 E)⁰ E) ≤
      ((Units.mk0 _ (inv_ne_zero hI')) : FractionalIdeal (𝓞 E)⁰ E) := by
    simpa using FractionalIdeal.inv_anti_mono hI' FractionalIdeal.coeIdeal_le_one
  have h := relIndex_fractionalIdeal_eq_absNorm_div_absNorm hle
  rw [Units.val_one, Units.val_mk0, FractionalIdeal.coeToSubmodule_one, map_one, map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, one_div, inv_inv] at h
  rw [FractionalIdeal.natCard_torsionBySet_quotient_one hI]
  exact_mod_cast h

/-- `E ⧸ 𝓞_E` is infinite: it contains the `P ^ k`-torsion, with `N(P) ^ k` elements, for a
maximal ideal `P` and every `k`. -/
private theorem natCard_torsionBySet_quotient_one_bot :
    Nat.card (Submodule.torsionBySet (𝓞 E) (E ⧸ (1 : Submodule (𝓞 E) E))
      ((⊥ : Ideal (𝓞 E)) : Set (𝓞 E))) = 0 := by
  obtain ⟨P, hP⟩ := exists_maximal (𝓞 E)
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)
  have h1 : 1 < absNorm P := by
    have := absNorm_eq_zero_iff.not.mpr hP0
    have := absNorm_eq_one_iff.not.mpr hP.ne_top
    omega
  rw [Nat.card_eq_zero]
  refine .inr (not_finite_iff_infinite.mp fun hfin ↦ ?_)
  set N := Nat.card (Submodule.torsionBySet (𝓞 E) (E ⧸ (1 : Submodule (𝓞 E) E))
    ((⊥ : Ideal (𝓞 E)) : Set (𝓞 E)))
  have hle := Submodule.torsionBySet_le_torsionBySet_of_subset (R := 𝓞 E)
    (M := E ⧸ (1 : Submodule (𝓞 E) E)) (SetLike.coe_subset_coe.mpr (bot_le (a := P ^ N)))
  have hcard := Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hle)
  rw [natCard_torsionBySet_quotient_one_of_ne_bot (pow_ne_zero N hP0), map_pow] at hcard
  exact (Nat.lt_pow_self h1).not_ge hcard

/-- **The `I`-torsion of `E ⧸ 𝓞_E` has `N(I)` elements**, for every ideal `I` of the ring of
integers `𝓞_E` of a number field `E`. For `I = 0` both sides are `0`: the whole of `E ⧸ 𝓞_E` is
infinite, and `Nat.card` of an infinite type is `0`. -/
theorem natCard_torsionBySet_quotient_one (I : Ideal (𝓞 E)) :
    Nat.card (Submodule.torsionBySet (𝓞 E) (E ⧸ (1 : Submodule (𝓞 E) E)) I) = absNorm I := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [absNorm_bot, natCard_torsionBySet_quotient_one_bot]
  · exact natCard_torsionBySet_quotient_one_of_ne_bot hI

end Ideal
