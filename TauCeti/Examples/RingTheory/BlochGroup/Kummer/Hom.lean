/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.Kummer.Hom
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Kummer values at orders two and three

At order three the degenerate symbol `[0]` matters: for `𝔽₂ ⊆ 𝔽₄` its image under the Kummer
homomorphism is not trivial, although the pre-Bloch group of `𝔽₂` vanishes. At order two the
formula `[X] ↦ P_ζ(X)` need not define a homomorphism on the extended pre-Bloch group, even if every
element of `F` has a square root in `E`: for `𝔽₅ ⊆ 𝔽₂₅` the inversion law `P_ζ(X) * P_ζ(X⁻¹) = 1`
fails at `X = 2`. So the Kummer homomorphism on that group needs its hypothesis that the order is
odd.
-/

public section

open Additive OnePoint

namespace TauCeti.Examples

/-- For `𝔽₂ ⊆ 𝔽₄` and `n = 3`, the Kummer homomorphism does not kill `[0]`: `D_ζ(1) = ζ`, and the
only nonzero cube of `𝔽₄` is `1`. Every element of `𝔽₂` is its own cube, so the hypothesis on roots
holds. -/
example {E : Type*} [Field E] [Fintype E] (hcard : Fintype.card E = 4) [Algebra (ZMod 2) E] {ζ : E}
    (hζ : IsPrimitiveRoot ζ 3) :
    extendedPreBloch.kummerHom (F := ZMod 2) (by decide : Odd 3) hζ.pow_eq_one
      (fun a _ => ⟨algebraMap (ZMod 2) E a, by rw [← map_pow]; congr 1; revert a; decide⟩)
      (extendedPreBloch.mk _ (.of ((0 : ZMod 2) : OnePoint (ZMod 2)))) ≠ 0 := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hsum := hζ.one_add_add_sq
  have hD : cyclicDilog 3 ζ 1 = ζ := by
    simp only [cyclicDilog_eq_prod, Finset.prod_range_succ, Finset.prod_range_zero]
    linear_combination (-ζ ^ 3 + 2 * ζ ^ 2 + ζ - 5) * hsum + (3 + ζ) * h2
  have hD0 : cyclicDilog 3 ζ 1 ≠ 0 := cyclicDilog_one_ne_zero hζ
  have h0 := kummerValue_zero (Units.mk0 _ hD0) rfl
  simp only [extendedPreBloch.kummerHom_mk, FreeAddCommGroup.lift_apply_of,
    projKummerValueOfPow_coe, kummerValueOfPow_zero, h0, ne_eq, ofMul_eq_zero, inv_eq_one,
    Units.powerClassHom_eq_one_iff_exists_pow, Units.val_mk0, hD]
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hζ.ne_zero (by decide) (by rw [← hz, zero_pow (by decide)])
  have hz3 := FiniteField.pow_card_sub_one_eq_one z hz0
  rw [hcard] at hz3
  exact hζ.ne_one (by decide) (hz.symm.trans hz3)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- For `𝔽₅ ⊆ 𝔽₂₅` and `n = 2`, every element of `𝔽₅` has a square root in `𝔽₂₅`, but no
homomorphism on the extended pre-Bloch group sends `[X]` to `P_ζ(X)` for all `X ∈ 𝔽₅`. The five-term
element of the pair `(2, 1)` gives `[2] + [2⁻¹] = 0`, while `P_ζ(2) * P_ζ(2⁻¹)` is the class of
`x⁻¹` for a square root `x` of `2`. This `x` has order `8`, so it is not a square in `𝔽₂₅`. -/
example {E : Type*} [Field E] [Fintype E] (hcard : Fintype.card E = 25) [Algebra (ZMod 5) E] :
    (∀ a : ZMod 5, ∃ x : E, x ^ 2 = algebraMap (ZMod 5) E a) ∧
      ¬∃ f : extendedPreBloch (ZMod 5) →+ Additive (powerClassQuotient Eˣ 2),
        ∀ X : ZMod 5, f (extendedPreBloch.mk _ (.of (X : OnePoint (ZMod 5)))) =
          ofMul (kummerValueOfPow 2 (-1 : E) X) := by
  have hdeg : 2 ∣ Module.finrank (ZMod 5) E := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 5) (V := E)
    rw [Nat.card_eq_fintype_card, hcard, Nat.card_zmod] at h
    exact (Nat.pow_right_injective (by decide : 2 ≤ 5) (h : 5 ^ 2 = _)).dvd
  have hE (a : ZMod 5) : ∃ x : E, x ^ 2 = algebraMap (ZMod 5) E a :=
    (FiniteField.exists_pow_eq_algebraMap_iff Nat.prime_two).2 (.inr hdeg)
  refine ⟨hE, fun ⟨f, hf⟩ => ?_⟩
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  -- The five-term element of `(2, 1)` is `[2] - [1] + [2⁻¹]`.
  have hinv := congrArg f (extendedPreBloch.mk_projFiveTerm (F := ZMod 5) (X := (2 : ZMod 5))
    (Y := (1 : ZMod 5)) (isProjFiveTermAdmissible_iff.2 fun h =>
      absurd (OnePoint.coe_injective h) (by decide)))
  simp only [projFiveTerm_def, coe_projDiv_coe _ h2, map_add, map_sub, hf,
    extendedPreBloch.mk_of_one, map_zero, sub_zero, one_div, map_some, ne_eq, one_ne_zero,
    not_false_eq_true, coe_projDiv_coe, div_self, sub_self, coe_projDiv_coe_zero,
    sub_add_cancel] at hinv
  obtain ⟨x, hx⟩ := hE 2
  obtain ⟨w, hw⟩ := hE (1 - 2)
  obtain ⟨v, hv⟩ := hE (1 - 2⁻¹)
  have hx0 : x ≠ 0 := ne_zero_pow two_ne_zero (hx ▸ (map_ne_zero _).2 h2)
  have hx1 : x ^ 2 ≠ 1 := by
    rw [hx, ← map_one (algebraMap (ZMod 5) E)]
    exact (algebraMap (ZMod 5) E).injective.ne (by decide)
  have : CharP E 5 := charP_of_injective_algebraMap (algebraMap (ZMod 5) E).injective 5
  have h := kummerValue_mul_kummerValue_inv (IsPrimitiveRoot.neg_one 5 (by decide))
    (Units.mk0 x hx0) hx1
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, ← kummerValueOfPow_eq_kummerValue (by simp) hx hw,
    ← kummerValueOfPow_eq_kummerValue (by simp) (by rw [inv_pow, hx, map_inv₀]) hv] at h
  rw [← ofMul_mul, h, ofMul_eq_zero, inv_eq_one, show 2 * (2 - 1) / 2 = 1 from rfl, pow_one,
    Units.powerClassHom_eq_one_iff_exists_pow] at hinv
  obtain ⟨z, hz⟩ := hinv
  rw [Units.val_mk0] at hz
  -- If `z ^ 2 = x`, then `1 = z ^ 24 = 2 ^ 6 = -1`.
  have hz24 := FiniteField.pow_card_sub_one_eq_one z (ne_zero_pow two_ne_zero (hz ▸ hx0))
  rw [hcard, show 25 - 1 = 2 * (2 * 6) from rfl, pow_mul, hz, pow_mul, hx, ← map_pow,
    ← map_one (algebraMap (ZMod 5) E)] at hz24
  exact absurd ((algebraMap (ZMod 5) E).injective hz24) (by decide)

end TauCeti.Examples
