/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.KummerSymbol
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Kummer symbols at orders two and three

At order three the degenerate symbol `[0]` matters: for `𝔽₂ ⊆ 𝔽₄` its image under the Kummer
homomorphism is not trivial, although the pre-Bloch group of `𝔽₂` vanishes. At order two the
inversion law `P_ζ(x) * P_ζ(x⁻¹) = 1` fails, for instance at `x = 2` over `ℚ`, which is why the
Kummer homomorphism on the extended pre-Bloch group is restricted to odd orders.
-/

open Additive OnePoint

namespace TauCeti.Examples

/-- For `𝔽₂ ⊆ 𝔽₄` and `n = 3`, the Kummer homomorphism does not kill `[0]`: `D_ζ(1) = ζ`, and the
only nonzero cube of `𝔽₄` is `1`. Every element of `𝔽₂` is its own cube, so the hypothesis on roots
holds. -/
example {E : Type*} [Field E] [Fintype E] (hcard : Fintype.card E = 4) [Algebra (ZMod 2) E] {ζ : E}
    (hζ : IsPrimitiveRoot ζ 3) :
    extendedPreBloch.kummerHom (F := ZMod 2) (by decide : Odd 3) hζ.pow_eq_one
      (fun a => ⟨algebraMap (ZMod 2) E a, by rw [← map_pow]; congr 1; revert a; decide⟩)
      (extendedPreBloch.mk _ (.of ((0 : ZMod 2) : OnePoint (ZMod 2)))) ≠ 0 := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hsum : 1 + ζ + ζ ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hζ.geom_sum_eq_zero (by decide)
  have hD : cyclicDilog 3 ζ 1 = ζ := by
    simp only [cyclicDilog_eq_prod, Finset.prod_range_succ, Finset.prod_range_zero]
    linear_combination (-ζ ^ 3 + 2 * ζ ^ 2 + ζ - 5) * hsum + (3 + ζ) * h2
  have hD0 : cyclicDilog 3 ζ 1 ≠ 0 := cyclicDilog_one_ne_zero hζ
  rw [extendedPreBloch.kummerHom_mk, FreeAddCommGroup.lift_apply_of, projKummerSymbol_coe,
    kummerSymbol_zero, kummerValue_zero (Units.mk0 _ hD0) rfl, ne_eq, ofMul_eq_zero, inv_eq_one,
    Units.powerClassHom_eq_one_iff_exists_pow, Units.val_mk0, hD]
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hζ.ne_zero (by decide) (by rw [← hz, zero_pow (by decide)])
  have hz3 := FiniteField.pow_card_sub_one_eq_one z hz0
  rw [hcard] at hz3
  exact hζ.ne_one (by decide) (hz.symm.trans hz3)

/-- At order two and `x = 2` over `ℚ`, the product `P_ζ(x) * P_ζ(x⁻¹)` is the class of `2⁻¹`, which
is not a square. -/
example : kummerValue 2 (-1 : ℚ) 2 * kummerValue 2 (-1 : ℚ) 2⁻¹ ≠ 1 := by
  have h := kummerValue_mul_kummerValue_inv (IsPrimitiveRoot.neg_one 0 (by norm_num))
    (Units.mk0 (2 : ℚ) two_ne_zero) (by norm_num)
  rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h
  rw [h, ne_eq, inv_eq_one, show 2 * (2 - 1) / 2 = 1 from rfl, pow_one,
    Units.powerClassHom_eq_one_iff_exists_pow]
  rintro ⟨z, hz⟩
  exact (by norm_num : ¬IsSquare (2 : ℚ)) ⟨z, by rw [← sq, hz, Units.val_mk0]⟩

end TauCeti.Examples
