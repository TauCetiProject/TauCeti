/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.HahnSeries.Inverse

/-!
# Laurent expansion of rational functions at infinity

The Laurent expansion at the rational place at infinity, with uniformizer `X⁻¹`,
carries a dilation to the reciprocal dilation. The expansion of
`(1 - X^(-d))⁻¹ (1 - X^(-e))⁻¹ (1 + c X^(-n))` is a power series in `X⁻¹`.

The expansion at infinity of `f` is the expansion at zero of `f(1 / X)`, and its order is minus the
degree of `f`. So the substitution `X ↦ 1 / X`, which is
`TauCeti.RatFunc.branchPointAut K (Equiv.swap 0 2)`, exchanges the degree of a rational function
and its Laurent order at zero, up to sign: `RatFunc.order_branchPointAut_swap_zero_two` and
`RatFunc.intDegree_branchPointAut_swap_zero_two`. For `f = X ^ k * (P / Q)`, where `P` and `Q` are
polynomials not vanishing at zero, the degree of `f(1 / X)` is `-k`:
`TauCeti.RatFunc.intDegree_branchPointAut_swap_zero_two_X_zpow_mul_div`.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries RatFunc

namespace TauCeti.Place

variable {K : Type*} [Field K]

/-- Expansion at infinity in the uniformizer `X⁻¹` agrees with expansion at zero after
substitution of the reciprocal variable. -/
theorem laurentSeriesExpansion_infty_eq_algebraMap (f : RatFunc K) :
    (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X f =
      algebraMap (RatFunc K) K⸨X⸩ (RatFunc.branchPointAut K (Equiv.swap 0 2) f) := by
  have h : (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X =
      (IsScalarTower.toAlgHom K (RatFunc K) K⸨X⸩).comp
        (RatFunc.branchPointAut K (Equiv.swap 0 2)).toAlgHom := by
    apply RatFunc.algHom_ext
    apply inv_injective
    simp only [← map_inv₀, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      laurentSeriesExpansion_uniformizer]
    simp
  exact DFunLike.congr_fun h f

/-- Multiplying a polynomial by the `(m + 1)`-st power of the uniformizer at infinity
puts its degree-`m` coefficient at Laurent index one. -/
theorem laurentCoeff_infty_algebraMap_mul_inv_X_pow (q : Polynomial K) (m : ℕ) :
    (infty K).laurentCoeff (degree_infty K) ord_infty_inv_X 1
      (algebraMap (Polynomial K) (RatFunc K) q * (RatFunc.X⁻¹) ^ (m + 1)) = q.coeff m := by
  have hpow (n : ℕ) : (RatFunc.X : RatFunc K) ^ n * (RatFunc.X⁻¹) ^ (m + 1) =
      (RatFunc.X⁻¹) ^ (-(n : ℤ) + ↑(m + 1 : ℕ)) := by
    rw [zpow_add₀ (inv_ne_zero RatFunc.X_ne_zero), zpow_neg, zpow_natCast, zpow_natCast]
    simp
  conv_lhs => rw [q.as_sum_support, map_sum, Finset.sum_mul, map_sum]
  simp only [RatFunc.algebraMap_monomial, mul_assoc, hpow, ← RatFunc.algebraMap_eq_C,
    laurentCoeff_apply, map_mul, AlgHom.commutes, laurentSeriesExpansion_zpow_uniformizer,
    TauCeti.LaurentSeries.coeff_algebraMap_mul]
  rw [Finset.sum_eq_single m]
  · rw [show -(m : ℤ) + ↑(m + 1 : ℕ) = 1 by omega, HahnSeries.coeff_single_same, mul_one]
  · intro n _ hn
    rw [HahnSeries.coeff_single_of_ne (by omega), mul_zero]
  · intro hm
    simp [Polynomial.notMem_support_iff.mp hm]

/-- Rational dilation by `q` becomes formal dilation by `q⁻¹` at infinity. -/
@[simp]
theorem laurentSeriesExpansion_infty_rescale (q : Kˣ) (f : RatFunc K) :
    (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X (RatFunc.rescale q f) =
      LaurentSeries.rescale q⁻¹
        ((infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X f) := by
  simp only [laurentSeriesExpansion_infty_eq_algebraMap,
    _root_.RatFunc.branchPointAut_swap_zero_two_rescale, LaurentSeries.rescale_algebraMap_ratFunc]

/-- For `d, e > 0`, the expansion at infinity of `(1 - X^(-d))⁻¹ (1 - X^(-e))⁻¹ (1 + c X^(-n))` is
the power series `P` in the uniformizer `T = X⁻¹` with
`(1 - T^d) (1 - T^e) P = 1 + c T^n`. -/
theorem exists_powerSeries_eq_laurentSeriesExpansion_infty (c : K) {d e : ℕ} (hd : 0 < d)
    (he : 0 < e) (n : ℕ) :
    ∃ P : K⟦X⟧, (P : K⸨X⸩) =
        (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X
          ((1 - (RatFunc.X ^ d)⁻¹)⁻¹ * (1 - (RatFunc.X ^ e)⁻¹)⁻¹ *
            (1 + algebraMap K (RatFunc K) c * (RatFunc.X ^ n)⁻¹)) ∧
      (1 - PowerSeries.X ^ d) * (1 - PowerSeries.X ^ e) * P =
        1 + PowerSeries.C c * PowerSeries.X ^ n := by
  set φ := (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X
  let ψ := algebraMap K⟦X⟧ K⸨X⸩
  have hX : φ RatFunc.X⁻¹ = ψ PowerSeries.X := by
    rw [laurentSeriesExpansion_uniformizer, LaurentSeries.coe_algebraMap, PowerSeries.coe_X]
  have hC : φ (algebraMap K (RatFunc K) c) = ψ (PowerSeries.C c) :=
    (φ.commutes c).trans (HahnSeries.algebraMap_apply' ℤ c)
  have hXpow (m : ℕ) : φ (RatFunc.X ^ m)⁻¹ = ψ PowerSeries.X ^ m := by
    rw [← inv_pow, map_pow, hX]
  have hunit {m : ℕ} (hm : 0 < m) :
      (1 - PowerSeries.X ^ m : K⟦X⟧) * (1 - PowerSeries.X ^ m)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [hm.ne'])
  have hinv {m : ℕ} (hm : 0 < m) :
      φ (1 - (RatFunc.X ^ m)⁻¹)⁻¹ = ψ (1 - PowerSeries.X ^ m)⁻¹ := by
    rw [map_inv₀]
    refine inv_eq_of_mul_eq_one_right ?_
    simpa only [map_mul, map_sub, map_one, map_pow, hXpow] using congrArg ψ (hunit hm)
  refine ⟨(1 - PowerSeries.X ^ d)⁻¹ * (1 - PowerSeries.X ^ e)⁻¹ *
    (1 + PowerSeries.C c * PowerSeries.X ^ n), ?_, ?_⟩
  · rw [← LaurentSeries.coe_algebraMap]
    simp only [map_mul, map_add, map_one, map_pow, hinv hd, hinv he, hC, hXpow, ψ]
  · linear_combination (1 + PowerSeries.C c * PowerSeries.X ^ n) *
      ((1 - PowerSeries.X ^ e) * (1 - PowerSeries.X ^ e)⁻¹ * hunit hd + hunit he)

end TauCeti.Place

namespace RatFunc

open TauCeti.Place TauCeti.RatFunc

variable {K : Type*} [Field K]

/-- The Laurent order at zero of `f(1 / X)` is minus the degree of `f`. -/
@[simp] theorem order_branchPointAut_swap_zero_two (f : RatFunc K) :
    (algebraMap (RatFunc K) K⸨X⸩ (branchPointAut K (Equiv.swap 0 2) f)).order = -f.intDegree := by
  rw [← laurentSeriesExpansion_infty_eq_algebraMap, order_laurentSeriesExpansion, ord_infty]

/-- The degree of `f(1 / X)` is minus the Laurent order of `f` at zero. It is not minus the degree
of `f`: for `f = 1 / (1 - X)`, of degree `-1`, the degree of `f(1 / X) = -X / (1 - X)` is `0`. -/
@[simp] theorem intDegree_branchPointAut_swap_zero_two (f : RatFunc K) :
    (branchPointAut K (Equiv.swap 0 2) f).intDegree =
      -(algebraMap (RatFunc K) K⸨X⸩ f).order := by
  rw [← neg_eq_iff_eq_neg, ← order_branchPointAut_swap_zero_two,
    branchPointAut_swap_zero_two_apply_apply]

end RatFunc

namespace TauCeti.RatFunc

variable {K : Type*} [Field K]

/-- If the polynomials `P` and `Q` do not vanish at zero, then substituting `1 / X` for `X` in
`X ^ k * (P / Q)` gives a rational function of degree `-k`, whatever the degrees of `P` and `Q`. -/
theorem intDegree_branchPointAut_swap_zero_two_X_zpow_mul_div {P Q : Polynomial K}
    (hP : P.coeff 0 ≠ 0) (hQ : Q.coeff 0 ≠ 0) (k : ℤ) :
    (branchPointAut K (Equiv.swap 0 2)
      (RatFunc.X ^ k * (algebraMap (Polynomial K) (RatFunc K) P /
        algebraMap (Polynomial K) (RatFunc K) Q))).intDegree = -k := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  rw [RatFunc.intDegree_branchPointAut_swap_zero_two]
  simp [hP0, hQ0, Polynomial.natTrailingDegree_eq_zero.2 (.inr hP),
    Polynomial.natTrailingDegree_eq_zero.2 (.inr hQ)]

end TauCeti.RatFunc
