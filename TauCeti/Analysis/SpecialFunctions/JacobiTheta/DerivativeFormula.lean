/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product

/-!
# Jacobi's derivative formula and the sine products of the theta functions

With the nome `q = e^{iπτ}`, `Q = q²` and `0 < τ.im`, the theta constants are the products
(DLMF 20.4.2–20.4.5)

  `θ₁′(0|τ) = 2 q^{1/4} ∏_{n ≥ 1} (1 - q^{2n})³`,
  `θ₂(0|τ) = 2 q^{1/4} ∏_{n ≥ 1} (1 - q^{2n}) (1 + q^{2n})²`,
  `θ₃(0|τ) = ∏_{n ≥ 1} (1 - q^{2n}) (1 + q^{2n-1})²`,
  `θ₄(0|τ) = ∏_{n ≥ 1} (1 - q^{2n}) (1 - q^{2n-1})²`,

where `q^{1/4} = e^{iπτ/4}` (`TauCeti.hasDerivAt_jacobiThetaOne_zero`,
`TauCeti.jacobiThetaTwo_zero_eq_mul_tprod`, `TauCeti.jacobiTheta_eq_tprod`,
`TauCeti.jacobiThetaFour_zero_eq_tprod`). Euler's identity
`∏_{n ≥ 1} (1 + qⁿ) ∏_{n ≥ 1} (1 - q^{2n-1}) = 1`
(`TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd`) shows that the product of the last three
is the first, which is **Jacobi's derivative formula**

  `θ₁′(0|τ) = θ₂(0|τ) θ₃(0|τ) θ₄(0|τ)`.

Since Dedekind's `η(τ) = q^{1/12} ∏_{n ≥ 1} (1 - q^{2n})`, the first product is also
`θ₁′(0|τ) = 2 η(τ)³`.

Dividing the product formulas of the four functions by the theta constants gives their
**sine products** (DLMF 20.5.5–20.5.8): for every complex `z`,

  `θ₁(z|τ) = θ₁′(0|τ) sin z ∏_{n ≥ 1} sin(nπτ + z) sin(nπτ - z) / sin²(nπτ)`,
  `θ₂(z|τ) = θ₂(0|τ) cos z ∏_{n ≥ 1} cos(nπτ + z) cos(nπτ - z) / cos²(nπτ)`,
  `θ₃(z|τ) = θ₃(0|τ) ∏_{n ≥ 1} cos((n - ½)πτ + z) cos((n - ½)πτ - z) / cos²((n - ½)πτ)`,
  `θ₄(z|τ) = θ₄(0|τ) ∏_{n ≥ 1} sin((n - ½)πτ + z) sin((n - ½)πτ - z) / sin²((n - ½)πτ)`,

as unconditionally convergent products. Unlike the product formulas in the nome, these display the
zeros of the theta functions in `z` directly: for instance the `n`-th factor for `θ₁` vanishes
exactly at the points `±nπτ + mπ`, `m ∈ ℤ`.

## Main results

* `TauCeti.deriv_jacobiThetaOne_zero`: Jacobi's derivative formula
  `θ₁′(0|τ) = θ₂(0|τ) θ₃(0|τ) θ₄(0|τ)`.
* `TauCeti.deriv_jacobiThetaOne_zero_eq_eta`: `θ₁′(0|τ) = 2 η(τ)³`.
* `TauCeti.jacobiThetaOne_eq_deriv_mul_sin_mul_tprod`,
  `TauCeti.jacobiThetaTwo_eq_mul_cos_mul_tprod`,
  `TauCeti.hasProd_jacobiThetaThree_div_jacobiThetaThree_zero`,
  `TauCeti.hasProd_jacobiThetaFour_div_jacobiThetaFour_zero`: the sine products, with
  `TauCeti.multipliable_sin_add_mul_sin_sub_div_sin_sq` and
  `TauCeti.multipliable_cos_add_mul_cos_sub_div_cos_sq` for the convergence of the first two.
* `TauCeti.jacobiThetaThree_eq_mul_tprod`, `TauCeti.jacobiThetaFour_eq_mul_tprod`: the products
  of `θ₃` and `θ₄` with the theta constants as prefactors, as for `θ₁` and `θ₂`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.41, pp. 470–472,
  and §21.42, Ex. 1, p. 473.
* D. Mumford, *Tata Lectures on Theta I*, Ch. I §13, Prop. 13.1, p. 64.
* K. Chandrasekharan, *Elliptic Functions*, Grundlehren 281, Springer, 1985, Ch. V, Thm. 5, p. 67,
  and Ch. VIII (1.3)–(1.5), p. 122.
* NIST *Digital Library of Mathematical Functions*, §§20.4, 20.5(i) and 23.15.9.
-/

public section

open Complex
open scoped Real ModularForm

namespace TauCeti

/-! ### Jacobi's derivative formula -/

/-- **Jacobi's derivative formula**: for `0 < τ.im`,
`θ₁′(0|τ) = θ₂(0|τ) θ₃(0|τ) θ₄(0|τ)` (DLMF 20.4.6; Whittaker–Watson §21.41). -/
theorem deriv_jacobiThetaOne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (jacobiThetaOne · τ) 0 =
      jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ * jacobiThetaFour 0 τ := by
  have hq := UpperHalfPlane.norm_exp_pi_I_mul_lt_one_iff.2 hτ
  -- with `q = e^{iπτ}`, Euler's identity `∏ (1 + qⁿ) ∏ (1 - q^{2n-1}) = 1`, after splitting
  -- `∏ (1 + qⁿ)` into its odd and even factors
  have heuler := tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
  rw [tprod_one_add_pow_eq_tprod_one_add_pow_odd_mul hq,
    ← UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq] at heuler
  rw [(hasDerivAt_jacobiThetaOne_zero hτ).deriv, jacobiThetaTwo_zero_eq_mul_tprod hτ,
    jacobiThetaThree_zero, jacobiTheta_eq_tprod hτ, jacobiThetaFour_zero_eq_tprod hτ]
  linear_combination (-2 * cexp (π * I * τ / 4) *
    (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 3 *
      ((∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) *
          (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1))) + 1)) * heuler

/-- `θ₁′(0|τ) = 2 η(τ)³` for `0 < τ.im`, with Mathlib's Dedekind eta function
`ModularForm.eta` (DLMF 23.15.9; Chandrasekharan, Ch. VIII (1.5)). -/
theorem deriv_jacobiThetaOne_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (jacobiThetaOne · τ) 0 = 2 * η τ ^ 3 := by
  rw [(hasDerivAt_jacobiThetaOne_zero hτ).deriv, ModularForm.eta_eq_exp_mul_tprod, mul_pow,
    ← exp_natCast_mul, ← mul_assoc]
  congr 3
  push_cast
  ring

/-! ### The sine products -/

/-- `e^{2i(n + 1)πτ} = Qⁿ⁺¹` with `Q = e^{2iπτ}`. -/
private theorem exp_two_mul_I_mul_succ_mul (τ : ℂ) (n : ℕ) :
    cexp (2 * I * ((n + 1) * π * τ)) = cexp (2 * π * I * τ) ^ (n + 1) := by
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

/-- `e^{2i(n + ½)πτ} = q^{2n+1}` with `q = e^{iπτ}`. -/
private theorem exp_two_mul_I_mul_add_half_mul (τ : ℂ) (n : ℕ) :
    cexp (2 * I * ((n + 1 / 2) * π * τ)) = cexp (π * I * τ) ^ (2 * n + 1) := by
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

/-- For `0 < τ.im`, with `Q = e^{2iπτ}`, the sine factors `sin(nπτ + z) sin(nπτ - z) / sin²(nπτ)`
are the factors `(1 - Qⁿ w) (1 - Qⁿ w⁻¹)` of the theta product at `w = e^{2iz}` divided by
`(1 - Qⁿ)²`. -/
private theorem hasProd_sin_add_mul_sin_sub_div_sin_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦
        sin ((n + 1) * π * τ + z) * sin ((n + 1) * π * τ - z) / sin ((n + 1) * π * τ) ^ 2)
      ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * I * z)) *
          (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * I * z))⁻¹)) /
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) := by
  have hQ := UpperHalfPlane.norm_exp_two_pi_I_mul_lt_one_iff.2 hτ
  have hE : Multipliable fun n : ℕ ↦ 1 - cexp (2 * π * I * τ) ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul hQ 1
  rw [sq, ← hE.tprod_mul hE]
  refine ((multipliable_qTheta hQ _).hasProd.div₀ (hE.mul hE).hasProd ?_).congr_fun fun n ↦ ?_
  · rw [hE.tprod_mul hE]
    exact mul_ne_zero (tprod_one_sub_pow_ne_zero hQ) (tprod_one_sub_pow_ne_zero hQ)
  · rw [sin_add_mul_sin_sub_div_sin_sq, exp_two_mul_I_mul_succ_mul, exp_neg, sq]

/-- For `0 < τ.im`, with `Q = e^{2iπτ}`, the cosine factors
`cos(nπτ + z) cos(nπτ - z) / cos²(nπτ)` are the factors `(1 - Qⁿ w) (1 - Qⁿ w⁻¹)` of the theta
product at `w = -e^{2iz}` divided by `(1 + Qⁿ)²`. -/
private theorem hasProd_cos_add_mul_cos_sub_div_cos_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦
        cos ((n + 1) * π * τ + z) * cos ((n + 1) * π * τ - z) / cos ((n + 1) * π * τ) ^ 2)
      ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * -cexp (2 * I * z)) *
          (1 - cexp (2 * π * I * τ) ^ (n + 1) * (-cexp (2 * I * z))⁻¹)) /
        (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) := by
  have hQ := UpperHalfPlane.norm_exp_two_pi_I_mul_lt_one_iff.2 hτ
  have hP := multipliable_one_add_pow hQ
  rw [sq, ← hP.tprod_mul hP]
  refine ((multipliable_qTheta hQ _).hasProd.div₀ (hP.mul hP).hasProd ?_).congr_fun fun n ↦ ?_
  · rw [hP.tprod_mul hP]
    exact mul_ne_zero (tprod_one_add_pow_ne_zero hQ) (tprod_one_add_pow_ne_zero hQ)
  · rw [cos_add_mul_cos_sub_div_cos_sq, exp_two_mul_I_mul_succ_mul, exp_neg, inv_neg, mul_neg,
      mul_neg, sub_neg_eq_add, sub_neg_eq_add, sq]

/-- The sine product of `θ₁` converges: for `0 < τ.im` and every complex `z`,
`∏_{n ≥ 1} sin(nπτ + z) sin(nπτ - z) / sin²(nπτ)` is multipliable. -/
theorem multipliable_sin_add_mul_sin_sub_div_sin_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Multipliable fun n : ℕ ↦
      sin ((n + 1) * π * τ + z) * sin ((n + 1) * π * τ - z) / sin ((n + 1) * π * τ) ^ 2 :=
  (hasProd_sin_add_mul_sin_sub_div_sin_sq z hτ).multipliable

/-- The cosine product of `θ₂` converges: for `0 < τ.im` and every complex `z`,
`∏_{n ≥ 1} cos(nπτ + z) cos(nπτ - z) / cos²(nπτ)` is multipliable. -/
theorem multipliable_cos_add_mul_cos_sub_div_cos_sq (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Multipliable fun n : ℕ ↦
      cos ((n + 1) * π * τ + z) * cos ((n + 1) * π * τ - z) / cos ((n + 1) * π * τ) ^ 2 :=
  (hasProd_cos_add_mul_cos_sub_div_cos_sq z hτ).multipliable

/-- **The sine product of `θ₁`**: for `0 < τ.im` and every complex `z`,
`θ₁(z|τ) = θ₁′(0|τ) sin z ∏_{n ≥ 1} sin(nπτ + z) sin(nπτ - z) / sin²(nπτ)` (DLMF 20.5.5). The
product converges by `TauCeti.multipliable_sin_add_mul_sin_sub_div_sin_sq`. -/
theorem jacobiThetaOne_eq_deriv_mul_sin_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaOne z τ = deriv (jacobiThetaOne · τ) 0 * sin z * ∏' n : ℕ,
      sin ((n + 1) * π * τ + z) * sin ((n + 1) * π * τ - z) / sin ((n + 1) * π * τ) ^ 2 := by
  have hE := tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_mul_lt_one_iff.2 hτ)
  rw [(hasProd_sin_add_mul_sin_sub_div_sin_sq z hτ).tprod_eq,
    (hasDerivAt_jacobiThetaOne_zero hτ).deriv, jacobiThetaOne_eq_qTheta_mul_tprod z hτ, qTheta_def,
    sub_eq_add_neg (π * I * τ / 4), exp_add (π * I * τ / 4), exp_neg]
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * I * z)) *
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * I * z))⁻¹) = T
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) = E at hE ⊢
  rw [one_sub_exp_two_mul_I_mul]
  field_simp
  linear_combination (-sin z * T) * I_sq

/-- **The cosine product of `θ₂`**: for `0 < τ.im` and every complex `z`,
`θ₂(z|τ) = θ₂(0|τ) cos z ∏_{n ≥ 1} cos(nπτ + z) cos(nπτ - z) / cos²(nπτ)` (DLMF 20.5.6). The
product converges by `TauCeti.multipliable_cos_add_mul_cos_sub_div_cos_sq`. -/
theorem jacobiThetaTwo_eq_mul_cos_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaTwo z τ = jacobiThetaTwo 0 τ * cos z * ∏' n : ℕ,
      cos ((n + 1) * π * τ + z) * cos ((n + 1) * π * τ - z) / cos ((n + 1) * π * τ) ^ 2 := by
  have hP := tprod_one_add_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_mul_lt_one_iff.2 hτ)
  rw [(hasProd_cos_add_mul_cos_sub_div_cos_sq z hτ).tprod_eq, jacobiThetaTwo_zero_eq_mul_tprod hτ,
    jacobiThetaTwo_eq_qTheta_mul_tprod z hτ, qTheta_def, sub_neg_eq_add, one_add_exp_two_mul_I_mul,
    sub_eq_add_neg, exp_add (π * I * τ / 4), exp_neg]
  generalize ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * -cexp (2 * I * z)) *
    (1 - cexp (2 * π * I * τ) ^ (n + 1) * (-cexp (2 * I * z))⁻¹) = T
  generalize ∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1)) = P at hP ⊢
  field_simp

/-- **The cosine product of `θ₃`**: for `0 < τ.im` and every complex `z`,
`θ₃(z|τ) / θ₃(0|τ) = ∏_{n ≥ 1} cos((n - ½)πτ + z) cos((n - ½)πτ - z) / cos²((n - ½)πτ)`
(DLMF 20.5.7). -/
theorem hasProd_jacobiThetaThree_div_jacobiThetaThree_zero (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦ cos ((n + 1 / 2) * π * τ + z) * cos ((n + 1 / 2) * π * τ - z) /
        cos ((n + 1 / 2) * π * τ) ^ 2)
      (jacobiThetaThree z τ / jacobiThetaThree 0 τ) := by
  have hq := UpperHalfPlane.norm_exp_pi_I_mul_lt_one_iff.2 hτ
  refine ((hasProd_jacobiThetaThree z hτ).div₀ (hasProd_jacobiThetaThree 0 hτ)
    (jacobiThetaThree_zero_ne_zero hτ)).congr_fun fun n ↦ ?_
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  rw [mul_div_mul_left _ _ (one_sub_pow_ne_zero hq (by omega)), cos_add_mul_cos_sub_div_cos_sq,
    exp_two_mul_I_mul_add_half_mul, sq]

/-- **The sine product of `θ₄`**: for `0 < τ.im` and every complex `z`,
`θ₄(z|τ) / θ₄(0|τ) = ∏_{n ≥ 1} sin((n - ½)πτ + z) sin((n - ½)πτ - z) / sin²((n - ½)πτ)`
(DLMF 20.5.8). -/
theorem hasProd_jacobiThetaFour_div_jacobiThetaFour_zero (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasProd (fun n : ℕ ↦ sin ((n + 1 / 2) * π * τ + z) * sin ((n + 1 / 2) * π * τ - z) /
        sin ((n + 1 / 2) * π * τ) ^ 2)
      (jacobiThetaFour z τ / jacobiThetaFour 0 τ) := by
  have hq := UpperHalfPlane.norm_exp_pi_I_mul_lt_one_iff.2 hτ
  refine ((hasProd_jacobiThetaFour z hτ).div₀ (hasProd_jacobiThetaFour 0 hτ)
    (jacobiThetaFour_zero_ne_zero hτ)).congr_fun fun n ↦ ?_
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  rw [mul_div_mul_left _ _ (one_sub_pow_ne_zero hq (by omega)), sin_add_mul_sin_sub_div_sin_sq,
    exp_two_mul_I_mul_add_half_mul, sq]

/-- **The cosine product of `θ₃`** with the theta constant as prefactor: for `0 < τ.im` and every
complex `z`, `θ₃(z|τ) = θ₃(0|τ) ∏_{n ≥ 1} cos((n - ½)πτ + z) cos((n - ½)πτ - z) / cos²((n - ½)πτ)`
(DLMF 20.5.7). The product converges by
`TauCeti.hasProd_jacobiThetaThree_div_jacobiThetaThree_zero`. -/
theorem jacobiThetaThree_eq_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaThree z τ = jacobiThetaThree 0 τ * ∏' n : ℕ,
      cos ((n + 1 / 2) * π * τ + z) * cos ((n + 1 / 2) * π * τ - z) /
        cos ((n + 1 / 2) * π * τ) ^ 2 := by
  rw [(hasProd_jacobiThetaThree_div_jacobiThetaThree_zero z hτ).tprod_eq,
    mul_div_cancel₀ _ (jacobiThetaThree_zero_ne_zero hτ)]

/-- **The sine product of `θ₄`** with the theta constant as prefactor: for `0 < τ.im` and every
complex `z`, `θ₄(z|τ) = θ₄(0|τ) ∏_{n ≥ 1} sin((n - ½)πτ + z) sin((n - ½)πτ - z) / sin²((n - ½)πτ)`
(DLMF 20.5.8). The product converges by
`TauCeti.hasProd_jacobiThetaFour_div_jacobiThetaFour_zero`. -/
theorem jacobiThetaFour_eq_mul_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaFour z τ = jacobiThetaFour 0 τ * ∏' n : ℕ,
      sin ((n + 1 / 2) * π * τ + z) * sin ((n + 1 / 2) * π * τ - z) /
        sin ((n + 1 / 2) * π * τ) ^ 2 := by
  rw [(hasProd_jacobiThetaFour_div_jacobiThetaFour_zero z hτ).tprod_eq,
    mul_div_cancel₀ _ (jacobiThetaFour_zero_ne_zero hτ)]

end TauCeti
