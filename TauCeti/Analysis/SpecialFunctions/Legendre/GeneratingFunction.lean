/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues
import TauCeti.RingTheory.PowerSeries.Binomial

/-!
# The generating function of the Legendre polynomials

The Legendre polynomial `Pₙ(z)` is Mathlib's shifted Legendre polynomial
`Polynomial.shiftedLegendre n`, mapped to `ℂ` and evaluated at `(1 - z)/2`. Its generating function
is `∑ₙ Pₙ(z) hⁿ = (1 - 2zh + h²)^{-1/2}` with the principal power (DLMF 14.7.19), and the
expansion at infinity is `∑ₙ Pₙ(z) h^{-n-1} = h⁻¹ (1 - 2zh⁻¹ + h⁻²)^{-1/2}` (DLMF 14.7.21, with the
sign corrected for `h < -1`).

Let `w` be a square root of `z² - 1`, so that `1 - 2zh + h² = (1 - (z + w)h)(1 - (z - w)h)` and
`(z + w)(z - w) = 1`. The first expansion holds for `|h| < min (|z + w|, |z - w|)`, and the second
for `|h| > max (|z + w|, |z - w|)`; on `-1 ≤ x ≤ 1` both moduli are `1`, and for `x ≥ 1` they are
`x ∓ (x² - 1)^{1/2}`. In `ℂ⟦X⟧` Bonnet's recurrence gives `(1 - 2zX + X²) G² = 1` for the
formal generating function `G = ∑ₙ Pₙ(z) Xⁿ`, so `G` is the product of the binomial series of
`(1 - (z ± w)X)^{-1/2}`; on the disc both series converge absolutely and the product of their sums
is the principal power, because both factors have positive real part.

## Main results

* `Complex.legP_succ_succ`: Bonnet's recurrence for `Pₙ(z) = P*ₙ((1 - z)/2)` at complex arguments.
* `Complex.mk_legP_sq_mul_eq_one`: the formal identity `(1 - 2zX + X²) G² = 1` in `ℂ⟦X⟧`.
* `Complex.hasSum_legP_mul_pow`: **the generating function** (DLMF 14.7.19 and its complex form
  of DLMF §14.21(iii)), `∑ₙ Pₙ(z) hⁿ = (1 - 2zh + h²)^{-1/2}` for `|h| < |z ± w|`.
* `Complex.hasSum_legP_mul_pow_of_abs_le_one`, `Complex.hasSum_legP_mul_pow_of_norm_lt_sub_sqrt`:
  the real forms for `-1 ≤ x ≤ 1`, `|h| < 1`, and for `x ≥ 1`, `|h| < x - (x² - 1)^{1/2}`.
* `Complex.hasSum_legP_mul_inv_pow_succ`: **the expansion at infinity** (DLMF 14.7.21 and its
  complex form), `∑ₙ Pₙ(z) / hⁿ⁺¹ = h⁻¹ (1 - 2zh⁻¹ + h⁻²)^{-1/2}` for `|h| > |z ± w|`.
* `Complex.hasSum_legP_mul_inv_pow_succ_of_abs_le_one`,
  `Complex.hasSum_legP_mul_inv_pow_succ_of_one_le`: the real forms for `-1 ≤ x ≤ 1`, `|h| > 1`,
  and for `x ≥ 1`, `|h| > x + (x² - 1)^{1/2}`.
* `Complex.ofReal_legP`: at a real argument `Pₙ` is the real polynomial evaluation.
* `Real.hasSum_legP_mul_pow_of_abs_le_one`: the generating function in real arithmetic for
  `-1 ≤ x ≤ 1` and `|h| < 1`.

In the theorem names, `legP` stands for `Pₙ(z)`, that is, for the evaluation
`((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)` displayed in the statements;
it is not a separate definition. In the `Real` namespace, `legP` stands for the real evaluation
`((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2)`, which `Complex.ofReal_legP`
relates to the complex one.

## Attribution

Adapted from lean-DLMF (https://github.com/bjbraams/lean-DLMF),
`DLMF/Legendre/GeneratingPolynomials.lean` (`GeneratingSeries.generatingSeries_ode`,
`GeneratingSeries.quadratic_generatingSeries_sq`, `GeneratingSeries.sq_inj`,
`GeneratingSeries.binomialSeries_mul`, `GeneratingSeries.generating`), rewritten for Mathlib's
`Polynomial.shiftedLegendre` and Mathlib's binomial series.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, §15·1.
* N. M. Temme, *Special Functions*, (6.46).
* DLMF, *NIST Digital Library of Mathematical Functions*, 14.7.19, 14.7.21, §14.21(iii).
-/

public section

open Polynomial

namespace Complex

/-- The Legendre polynomial of degree zero takes the value `1` at every complex argument. -/
theorem legP_zero (z : ℂ) :
    ((shiftedLegendre 0).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) = 1 := by
  simp

/-- The Legendre polynomial of degree one takes the value `z` at the complex argument `z`. -/
theorem legP_one (z : ℂ) :
    ((shiftedLegendre 1).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) = z := by
  simp only [shiftedLegendre_one, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_X, eval_sub, eval_one, eval_mul, eval_ofNat, eval_X]
  ring

/-- Bonnet's recurrence for the Legendre polynomials at `z`:
`(n + 2) Pₙ₊₂(z) = (2n + 3) z Pₙ₊₁(z) - (n + 1) Pₙ(z)`. -/
theorem legP_succ_succ (n : ℕ) (z : ℂ) :
    ((n : ℂ) + 2) * ((shiftedLegendre (n + 2)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) =
      (2 * n + 3) * z * ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) -
        ((n : ℂ) + 1) * ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  have h := TauCeti.shiftedLegendre_eval₂_succ_succ n ((1 - z) / 2)
  simp only [eval₂_eq_eval_map] at h
  linear_combination h

/-- Bonnet's recurrence as a differential equation for the formal generating function
`G = ∑ₙ Pₙ(z) Xⁿ`: `(1 - 2zX + X²) G' = (z - X) G`. -/
private theorem mk_legP_ode (z : ℂ) :
    (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.derivative (PowerSeries.mk fun n =>
          ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)) =
      (PowerSeries.C z - PowerSeries.X) * PowerSeries.mk fun n =>
          ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  have h0 : 2 * ((shiftedLegendre 2).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) =
      3 * z ^ 2 - 1 := by
    have h := legP_succ_succ 0 z
    simp only [Nat.cast_zero, zero_add, mul_zero, legP_zero, legP_one, mul_one] at h
    linear_combination h
  set P : ℕ → ℂ := fun n => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)
  -- Put each power of X on the left so coefficient extraction uses the shift lemmas.
  have hdistrib : (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.derivative (PowerSeries.mk P) = PowerSeries.derivative (PowerSeries.mk P) -
        PowerSeries.C (2 * z) * (PowerSeries.X * PowerSeries.derivative (PowerSeries.mk P)) +
        PowerSeries.X * (PowerSeries.X * PowerSeries.derivative (PowerSeries.mk P)) := by ring
  rw [hdistrib, sub_mul, mul_comm (PowerSeries.C z)]
  ext n
  rcases n with _ | _ | n
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C]
    simp only [P, zero_add, legP_zero, legP_one, Nat.cast_zero, mul_one, mul_zero, sub_zero,
      add_zero, one_mul]
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul_C]
    simp only [P, zero_add, Nat.reduceAdd, Nat.cast_one, legP_zero, legP_one, Nat.cast_zero,
      mul_one, add_zero]
    linear_combination h0
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C]
    have := legP_succ_succ (n + 1) z
    push_cast at this ⊢
    linear_combination this

/-- The formal generating function `G = ∑ₙ Pₙ(z) Xⁿ` of the Legendre polynomials satisfies
`(1 - 2zX + X²) G² = 1` in `ℂ⟦X⟧`: `G` is the formal power series of `(1 - 2zX + X²)^{-1/2}`. -/
theorem mk_legP_sq_mul_eq_one (z : ℂ) :
    (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
        (PowerSeries.mk fun n =>
          ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)) ^ 2 = 1 := by
  set G : PowerSeries ℂ := PowerSeries.mk fun n =>
    ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)
  refine PowerSeries.derivative.ext ?_ ?_
  · -- `(QG²)' = Q'G² + 2G (QG') = Q'G² + 2(z - X)G² = 0`
    have hQ : PowerSeries.derivative
        (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) =
          -PowerSeries.C (2 * z) + 2 * PowerSeries.X := by
      simp [two_mul]
    have hC : PowerSeries.C (2 * z) = 2 * PowerSeries.C z := by rw [map_mul, map_ofNat]
    rw [Derivation.leibniz, PowerSeries.derivative_pow, hQ]
    simp only [Derivation.map_one_eq_zero, hC, smul_eq_mul, Nat.add_one_sub_one, pow_one,
      Nat.cast_ofNat]
    have h := mk_legP_ode z
    rw [hC] at h
    linear_combination (2 * G) * h
  · simp only [map_mul, map_add, map_sub, map_pow, map_one, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero, zero_pow two_ne_zero, add_zero,
      G, PowerSeries.constantCoeff_mk, legP_zero, one_pow, mul_one]

/-- The formal generating function of the Legendre polynomials at `z` is the product of the
binomial series of `(1 - ζ₁X)^{-1/2}` and `(1 - ζ₂X)^{-1/2}` when `ζ₁ + ζ₂ = 2z` and `ζ₁ζ₂ = 1`. -/
private theorem rescale_binomialSeries_mul_eq_mk_legP {z ζ₁ ζ₂ : ℂ} (hs : ζ₁ + ζ₂ = 2 * z)
    (hp : ζ₁ * ζ₂ = 1) :
    PowerSeries.rescale (-ζ₁) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ)) *
        PowerSeries.rescale (-ζ₂) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ)) =
      PowerSeries.mk fun n => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  have hB (ζ : ℂ) :
      PowerSeries.rescale (-ζ) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ)) =
        (1 - PowerSeries.C ζ * PowerSeries.X).binomialPow (-1 / 2 : ℂ) := by
    rw [← PowerSeries.binomialPow_one_add_X,
      PowerSeries.rescale_binomialPow (by simp)]
    simp only [map_add, map_one, PowerSeries.rescale_X, map_neg, neg_mul, sub_eq_add_neg]
  have hQ : 1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2 =
      (1 - PowerSeries.C ζ₁ * PowerSeries.X) * (1 - PowerSeries.C ζ₂ * PowerSeries.X) := by
    rw [← hs, map_add]
    have : PowerSeries.C ζ₁ * PowerSeries.C ζ₂ = (1 : PowerSeries ℂ) := by
      rw [← map_mul, hp, map_one]
    linear_combination -(PowerSeries.X ^ 2 : PowerSeries ℂ) * this
  rw [hB, hB, ← PowerSeries.binomialPow_mul (by simp) (by simp), ← hQ]
  set Q := 1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2
  set G := PowerSeries.mk fun n =>
    ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by simp [Q]
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    simp only [G, PowerSeries.constantCoeff_mk, legP_zero]
  -- Squaring is injective on series with constant coefficient one.
  apply (PowerSeries.binomialPow_left_inj
    (PowerSeries.constantCoeff_binomialPow hQ0 _) hG0 (Units.mk0 (2 : ℂ) (by norm_num))).mp
  simp only [Units.val_mk0]
  rw [PowerSeries.binomialPow_ofNat (PowerSeries.constantCoeff_binomialPow hQ0 _) 2,
    PowerSeries.binomialPow_ofNat hG0 2]
  have hQne : Q ≠ 0 := by
    intro h
    simp [h] at hQ0
  refine mul_right_cancel₀ hQne ?_
  rw [PowerSeries.pow_binomialPow_mul_eq_one hQ0 (by norm_num : 2 • (-1 / 2 : ℂ) = -1)]
  exact ((mul_comm _ _).trans (mk_legP_sq_mul_eq_one z)).symm

/-- The generating function of the Legendre polynomials in the product form: if
`ζ₁ + ζ₂ = 2z`, `ζ₁ζ₂ = 1` and `|hζ₁|, |hζ₂| < 1`, then `∑ₙ Pₙ(z) hⁿ = (1 - 2zh + h²)^{-1/2}`. -/
private theorem hasSum_legP_mul_pow_of_add_of_mul {z ζ₁ ζ₂ h : ℂ} (hs : ζ₁ + ζ₂ = 2 * z)
    (hp : ζ₁ * ζ₂ = 1) (h₁ : ‖h * ζ₁‖ < 1) (h₂ : ‖h * ζ₂‖ < 1) :
    HasSum (fun n : ℕ => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * h ^ n)
      ((1 - 2 * z * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  obtain ⟨hs₁, hB₁⟩ := summable_norm_and_hasSum_rescale_binomialSeries (-1 / 2) h₁
  obtain ⟨hs₂, hB₂⟩ := summable_norm_and_hasSum_rescale_binomialSeries (-1 / 2) h₂
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs₁ hs₂
  rw [hB₁.tsum_eq, hB₂.tsum_eq] at hprod
  have hre (ζ : ℂ) (hζ : ‖h * ζ‖ < 1) : 0 < (1 - h * ζ).re := by
    have := Complex.re_le_norm (h * ζ)
    simp only [sub_re, one_re]
    linarith
  rw [show 1 - 2 * z * h + h ^ 2 = (1 - h * ζ₁) * (1 - h * ζ₂) by
      rw [← hs]; linear_combination -h ^ 2 * hp,
    TauCeti.mul_cpow_of_re_pos (hre ζ₁ h₁) (hre ζ₂ h₂), hprod]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hs₁ hs₂).of_norm.hasSum.congr_fun
    fun n => ?_
  have hc := congrArg (PowerSeries.coeff n) (rescale_binomialSeries_mul_eq_mk_legP hs hp)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hc
  rw [← hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
  ring

/-- The two roots associated to a Legendre argument have product and norm product one. -/
private theorem legP_roots_mul_and_norm {z w : ℂ} (hw : w ^ 2 = z ^ 2 - 1) :
    (z + w) * (z - w) = 1 ∧ ‖z + w‖ * ‖z - w‖ = 1 := by
  have hp : (z + w) * (z - w) = 1 := by linear_combination -hw
  exact ⟨hp, by rw [← norm_mul, hp, norm_one]⟩

/-- **The generating function of the Legendre polynomials** (DLMF 14.7.19, and its complex form
of DLMF §14.21(iii)): for every `z : ℂ`, every square root `w` of `z² - 1` and
`|h| < min (|z + w|, |z - w|)`, `∑ₙ Pₙ(z) hⁿ = (1 - 2zh + h²)^{-1/2}`, with the principal power. -/
theorem hasSum_legP_mul_pow {z w h : ℂ} (hw : w ^ 2 = z ^ 2 - 1) (h₁ : ‖h‖ < ‖z + w‖)
    (h₂ : ‖h‖ < ‖z - w‖) :
    HasSum (fun n : ℕ => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * h ^ n)
      ((1 - 2 * z * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  obtain ⟨hp, hnorm⟩ := legP_roots_mul_and_norm hw
  -- `|z ± w| = |z ∓ w|⁻¹`, so `|h (z ± w)| < 1`
  refine hasSum_legP_mul_pow_of_add_of_mul (by ring) hp ?_ ?_
  · rwa [norm_mul, eq_inv_of_mul_eq_one_left hnorm,
      mul_inv_lt_iff₀ (norm_pos_iff.2 (right_ne_zero_of_mul_eq_one hp)), one_mul]
  · rwa [norm_mul, eq_inv_of_mul_eq_one_right hnorm,
      mul_inv_lt_iff₀ (norm_pos_iff.2 (left_ne_zero_of_mul_eq_one hp)), one_mul]

/-- The two Legendre roots have unit norm on the real interval `[-1, 1]`. -/
private theorem legP_roots_of_abs_le_one {x : ℝ} (hx : 0 ≤ 1 - x ^ 2) :
    ((Real.sqrt (1 - x ^ 2) : ℂ) * I) ^ 2 = (x : ℂ) ^ 2 - 1 ∧
      ‖(x : ℂ) + Real.sqrt (1 - x ^ 2) * I‖ = 1 ∧
      ‖(x : ℂ) - Real.sqrt (1 - x ^ 2) * I‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hx]
    push_cast
    ring
  · rw [norm_add_mul_I, Real.sq_sqrt hx, add_sub_cancel, Real.sqrt_one]
  · rw [sub_eq_add_neg, ← neg_mul, ← ofReal_neg, norm_add_mul_I, neg_sq, Real.sq_sqrt hx,
      add_sub_cancel, Real.sqrt_one]

/-- The two Legendre roots are nonnegative real numbers when `x ≥ 1`. -/
private theorem legP_roots_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (Real.sqrt (x ^ 2 - 1) : ℂ) ^ 2 = (x : ℂ) ^ 2 - 1 ∧
      ‖(x : ℂ) + Real.sqrt (x ^ 2 - 1)‖ = x + Real.sqrt (x ^ 2 - 1) ∧
      ‖(x : ℂ) - Real.sqrt (x ^ 2 - 1)‖ = x - Real.sqrt (x ^ 2 - 1) := by
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (x ^ 2 - 1) ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← ofReal_pow, Real.sq_sqrt h1]
    push_cast
    ring
  · rw [← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]

/-- The generating function (DLMF 14.7.19) for `-1 ≤ x ≤ 1` and `|h| < 1`. -/
theorem hasSum_legP_mul_pow_of_abs_le_one {x : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) {h : ℂ}
    (hh : ‖h‖ < 1) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) * h ^ n)
      ((1 - 2 * x * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  obtain ⟨hw, hplus, hminus⟩ := legP_roots_of_abs_le_one (x := x) (by nlinarith)
  exact hasSum_legP_mul_pow hw (by rwa [hplus]) (by rwa [hminus])

/-- The generating function (DLMF 14.7.19) for `x ≥ 1` and `|h| < x - (x² - 1)^{1/2}`. For
`-1 < x < 1` the hypothesis reads `|h| < x` (the real square root of a negative number is `0`),
which lies inside the disc `|h| < 1`; for `x ≤ -1` it is never satisfied. -/
theorem hasSum_legP_mul_pow_of_norm_lt_sub_sqrt {x : ℝ} {h : ℂ}
    (hh : ‖h‖ < x - Real.sqrt (x ^ 2 - 1)) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) * h ^ n)
      ((1 - 2 * x * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  rcases lt_or_ge x 1 with hx | hx
  · have hlt : ‖h‖ < x := hh.trans_le (sub_le_self _ (Real.sqrt_nonneg _))
    exact hasSum_legP_mul_pow_of_abs_le_one (by linarith [norm_nonneg h]) hx.le (hlt.trans hx)
  obtain ⟨hw, hplus, hminus⟩ := legP_roots_of_one_le hx
  apply hasSum_legP_mul_pow hw
  · rw [hplus]
    linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  · rwa [hminus]

/-- **The expansion at infinity** (DLMF 14.7.21, and its complex form of DLMF §14.21(iii)): for
every `z : ℂ`, every square root `w` of `z² - 1` and `|h| > max (|z + w|, |z - w|)`,
`∑ₙ Pₙ(z) / hⁿ⁺¹ = h⁻¹ (1 - 2zh⁻¹ + h⁻²)^{-1/2}`, with the principal power. For real `h > 1` the
right side is the printed `(1 - 2zh + h²)^{-1/2}`; for `h < -1` it is its negative. -/
theorem hasSum_legP_mul_inv_pow_succ {z w h : ℂ} (hw : w ^ 2 = z ^ 2 - 1) (h₁ : ‖z + w‖ < ‖h‖)
    (h₂ : ‖z - w‖ < ‖h‖) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * (h ^ (n + 1))⁻¹)
      (h⁻¹ * (1 - 2 * z * h⁻¹ + h⁻¹ ^ 2) ^ (-1 / 2 : ℂ)) := by
  obtain ⟨hp, hnorm⟩ := legP_roots_mul_and_norm hw
  have hpos₁ : 0 < ‖z + w‖ := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one hp)
  have hpos₂ : 0 < ‖z - w‖ := norm_pos_iff.2 (right_ne_zero_of_mul_eq_one hp)
  -- `|h⁻¹| < |z ∓ w|⁻¹ = |z ± w|`
  have hinv (a b : ℝ) (ha : 0 < a) (hab : a * b = 1) (hlt : a < ‖h‖) : ‖h⁻¹‖ < b := by
    rw [eq_inv_of_mul_eq_one_right hab, norm_inv]
    exact inv_strictAnti₀ ha hlt
  have hs := (hasSum_legP_mul_pow hw (hinv _ _ hpos₂ (by rw [mul_comm, hnorm]) h₂)
    (hinv _ _ hpos₁ hnorm h₁)).mul_left h⁻¹
  refine hs.congr_fun fun n => ?_
  rw [inv_pow, pow_succ, mul_inv]
  ring

/-- The expansion at infinity (DLMF 14.7.21) for `-1 ≤ x ≤ 1` and `|h| > 1`. -/
theorem hasSum_legP_mul_inv_pow_succ_of_abs_le_one {x : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) {h : ℂ}
    (hh : 1 < ‖h‖) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) * (h ^ (n + 1))⁻¹)
      (h⁻¹ * (1 - 2 * x * h⁻¹ + h⁻¹ ^ 2) ^ (-1 / 2 : ℂ)) := by
  obtain ⟨hw, hplus, hminus⟩ := legP_roots_of_abs_le_one (x := x) (by nlinarith)
  exact hasSum_legP_mul_inv_pow_succ hw (by rwa [hplus]) (by rwa [hminus])

/-- The expansion at infinity (DLMF 14.7.21) for `x ≥ 1` and `|h| > x + (x² - 1)^{1/2}`. -/
theorem hasSum_legP_mul_inv_pow_succ_of_one_le {x : ℝ} (hx : 1 ≤ x) {h : ℂ}
    (hh : x + Real.sqrt (x ^ 2 - 1) < ‖h‖) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) * (h ^ (n + 1))⁻¹)
      (h⁻¹ * (1 - 2 * x * h⁻¹ + h⁻¹ ^ 2) ^ (-1 / 2 : ℂ)) := by
  obtain ⟨hw, hplus, hminus⟩ := legP_roots_of_one_le hx
  apply hasSum_legP_mul_inv_pow_succ hw
  · rwa [hplus]
  · rw [hminus]
    linarith [Real.sqrt_nonneg (x ^ 2 - 1)]

/-- At a real argument the Legendre polynomial is the real polynomial evaluation. -/
@[simp, norm_cast]
theorem ofReal_legP (n : ℕ) (x : ℝ) :
    ((((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) : ℝ) : ℂ) =
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) := by
  rw [show Int.castRingHom ℂ = ofRealHom.comp (Int.castRingHom ℝ) from RingHom.ext_int _ _,
    ← Polynomial.map_map, show (1 - (x : ℂ)) / 2 = ofRealHom ((1 - x) / 2) by simp,
    Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]

end Complex

namespace Real

/-- The generating function (DLMF 14.7.19) in real arithmetic: for `-1 ≤ x ≤ 1` and `|h| < 1`,
`∑ₙ Pₙ(x) hⁿ = (1 - 2xh + h²)^{-1/2}`. -/
theorem hasSum_legP_mul_pow_of_abs_le_one {x : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) {h : ℝ}
    (hh : |h| < 1) :
    HasSum (fun n : ℕ ↦ ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) * h ^ n)
      ((1 - 2 * x * h + h ^ 2) ^ (-1 / 2 : ℝ)) := by
  have hpos : 0 ≤ 1 - 2 * x * h + h ^ 2 := by nlinarith [sq_nonneg (h - x)]
  rw [← Complex.hasSum_ofReal, Complex.ofReal_cpow hpos]
  push_cast
  exact Complex.hasSum_legP_mul_pow_of_abs_le_one hx₀ hx₁ (by rwa [Complex.norm_real])

end Real
