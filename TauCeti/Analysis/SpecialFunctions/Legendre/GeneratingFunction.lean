/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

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

In the theorem names, `legP` stands for `Pₙ(z)`, that is, for the evaluation
`((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)` displayed in the statements;
it is not a separate definition.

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

/-- `P₀(z) = 1`. -/
private theorem legP_zero (z : ℂ) :
    ((shiftedLegendre 0).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) = 1 := by
  simp [shiftedLegendre]

/-- Bonnet's recurrence for the Legendre polynomials at `z`:
`(n + 2) Pₙ₊₂(z) = (2n + 3) z Pₙ₊₁(z) - (n + 1) Pₙ(z)`. -/
private theorem legP_succ_succ (n : ℕ) (z : ℂ) :
    ((n : ℂ) + 2) * ((shiftedLegendre (n + 2)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) =
      (2 * n + 3) * z * ((shiftedLegendre (n + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) -
        ((n : ℂ) + 1) * ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℂ)).eval ((1 - z) / 2))
    (shiftedLegendre_succ_succ n)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast,
    Polynomial.map_ofNat, Polynomial.map_one, Polynomial.map_X, eval_sub, eval_mul, eval_add,
    eval_natCast, eval_ofNat, eval_one, eval_X] at h
  linear_combination h

/-- Bonnet's recurrence as a differential equation for the formal generating function
`G = ∑ₙ Pₙ(z) Xⁿ`: `(1 - 2zX + X²) G' = (z - X) G`. -/
private theorem mk_legP_ode (z : ℂ) :
    (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
        PowerSeries.derivative (PowerSeries.mk fun n =>
          ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)) =
      (PowerSeries.C z - PowerSeries.X) * PowerSeries.mk fun n =>
          ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  have hP1 : ((shiftedLegendre 1).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) = z := by
    simp [shiftedLegendre, Finset.sum_range_succ]
    ring
  have h0 := legP_succ_succ 0 z
  rw [legP_zero, hP1] at h0
  set P : ℕ → ℂ := fun n => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)
  rw [show (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.derivative (PowerSeries.mk P) = PowerSeries.derivative (PowerSeries.mk P) -
        PowerSeries.C (2 * z) * (PowerSeries.X * PowerSeries.derivative (PowerSeries.mk P)) +
        PowerSeries.X * (PowerSeries.X * PowerSeries.derivative (PowerSeries.mk P)) by ring,
    sub_mul, mul_comm (PowerSeries.C z)]
  ext n
  rcases n with _ | _ | n
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C]
    simp only [P, legP_zero, hP1]
    ring
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul_C]
    simp only [P, legP_zero, hP1]
    push_cast at h0 ⊢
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
    rw [Derivation.leibniz, PowerSeries.derivative_pow, hQ, Derivation.map_one_eq_zero,
      smul_eq_mul, smul_eq_mul, show 2 - 1 = 1 from rfl, pow_one, Nat.cast_ofNat,
      show PowerSeries.C (2 * z) = 2 * PowerSeries.C z by rw [map_mul, map_ofNat]]
    have h := mk_legP_ode z
    rw [show PowerSeries.C (2 * z) = 2 * PowerSeries.C z by rw [map_mul, map_ofNat]] at h
    linear_combination (2 * G) * h
  · simp [G, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_two, PowerSeries.coeff_mul,
      legP_zero]

/-- The formal generating function of the Legendre polynomials at `z` is the product of the
binomial series of `(1 - ζ₁X)^{-1/2}` and `(1 - ζ₂X)^{-1/2}` when `ζ₁ + ζ₂ = 2z` and `ζ₁ζ₂ = 1`. -/
private theorem rescale_binomialSeries_mul_eq_mk_legP {z ζ₁ ζ₂ : ℂ} (hs : ζ₁ + ζ₂ = 2 * z)
    (hp : ζ₁ * ζ₂ = 1) :
    PowerSeries.rescale (-ζ₁) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ)) *
        PowerSeries.rescale (-ζ₂) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ)) =
      PowerSeries.mk fun n => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) := by
  set B : ℂ → PowerSeries ℂ := fun ζ =>
    PowerSeries.rescale (-ζ) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ))
  -- `(1 + X) B² = 1` for the binomial series `B` of `(1 + X)^{-1/2}`, rescaled by `X ↦ -ζX`
  have hB (ζ : ℂ) : (1 - PowerSeries.C ζ * PowerSeries.X) * B ζ ^ 2 = 1 := by
    have h1 : PowerSeries.binomialSeries ℂ (1 : ℂ) = 1 + PowerSeries.X := by
      simpa using PowerSeries.binomialSeries_nat (A := ℂ) (R := ℂ) 1
    have h : (1 + PowerSeries.X) * PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ) ^ 2 = 1 := by
      rw [← h1, pow_two, ← PowerSeries.binomialSeries_add, ← PowerSeries.binomialSeries_add]
      norm_num
    have := congrArg (PowerSeries.rescale (-ζ)) h
    rwa [map_mul, map_add, map_one, map_pow, PowerSeries.rescale_X, map_neg, neg_mul,
      ← sub_eq_add_neg] at this
  have hc (ζ : ℂ) : PowerSeries.constantCoeff (B ζ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.binomialSeries_coeff, Ring.choose_zero_right, pow_zero, one_smul, one_mul]
  have hQ : 1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2 =
      (1 - PowerSeries.C ζ₁ * PowerSeries.X) * (1 - PowerSeries.C ζ₂ * PowerSeries.X) := by
    rw [← hs, map_add]
    have : PowerSeries.C ζ₁ * PowerSeries.C ζ₂ = (1 : PowerSeries ℂ) := by
      rw [← map_mul, hp, map_one]
    linear_combination -(PowerSeries.X ^ 2 : PowerSeries ℂ) * this
  have hQ0 : (1 - PowerSeries.C (2 * z) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℂ) ≠ 0 :=
    fun h0 => by simpa using congrArg PowerSeries.constantCoeff h0
  -- both sides are square roots of `(1 - 2zX + X²)⁻¹` with constant coefficient `1`
  have hsq : (B ζ₁ * B ζ₂) ^ 2 = (PowerSeries.mk fun n =>
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)) ^ 2 := by
    refine mul_left_cancel₀ hQ0 ?_
    rw [mk_legP_sq_mul_eq_one, hQ]
    linear_combination (hB ζ₂) * ((1 - PowerSeries.C ζ₁ * PowerSeries.X) * B ζ₁ ^ 2) + hB ζ₁
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_right fun hneg => ?_
  have h0 := congrArg PowerSeries.constantCoeff hneg
  rw [map_mul, hc, hc, map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk, legP_zero] at h0
  norm_num at h0

/-- The generating function of the Legendre polynomials in the product form: if
`ζ₁ + ζ₂ = 2z`, `ζ₁ζ₂ = 1` and `|hζ₁|, |hζ₂| < 1`, then `∑ₙ Pₙ(z) hⁿ = (1 - 2zh + h²)^{-1/2}`. -/
private theorem hasSum_legP_mul_pow_of_add_of_mul {z ζ₁ ζ₂ h : ℂ} (hs : ζ₁ + ζ₂ = 2 * z)
    (hp : ζ₁ * ζ₂ = 1) (h₁ : ‖h * ζ₁‖ < 1) (h₂ : ‖h * ζ₂‖ < 1) :
    HasSum (fun n : ℕ => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * h ^ n)
      ((1 - 2 * z * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  set b : ℂ → ℕ → ℂ := fun ζ n => PowerSeries.coeff n
    (PowerSeries.rescale (-ζ) (PowerSeries.binomialSeries ℂ (-1 / 2 : ℂ))) * h ^ n
  -- the binomial series of `(1 - ζh)^{-1/2}` converges absolutely to the principal power
  have key (ζ : ℂ) (hζ : ‖h * ζ‖ < 1) :
      Summable (fun n => ‖b ζ n‖) ∧ HasSum (b ζ) ((1 - h * ζ) ^ (-1 / 2 : ℂ)) := by
    have hF := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℂ))
    have hmem : -(h * ζ) ∈ Metric.eball (0 : ℂ) 1 := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_neg]
    have hterm (n : ℕ) : _root_.binomialSeries ℂ (-1 / 2 : ℂ) n (fun _ => -(h * ζ)) = b ζ n := by
      rw [_root_.binomialSeries_apply, List.ofFn_const, List.prod_replicate]
      simp only [b]
      rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, smul_eq_mul,
        mul_one, neg_pow, neg_pow, mul_pow]
      ring
    refine ⟨?_, ?_⟩
    · simpa only [hterm] using (_root_.binomialSeries ℂ (-1 / 2 : ℂ)).summable_norm_apply
        (Metric.eball_subset_eball hF.r_le hmem)
    · have := hF.hasSum hmem
      rw [zero_add, ← sub_eq_add_neg] at this
      simpa only [hterm] using this
  obtain ⟨hs₁, hB₁⟩ := key ζ₁ h₁
  obtain ⟨hs₂, hB₂⟩ := key ζ₂ h₂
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
  simp only [b]
  rw [← Finset.mem_antidiagonal.1 hkl, pow_add]
  ring

/-- **The generating function of the Legendre polynomials** (DLMF 14.7.19, and its complex form
of DLMF §14.21(iii)): for every `z : ℂ`, every square root `w` of `z² - 1` and
`|h| < min (|z + w|, |z - w|)`, `∑ₙ Pₙ(z) hⁿ = (1 - 2zh + h²)^{-1/2}`, with the principal power. -/
theorem hasSum_legP_mul_pow {z w h : ℂ} (hw : w ^ 2 = z ^ 2 - 1) (h₁ : ‖h‖ < ‖z + w‖)
    (h₂ : ‖h‖ < ‖z - w‖) :
    HasSum (fun n : ℕ => ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * h ^ n)
      ((1 - 2 * z * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  have hp : (z + w) * (z - w) = 1 := by linear_combination -hw
  -- `|z ± w| = |z ∓ w|⁻¹`, so `|h (z ± w)| < 1`
  have hnorm : ‖z + w‖ * ‖z - w‖ = 1 := by rw [← norm_mul, hp, norm_one]
  refine hasSum_legP_mul_pow_of_add_of_mul (by ring) hp ?_ ?_
  · rw [norm_mul]
    calc ‖h‖ * ‖z + w‖ < ‖z - w‖ * ‖z + w‖ := by gcongr; exact (norm_nonneg h).trans_lt h₁
      _ = 1 := by rw [mul_comm, hnorm]
  · rw [norm_mul]
    calc ‖h‖ * ‖z - w‖ < ‖z + w‖ * ‖z - w‖ := by gcongr; exact (norm_nonneg h).trans_lt h₂
      _ = 1 := hnorm

/-- The generating function (DLMF 14.7.19) for `-1 ≤ x ≤ 1` and `|h| < 1`. -/
theorem hasSum_legP_mul_pow_of_abs_le_one {x : ℝ} (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) {h : ℂ}
    (hh : ‖h‖ < 1) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) * h ^ n)
      ((1 - 2 * x * h + h ^ 2) ^ (-1 / 2 : ℂ)) := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
  refine hasSum_legP_mul_pow (w := Real.sqrt (1 - x ^ 2) * I) ?_ ?_ ?_
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt h1]
    push_cast
    ring
  · rw [norm_add_mul_I, Real.sq_sqrt h1, add_sub_cancel, Real.sqrt_one]
    exact hh
  · rw [sub_eq_add_neg, ← neg_mul, ← ofReal_neg, norm_add_mul_I, neg_sq, Real.sq_sqrt h1,
      add_sub_cancel, Real.sqrt_one]
    exact hh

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
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (x ^ 2 - 1) ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; linarith
  refine hasSum_legP_mul_pow (w := Real.sqrt (x ^ 2 - 1)) ?_ ?_ ?_
  · rw [← ofReal_pow, Real.sq_sqrt h1]
    push_cast
    ring
  · rw [← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  · rwa [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]

/-- **The expansion at infinity** (DLMF 14.7.21, and its complex form of DLMF §14.21(iii)): for
every `z : ℂ`, every square root `w` of `z² - 1` and `|h| > max (|z + w|, |z - w|)`,
`∑ₙ Pₙ(z) / hⁿ⁺¹ = h⁻¹ (1 - 2zh⁻¹ + h⁻²)^{-1/2}`, with the principal power. For real `h > 1` the
right side is the printed `(1 - 2zh + h²)^{-1/2}`; for `h < -1` it is its negative. -/
theorem hasSum_legP_mul_inv_pow_succ {z w h : ℂ} (hw : w ^ 2 = z ^ 2 - 1) (h₁ : ‖z + w‖ < ‖h‖)
    (h₂ : ‖z - w‖ < ‖h‖) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) * (h ^ (n + 1))⁻¹)
      (h⁻¹ * (1 - 2 * z * h⁻¹ + h⁻¹ ^ 2) ^ (-1 / 2 : ℂ)) := by
  have hp : (z + w) * (z - w) = 1 := by linear_combination -hw
  have hnorm : ‖z + w‖ * ‖z - w‖ = 1 := by rw [← norm_mul, hp, norm_one]
  have hpos₁ : 0 < ‖z + w‖ := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one hp)
  have hpos₂ : 0 < ‖z - w‖ := norm_pos_iff.2 (right_ne_zero_of_mul_eq_one hp)
  have hh : 0 < ‖h‖ := hpos₁.trans h₁
  -- `|h⁻¹| < |z ∓ w|⁻¹ = |z ± w|`
  have hinv (a b : ℝ) (ha : 0 < a) (hab : a * b = 1) (hlt : a < ‖h‖) : ‖h⁻¹‖ < b := by
    rw [norm_inv, inv_lt_iff_one_lt_mul₀ hh, ← hab]
    exact (mul_lt_mul_of_pos_right hlt (pos_of_mul_pos_right (hab ▸ one_pos) ha.le)).trans_eq
      (mul_comm _ _)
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
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
  refine hasSum_legP_mul_inv_pow_succ (w := Real.sqrt (1 - x ^ 2) * I) ?_ ?_ ?_
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt h1]
    push_cast
    ring
  · rw [norm_add_mul_I, Real.sq_sqrt h1, add_sub_cancel, Real.sqrt_one]
    exact hh
  · rw [sub_eq_add_neg, ← neg_mul, ← ofReal_neg, norm_add_mul_I, neg_sq, Real.sq_sqrt h1,
      add_sub_cancel, Real.sqrt_one]
    exact hh

/-- The expansion at infinity (DLMF 14.7.21) for `x ≥ 1` and `|h| > x + (x² - 1)^{1/2}`. -/
theorem hasSum_legP_mul_inv_pow_succ_of_one_le {x : ℝ} (hx : 1 ≤ x) {h : ℂ}
    (hh : x + Real.sqrt (x ^ 2 - 1) < ‖h‖) :
    HasSum (fun n : ℕ =>
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - (x : ℂ)) / 2) * (h ^ (n + 1))⁻¹)
      (h⁻¹ * (1 - 2 * x * h⁻¹ + h⁻¹ ^ 2) ^ (-1 / 2 : ℂ)) := by
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (x ^ 2 - 1) ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; linarith
  refine hasSum_legP_mul_inv_pow_succ (w := Real.sqrt (x ^ 2 - 1)) ?_ ?_ ?_
  · rw [← ofReal_pow, Real.sq_sqrt h1]
    push_cast
    ring
  · rwa [← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [Real.sqrt_nonneg (x ^ 2 - 1)]

end Complex
