/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.RandomPolynomial.ZeroGram
import TauCeti.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Kac's zero intensity

For a polynomial `∑ i, a i * t ^ i` of degree `n` with independent standard normal coefficients,
Kac's formula gives the mean number of zeros in a Borel set `B` as `∫_B ρₙ`, where

`ρₙ(t) = π⁻¹ (1/(1 − t²)² − (n + 1)² t^{2n}/(1 − t^{2n+2})²)^{1/2}`

is `TauCeti.kacIntensity n`. Kac's formula
(`ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_eq_setLIntegral`) is the Edelman–Kostlan
formula for the monomials `1, t, …, tⁿ` with the identity covariance. This file shows that `ρₙ` is
almost everywhere equal to the Edelman–Kostlan zero intensity of the monomials (they agree away from
`t = ±1`), that for `n ≥ 1` the Gram expression of the monomials is positive on all of `ℝ`, and that
the four intervals cut out by `−1`, `0` and `1` carry the same integral of `ρₙ`, which is finite
since `ρₙ ≤ n / π`. Positivity of the Gram expression implies the positive-variance hypothesis of
the Edelman–Kostlan formula `TauCeti.lintegral_encard_zeros_eq`, by
`Matrix.PosSemidef.dotProduct_mulVec_pos_of_zeroGram_pos`.

## Main results

* `Matrix.PosDef.zeroGram_pow_pos`: for `n ≥ 1` and a positive definite covariance, the Gram
  expression of the monomials `1, t, …, tⁿ` is positive at every `t`.
* `TauCeti.zeroIntensity_one_pow`: away from `t = ±1` the Edelman–Kostlan zero intensity of the
  monomials is `ρₙ(t)`.
* `TauCeti.kacIntensity_eq_sqrt_sum_div`: away from `t = ±1`, a formula for `ρₙ(t)` without poles,
  in terms of sums with nonnegative terms.
* `TauCeti.kacIntensity_le`: `ρₙ ≤ n / π` everywhere.
* `TauCeti.kacIntensity_neg` and `TauCeti.kacIntensity_inv`: `ρₙ(−t) = ρₙ(t)` and, for `t ≠ 0`,
  `ρₙ(t⁻¹) = t² ρₙ(t)`.
* `TauCeti.setLIntegral_kacIntensity_neg`: `∫_{−s} ρₙ = ∫_s ρₙ` for every set `s`.
* `TauCeti.lintegral_kacIntensity_Iio_neg_one`, `TauCeti.lintegral_kacIntensity_Ioo_neg_one_zero`,
  `TauCeti.lintegral_kacIntensity_Ioo_zero_one` and `TauCeti.lintegral_kacIntensity_Ioi_one`:
  each of `(−∞, −1)`, `(−1, 0)`, `(0, 1)` and `(1, ∞)` carries `∫₀¹ ρₙ`.
* `TauCeti.lintegral_kacIntensity`: `∫ ρₙ = 4 ∫₀¹ ρₙ`; in particular `ρₙ` is integrable
  (`TauCeti.integrable_kacIntensity`).
* `TauCeti.kacIntensity_one`: away from `t = ±1`, `ρ₁` is the Cauchy density `1 / (π (1 + t²))`,
  and `TauCeti.integral_kacIntensity_one`: `∫₀¹ ρ₁ = 1/4`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 2.1 with equations (2)–(3) and §2.4.
-/

public section

noncomputable section

open MeasureTheory Matrix Pointwise

namespace TauCeti

/-- Kac's zero intensity
`ρₙ(t) = π⁻¹ (1/(1 − t²)² − (n + 1)² t^{2n}/(1 − t^{2n+2})²)^{1/2}` of a polynomial of degree `n`
with independent standard normal coefficients. At `t = ±1` both denominators vanish and the
value is `0`. -/
def kacIntensity (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2) /
    Real.pi

/-- Kac's intensity in terms of its defining formula. -/
theorem kacIntensity_def (n : ℕ) (t : ℝ) :
    kacIntensity n t = Real.sqrt (1 / (1 - t ^ 2) ^ 2 -
      ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2) / Real.pi := (rfl)

/-- Kac's intensity is nonnegative. -/
theorem kacIntensity_nonneg (n : ℕ) (t : ℝ) : 0 ≤ kacIntensity n t :=
  div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le

/-- At `t = ±1`, where both denominators vanish, Kac's intensity takes the junk value `0`. -/
theorem kacIntensity_of_sq_eq_one (n : ℕ) {t : ℝ} (ht : t ^ 2 = 1) : kacIntensity n t = 0 := by
  have h : t ^ (2 * n + 2) = 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, ht, one_pow]
  simp [kacIntensity, ht, h]

/-- In degree zero, Kac's intensity vanishes identically: a nonzero constant has no zeros. -/
@[simp]
theorem kacIntensity_zero (t : ℝ) : kacIntensity 0 t = 0 := by
  simp [kacIntensity]

/-- In degree one, Kac's intensity away from `t = ±1` is the Cauchy density
`1 / (π (1 + t²))` of the zero `−a₀/a₁` of a random line. -/
theorem kacIntensity_one {t : ℝ} (ht : t ^ 2 ≠ 1) :
    kacIntensity 1 t = 1 / (Real.pi * (1 + t ^ 2)) := by
  have hs : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  have key : 1 / (1 - t ^ 2) ^ 2 - ((1 : ℕ) + 1 : ℝ) ^ 2 * t ^ (2 * 1) /
      (1 - t ^ (2 * 1 + 2)) ^ 2 = (1 / (1 + t ^ 2)) ^ 2 := by
    have : 1 - t ^ (2 * 1 + 2) = (1 - t ^ 2) * (1 + t ^ 2) := by ring
    rw [this]
    field_simp
    ring
  rw [kacIntensity, key, Real.sqrt_sq (by positivity), div_div, mul_comm]

/-- In degree one, `∫₀¹ ρ₁ = 1/4`: the single zero of a random line lies in each of the four
intervals cut out by `−1`, `0` and `1` with the same probability. -/
@[simp]
theorem integral_kacIntensity_one : ∫ t in (0 : ℝ)..1, kacIntensity 1 t = 1 / 4 := by
  have h : ∫ t in (0 : ℝ)..1, kacIntensity 1 t =
      ∫ t in (0 : ℝ)..1, 1 / Real.pi * (1 / (1 + t ^ 2)) :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by
      rw [kacIntensity_one (by nlinarith [ht.1, ht.2]), one_div_mul_one_div]
  rw [h, intervalIntegral.integral_const_mul, integral_one_div_one_add_sq, Real.arctan_one,
    Real.arctan_zero, sub_zero]
  field_simp

/-! ### Closed forms of the power sums -/

section Pointwise

open Finset

private theorem sum_pow_mul_pow (n : ℕ) (t : ℝ) :
    (1 - t ^ 2) * ∑ i ∈ range (n + 1), t ^ i * t ^ i = 1 - t ^ (2 * n + 2) := by
  simp_rw [← mul_pow, ← sq]
  rw [mul_neg_geom_sum, ← pow_mul, mul_add, mul_one]

private theorem sum_pow_mul_deriv_pow (n : ℕ) (t : ℝ) :
    (1 - t ^ 2) ^ 2 * ∑ i ∈ range (n + 1), t ^ i * (i * t ^ (i - 1)) =
      t * (1 - (n + 1) * t ^ (2 * n) + n * t ^ (2 * n + 2)) := by
  have h := one_sub_sq_mul_sum_range_mul_pow_sub_one (t ^ 2) n
  rw [← pow_mul, ← pow_mul, mul_add 2 n 1, mul_one] at h
  rw [← h, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases i with _ | i
  · simp
  · rw [Nat.add_sub_cancel, ← pow_mul]
    ring

private theorem sum_deriv_pow_sq (n : ℕ) (t : ℝ) :
    (1 - t ^ 2) ^ 3 * ∑ i ∈ range (n + 1), (i * t ^ (i - 1)) * (i * t ^ (i - 1)) =
      1 + t ^ 2 - (n + 1) ^ 2 * t ^ (2 * n) + (2 * n ^ 2 + 2 * n - 1) * t ^ (2 * n + 2) -
        n ^ 2 * t ^ (2 * n + 4) := by
  have h := one_sub_pow_three_mul_sum_range_sq_mul_pow_sub_one (t ^ 2) n
  rw [← pow_mul, ← pow_mul, ← pow_mul, mul_add 2 n 1, mul_add 2 n 2, mul_one] at h
  rw [← h, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul]
  ring

private theorem sum_deriv_pow_sq_le (n : ℕ) (t : ℝ) :
    ∑ i ∈ range (n + 1), (i * t ^ (i - 1)) * (i * t ^ (i - 1)) ≤
      (n : ℝ) ^ 2 * ∑ i ∈ range (n + 1), t ^ i * t ^ i := by
  rw [sum_range_succ', sum_range_succ]
  simp only [Nat.add_sub_cancel, CharP.cast_eq_zero, zero_mul, add_zero, mul_add]
  calc ∑ i ∈ range n, ((i + 1 : ℕ) * t ^ i) * ((i + 1 : ℕ) * t ^ i)
      ≤ ∑ i ∈ range n, (n : ℝ) ^ 2 * (t ^ i * t ^ i) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast mem_range.1 hi
        have : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
        nlinarith [mul_self_nonneg (t ^ i)]
    _ ≤ _ := by
        rw [← mul_sum]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

/-! ### The monomials for the identity covariance -/

/-- The Gram expression of the monomials `1, t, …, tⁿ` for the identity covariance, written with
power sums. -/
private theorem zeroGram_one_pow_eq (n : ℕ) (t : ℝ) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).zeroGram (fun i t ↦ t ^ (i : ℕ)) t =
      (∑ i ∈ range (n + 1), t ^ i * t ^ i) *
          (∑ i ∈ range (n + 1), (i * t ^ (i - 1)) * (i * t ^ (i - 1))) -
        (∑ i ∈ range (n + 1), t ^ i * (i * t ^ (i - 1))) ^ 2 := by
  simp only [zeroGram_def, one_mulVec, dotProduct, deriv_pow_field]
  simp only [Fin.sum_univ_eq_sum_range (fun i ↦ t ^ i * t ^ i),
    Fin.sum_univ_eq_sum_range (fun i ↦ ((i : ℝ) * t ^ (i - 1)) * (i * t ^ (i - 1))),
    Fin.sum_univ_eq_sum_range (fun i ↦ t ^ i * ((i : ℝ) * t ^ (i - 1)))]

private theorem dotProduct_one_mulVec_pow (n : ℕ) (t : ℝ) :
    (fun i : Fin (n + 1) ↦ t ^ (i : ℕ)) ⬝ᵥ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
        (fun i : Fin (n + 1) ↦ t ^ (i : ℕ)) = ∑ i ∈ range (n + 1), t ^ i * t ^ i := by
  simp only [one_mulVec, dotProduct]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ t ^ i * t ^ i) _

private theorem sum_pow_mul_pow_pos (n : ℕ) (t : ℝ) : 0 < ∑ i ∈ range (n + 1), t ^ i * t ^ i := by
  rw [sum_range_succ']
  simpa using add_pos_of_nonneg_of_pos (sum_nonneg fun i _ ↦ mul_self_nonneg (t ^ (i + 1)))
    one_pos

/-- For `n ≥ 1` and a positive definite covariance `S`, the Gram expression of the monomials
`1, t, …, tⁿ` is positive at every `t`, so the value and the derivative of `∑ i, a i * t ^ i` are
jointly nondegenerate for centred Gaussian coefficients with covariance `S`. -/
theorem _root_.Matrix.PosDef.zeroGram_pow_pos {n : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : S.PosDef) (hn : 1 ≤ n) (t : ℝ) : 0 < S.zeroGram (fun i t ↦ t ^ (i : ℕ)) t := by
  rw [hS.zeroGram_pos_iff]
  intro x y h
  have h0 : x 0 = y 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h1 : t * x 0 + x 1 = t * y 0 + y 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h ⟨1, by omega⟩
  rw [h0] at h1
  ext j
  fin_cases j <;> simp <;> linarith

/-- **Kac's intensity is the Edelman–Kostlan intensity of the monomials.** Away from `t = ±1`,
the zero intensity of `t ↦ ∑ i, a i * t ^ i` for the identity covariance is Kac's intensity
`ρₙ(t)`. -/
theorem zeroIntensity_one_pow {n : ℕ} {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).zeroIntensity (fun i t ↦ t ^ (i : ℕ)) t =
      kacIntensity n t := by
  rw [zeroIntensity_def, zeroGram_one_pow_eq, dotProduct_one_mulVec_pow, kacIntensity]
  have hd : 1 - t ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have hx : 1 - t ^ (2 * n + 2) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul,
      Ne, pow_eq_one_iff_of_nonneg (sq_nonneg t) n.succ_ne_zero]
    exact ht
  have hpos := sum_pow_mul_pow_pos n t
  set Q0 := ∑ i ∈ range (n + 1), t ^ i * t ^ i
  set Q1 := ∑ i ∈ range (n + 1), t ^ i * ((i : ℝ) * t ^ (i - 1))
  set Q2 := ∑ i ∈ range (n + 1), ((i : ℝ) * t ^ (i - 1)) * ((i : ℝ) * t ^ (i - 1))
  have e0 : Q0 = (1 - t ^ (2 * n + 2)) / (1 - t ^ 2) :=
    eq_div_of_mul_eq hd (by rw [mul_comm]; exact sum_pow_mul_pow n t)
  have e1 : Q1 = t * (1 - (n + 1) * t ^ (2 * n) + n * t ^ (2 * n + 2)) / (1 - t ^ 2) ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 hd) (by rw [mul_comm]; exact sum_pow_mul_deriv_pow n t)
  have e2 : Q2 = (1 + t ^ 2 - (n + 1) ^ 2 * t ^ (2 * n) +
      (2 * n ^ 2 + 2 * n - 1) * t ^ (2 * n + 2) - n ^ 2 * t ^ (2 * n + 4)) / (1 - t ^ 2) ^ 3 :=
    eq_div_of_mul_eq (pow_ne_zero 3 hd) (by rw [mul_comm]; exact sum_deriv_pow_sq n t)
  have key : 1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2 =
      (Q0 * Q2 - Q1 ^ 2) / Q0 ^ 2 := by
    rw [e0, e1, e2]
    field_simp
    ring
  rw [key, Real.sqrt_div' _ (sq_nonneg Q0), Real.sqrt_sq hpos.le]
  ring

/-- The Gram expression of the monomials `1, t, …, tⁿ` for the identity covariance as a polynomial
in `t²` with nonnegative coefficients (Lagrange's identity). -/
private theorem sum_pow_mul_sub_sq (n : ℕ) (t : ℝ) :
    (∑ i ∈ range (n + 1), t ^ i * t ^ i) *
          (∑ i ∈ range (n + 1), (i * t ^ (i - 1)) * (i * t ^ (i - 1))) -
        (∑ i ∈ range (n + 1), t ^ i * (i * t ^ (i - 1))) ^ 2 =
      ∑ j ∈ range (n + 1), ∑ i ∈ range j, ((j : ℝ) - i) ^ 2 * (t ^ 2) ^ (i + j - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- The pairs `(i, n + 1)` contribute the squares of the minors `tⁱ (tⁿ⁺¹)′ - tⁿ⁺¹ (tⁱ)′`.
    have h : ∑ i ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - i) ^ 2 * (t ^ 2) ^ (i + (n + 1) - 1) =
        (∑ i ∈ range (n + 1), t ^ i * t ^ i) * ((n + 1 : ℕ) * t ^ n) ^ 2 -
          2 * (∑ i ∈ range (n + 1), t ^ i * (i * t ^ (i - 1))) *
            ((n + 1 : ℕ) * t ^ n * t ^ (n + 1)) +
          (∑ i ∈ range (n + 1), (i * t ^ (i - 1)) * (i * t ^ (i - 1))) * (t ^ (n + 1)) ^ 2 := by
      simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rcases i with _ | i
      · simp
        ring
      · rw [show i + 1 + (n + 1) - 1 = i + n + 1 by omega, Nat.add_sub_cancel]
        push_cast
        ring
    rw [sum_range_succ (fun j ↦ ∑ i ∈ range j, _) (n + 1), ← ih, h]
    simp only [sum_range_succ _ (n + 1), Nat.add_sub_cancel]
    ring

/-- **Kac's intensity without poles.** Away from `t = ±1`,
`ρₙ(t) = (∑_{i < j ≤ n} (j − i)² t^{2(i + j − 1)})^{1/2} / (π ∑_{i ≤ n} t^{2i})`. The right side is
continuous on all of `ℝ`, and the sums are polynomials in `t²` with nonnegative coefficients. -/
theorem kacIntensity_eq_sqrt_sum_div {n : ℕ} {t : ℝ} (ht : t ^ 2 ≠ 1) :
    kacIntensity n t =
      √(∑ j ∈ range (n + 1), ∑ i ∈ range j, ((j : ℝ) - i) ^ 2 * (t ^ 2) ^ (i + j - 1)) /
        (Real.pi * ∑ i ∈ range (n + 1), (t ^ 2) ^ i) := by
  rw [← zeroIntensity_one_pow ht, zeroIntensity_def, zeroGram_one_pow_eq,
    dotProduct_one_mulVec_pow, sum_pow_mul_sub_sq]
  simp only [← sq, pow_right_comm t 2]

/-- The zero intensity of the monomials for the identity covariance agrees with Kac's intensity
almost everywhere: they can differ only at `t = ±1`. -/
theorem zeroIntensity_one_pow_ae_eq (n : ℕ) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).zeroIntensity (fun i t ↦ t ^ (i : ℕ)) =ᵐ[volume]
      kacIntensity n := by
  refine ae_iff.2 (measure_mono_null (fun t ht ↦ ?_)
    ((Set.toFinite ({-1, 1} : Set ℝ)).measure_zero volume))
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact ht (zeroIntensity_one_pow fun h' ↦ (sq_eq_one_iff.1 h').elim h.2 h.1)

/-! ### Bounds and symmetries of Kac's intensity -/

/-- Kac's intensity is at most `n / π` everywhere. -/
theorem kacIntensity_le (n : ℕ) (t : ℝ) : kacIntensity n t ≤ n / Real.pi := by
  by_cases ht : t ^ 2 = 1
  · rw [kacIntensity_of_sq_eq_one n ht]
    positivity
  rw [← zeroIntensity_one_pow ht, zeroIntensity_def, zeroGram_one_pow_eq, dotProduct_one_mulVec_pow]
  have hpos := sum_pow_mul_pow_pos n t
  have hle := sum_deriv_pow_sq_le n t
  rw [div_le_div_iff₀ (mul_pos Real.pi_pos hpos) Real.pi_pos]
  have : Real.sqrt ((∑ i ∈ range (n + 1), t ^ i * t ^ i) *
          (∑ i ∈ range (n + 1), (i * t ^ (i - 1)) * (i * t ^ (i - 1))) -
        (∑ i ∈ range (n + 1), t ^ i * (i * t ^ (i - 1))) ^ 2) ≤
      n * ∑ i ∈ range (n + 1), t ^ i * t ^ i := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (∑ i ∈ range (n + 1), t ^ i * (i * t ^ (i - 1)))]
  nlinarith [Real.pi_pos]

/-- Kac's intensity is even: `ρₙ(−t) = ρₙ(t)`. -/
@[simp]
theorem kacIntensity_neg (n : ℕ) (t : ℝ) : kacIntensity n (-t) = kacIntensity n t := by
  simp only [kacIntensity, neg_sq, (even_two_mul n).neg_pow,
    ((even_two_mul n).add even_two).neg_pow]

/-- Kac's intensity under inversion: `ρₙ(t⁻¹) = t² ρₙ(t)` for `t ≠ 0`. -/
theorem kacIntensity_inv (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    kacIntensity n t⁻¹ = t ^ 2 * kacIntensity n t := by
  have h2n : ∀ s : ℝ, s ^ (2 * n) = (s ^ 2) ^ n := fun s ↦ pow_mul s 2 n
  have h2n2 : ∀ s : ℝ, s ^ (2 * n + 2) = (s ^ 2) ^ n * s ^ 2 := fun s ↦ by rw [pow_add, h2n]
  simp only [kacIntensity, h2n, h2n2, inv_pow]
  set u := t ^ 2
  have hu : u ≠ 0 := pow_ne_zero 2 ht
  have hu0 : 0 ≤ u := sq_nonneg t
  by_cases h1 : u = 1
  · simp [h1]
  have hX : u ^ n ≠ 0 := pow_ne_zero n hu
  have hXu : u ^ n * u ≠ 1 := by
    rw [← pow_succ, Ne, pow_eq_one_iff_of_nonneg hu0 n.succ_ne_zero]
    exact h1
  have e1 : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have e1' : u - 1 ≠ 0 := sub_ne_zero.2 h1
  have : 1 - u ^ n * u ≠ 0 := sub_ne_zero.2 (Ne.symm hXu)
  have : u ^ n * u - 1 ≠ 0 := sub_ne_zero.2 hXu
  have key : 1 / (1 - u⁻¹) ^ 2 - ((n : ℝ) + 1) ^ 2 * (u ^ n)⁻¹ / (1 - (u ^ n)⁻¹ * u⁻¹) ^ 2 =
      u ^ 2 * (1 / (1 - u) ^ 2 - ((n : ℝ) + 1) ^ 2 * u ^ n / (1 - u ^ n * u) ^ 2) := by
    field_simp
    ring
  rw [key, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu0, mul_div_assoc]

/-- Kac's intensity is measurable. -/
@[fun_prop]
theorem measurable_kacIntensity (n : ℕ) : Measurable (kacIntensity n) := by
  unfold kacIntensity
  fun_prop

/-- Kac's intensity is integrable on every bounded interval. -/
theorem intervalIntegrable_kacIntensity (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (kacIntensity n) volume a b :=
  (intervalIntegrable_const (c := (n : ℝ) / Real.pi)).mono_fun'
    (measurable_kacIntensity n).aestronglyMeasurable
    (ae_of_all _ fun t ↦
      (Real.norm_of_nonneg (kacIntensity_nonneg n t)).trans_le (kacIntensity_le n t))

end Pointwise

/-! ### The four quarters of the line -/

section Quarters

open Set

/-- The interval `(0, 1)` carries the mean `∫₀¹ ρₙ`. -/
theorem lintegral_kacIntensity_Ioo_zero_one (n : ℕ) :
    ∫⁻ t in Ioo 0 1, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_kacIntensity n 0 1).1
      (ae_of_all _ (kacIntensity_nonneg n)), setLIntegral_congr Ioo_ae_eq_Ioc]

/-- The integral of Kac's intensity over the reflection `−s` of a set `s` equals its integral
over `s`. -/
theorem setLIntegral_kacIntensity_neg (n : ℕ) (s : Set ℝ) :
    ∫⁻ t in -s, ENNReal.ofReal (kacIntensity n t) =
      ∫⁻ t in s, ENNReal.ofReal (kacIntensity n t) := by
  -- Lebesgue measure is invariant under `t ↦ −t`, and `ρₙ` is even.
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    measurableEmbedding_neg (fun t ↦ ENNReal.ofReal (kacIntensity n t)) s
  simp only [kacIntensity_neg] at h
  exact h

/-- The interval `(−1, 0)` carries the mean `∫₀¹ ρₙ`. -/
theorem lintegral_kacIntensity_Ioo_neg_one_zero (n : ℕ) :
    ∫⁻ t in Ioo (-1) 0, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  rw [show Ioo (-1 : ℝ) 0 = -Ioo 0 1 by rw [neg_Ioo, neg_zero], setLIntegral_kacIntensity_neg,
    lintegral_kacIntensity_Ioo_zero_one]

/-- The interval `(1, ∞)` carries the mean `∫₀¹ ρₙ`. -/
theorem lintegral_kacIntensity_Ioi_one (n : ℕ) :
    ∫⁻ t in Ioi 1, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  -- The substitution `t ↦ t⁻¹` maps `(0, 1)` onto `(1, ∞)`.
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) (f := Inv.inv)
    (f' := fun x ↦ -(x ^ 2)⁻¹) measurableSet_Ioo
    (fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
    inv_injective.injOn (fun t ↦ ENNReal.ofReal (kacIntensity n t))
  rw [image_inv_eq_inv, inv_Ioo_0_left one_pos, inv_one] at h
  rw [h, ← lintegral_kacIntensity_Ioo_zero_one]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx0 : 0 < x ^ 2 := pow_pos hx.1 2
  rw [kacIntensity_inv n hx.1.ne', abs_neg, abs_of_pos (inv_pos.2 hx0),
    ← ENNReal.ofReal_mul (inv_pos.2 hx0).le, ← mul_assoc, inv_mul_cancel₀ hx0.ne', one_mul]

/-- The interval `(−∞, −1)` carries the mean `∫₀¹ ρₙ`. -/
theorem lintegral_kacIntensity_Iio_neg_one (n : ℕ) :
    ∫⁻ t in Iio (-1), ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  rw [← neg_Ioi, setLIntegral_kacIntensity_neg, lintegral_kacIntensity_Ioi_one]

/-- **The integral of Kac's intensity over the line** is `4 ∫₀¹ ρₙ`. -/
theorem lintegral_kacIntensity (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (4 * ∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  -- The four intervals cut out by `−1`, `0` and `1` carry equal integrals, and the three points
  -- are null.
  have hs : (Iio (-1) ∪ Ioo (-1) 0 ∪ Ioo 0 1 ∪ Ioi 1 : Set ℝ) =ᵐ[volume] univ := by
    refine ae_eq_univ.2 (measure_mono_null (fun x hx ↦ ?_)
      ((toFinite ({-1, 0, 1} : Set ℝ)).measure_zero volume))
    simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioo, mem_Ioi, not_or, not_and_or,
      not_lt] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases h2 with h2 | h2
    · exact Or.inl (le_antisymm h2 h1)
    rcases h3 with h3 | h3
    · exact Or.inr (Or.inl (le_antisymm h3 h2))
    · exact Or.inr (Or.inr (le_antisymm h4 h3))
  rw [← setLIntegral_univ, ← setLIntegral_congr hs,
    lintegral_union measurableSet_Ioi (disjoint_left.2 fun x hx (hy : 1 < x) ↦ by
      simp only [mem_union, mem_Iio, mem_Ioo] at hx
      rcases hx with (hx | ⟨-, hx⟩) | ⟨-, hx⟩ <;> linarith),
    lintegral_union measurableSet_Ioo (disjoint_left.2 fun x hx (hy : 0 < x ∧ x < 1) ↦ by
      simp only [mem_union, mem_Iio, mem_Ioo] at hx
      rcases hx with hx | ⟨-, hx⟩ <;> linarith [hy.1]),
    lintegral_union measurableSet_Ioo (disjoint_left.2 fun x (hx : x < -1) hy ↦ by
      linarith [hy.1]),
    lintegral_kacIntensity_Iio_neg_one, lintegral_kacIntensity_Ioo_neg_one_zero,
    lintegral_kacIntensity_Ioo_zero_one, lintegral_kacIntensity_Ioi_one,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- Kac's intensity is integrable on `ℝ`. -/
theorem integrable_kacIntensity (n : ℕ) : Integrable (kacIntensity n) := by
  refine ⟨(measurable_kacIntensity n).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (kacIntensity_nonneg n))).mpr ?_⟩
  rw [lintegral_kacIntensity]
  exact ENNReal.ofReal_lt_top

end Quarters

end TauCeti
