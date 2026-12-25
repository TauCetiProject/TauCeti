/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.RandomPolynomial.ZeroGram
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Kac's zero intensity

For a random polynomial `∑ i ≤ n, a i * t ^ i` with independent standard normal coefficients,
the expected number of zeros per unit length at `t` is Kac's intensity
`ρₙ(t) = π⁻¹ (1/(1 − t²)² − (n + 1)² t^{2n}/(1 − t^{2n+2})²)^{1/2}`. This file defines `ρₙ`
and proves the deterministic facts about it that Kac's formula needs.

## Main results

* `TauCeti.kacIntensity` is `ρₙ`; its value at `t = ±1`, where both denominators vanish, is
  the junk value `0`.
* `Matrix.PosDef.zeroGram_pow_pos`: for a positive definite covariance and `n ≥ 1`, the
  Edelman–Kostlan Gram expression of the monomials `1, t, …, tⁿ` is positive at every `t`.
* `TauCeti.zeroIntensity_one_pow_eq_kacIntensity`: away from `t = ±1`, the Edelman–Kostlan
  zero intensity of the monomials with identity covariance is `ρₙ`.
* `TauCeti.kacIntensity_neg` and `TauCeti.kacIntensity_inv`: `ρₙ(−t) = ρₙ(t)` and
  `ρₙ(1/t) = t² ρₙ(t)`.
* `TauCeti.kacIntensity_le`: `ρₙ ≤ n/π` everywhere.
* `TauCeti.lintegral_kacIntensity`: the integral of `ρₙ` over `ℝ` is four times its integral
  over `[0, 1]`, each of `(−∞, −1)`, `(−1, 0)`, `(0, 1)`, `(1, ∞)` carrying one quarter; in
  particular `ρₙ` is integrable (`TauCeti.integrable_kacIntensity`).

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Bull. Amer. Math. Soc. 32 (1995), Theorem 2.1, equations (2) and (3), and §2.4.
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open Finset (range sum_range_succ sum_range_succ' mem_range)
open scoped ENNReal

namespace TauCeti

/-- Kac's zero intensity
`ρₙ(t) = π⁻¹ (1/(1 − t²)² − (n + 1)² t^{2n}/(1 − t^{2n+2})²)^{1/2}` of a random polynomial of
degree `n` with independent standard normal coefficients. At `t = ±1` both denominators vanish
and the value is `0`. -/
def kacIntensity (n : ℕ) (t : ℝ) : ℝ :=
  √(1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2) /
    Real.pi

/-- Kac's intensity in terms of its defining formula. -/
theorem kacIntensity_def (n : ℕ) (t : ℝ) :
    kacIntensity n t =
      √(1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) / (1 - t ^ (2 * n + 2)) ^ 2) /
        Real.pi := (rfl)

/-! ### Closed forms of the sums -/

/-- The derivative of the geometric sum, in closed form:
`(1 − s)² ∑_{i < n} (i + 1) sⁱ = 1 − (n + 1) sⁿ + n s^{n+1}`. -/
private theorem one_sub_sq_mul_sum_succ_mul_pow (s : ℝ) (n : ℕ) :
    (1 - s) ^ 2 * ∑ i ∈ range n, ((i : ℝ) + 1) * s ^ i =
      1 - (n + 1) * s ^ n + n * s ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- `(1 − s)³ ∑_{i < n} (i + 1)² sⁱ`, in closed form. -/
private theorem one_sub_pow_three_mul_sum_succ_sq_mul_pow (s : ℝ) (n : ℕ) :
    (1 - s) ^ 3 * ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * s ^ i =
      1 + s - (n + 1) ^ 2 * s ^ n + (2 * n ^ 2 + 2 * n - 1) * s ^ (n + 1) -
        n ^ 2 * s ^ (n + 2) := by
  induction n with
  | zero => ring
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- The polynomial identity behind Kac's intensity: with `A = ∑_{i ≤ n} sⁱ`,
`D = ∑_{i < n} (i + 1) sⁱ` and `E = ∑_{i < n} (i + 1)² sⁱ`,
`(1 − s)² (A E − s D²) = A² − (n + 1)² sⁿ`. -/
private theorem one_sub_sq_mul_gram_eq (s : ℝ) (n : ℕ) :
    (1 - s) ^ 2 * ((∑ i ∈ range (n + 1), s ^ i) * ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * s ^ i -
        s * (∑ i ∈ range n, ((i : ℝ) + 1) * s ^ i) ^ 2) =
      (∑ i ∈ range (n + 1), s ^ i) ^ 2 - ((n : ℝ) + 1) ^ 2 * s ^ n := by
  have hA : (1 - s) * ∑ i ∈ range (n + 1), s ^ i = 1 - s * s ^ n := by
    rw [← neg_sub, neg_mul, mul_comm, geom_sum_mul]; ring
  have hD := one_sub_sq_mul_sum_succ_mul_pow s n
  have hE := one_sub_pow_three_mul_sum_succ_sq_mul_pow s n
  rcases eq_or_ne s 1 with rfl | hs
  · simp
  have h1 : (1 - s) ^ 4 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs.symm)
  refine mul_left_cancel₀ h1 ?_
  calc (1 - s) ^ 4 * ((1 - s) ^ 2 * ((∑ i ∈ range (n + 1), s ^ i) *
          ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * s ^ i -
          s * (∑ i ∈ range n, ((i : ℝ) + 1) * s ^ i) ^ 2))
      = (1 - s) ^ 2 * (((1 - s) * ∑ i ∈ range (n + 1), s ^ i) *
          ((1 - s) ^ 3 * ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * s ^ i) -
          s * ((1 - s) ^ 2 * ∑ i ∈ range n, ((i : ℝ) + 1) * s ^ i) ^ 2) := by ring
    _ = (1 - s) ^ 2 * ((1 - s * s ^ n) ^ 2 - ((n : ℝ) + 1) ^ 2 * s ^ n * (1 - s) ^ 2) := by
          rw [hA, hD, hE]; ring
    _ = (1 - s) ^ 4 * ((∑ i ∈ range (n + 1), s ^ i) ^ 2 - ((n : ℝ) + 1) ^ 2 * s ^ n) := by
          rw [← hA]; ring

/-! ### The value and derivative vectors of the monomials -/

variable {n : ℕ}

/-- `q(v,v) = ∑_{i ≤ n} t^{2i}` for the monomials and the identity covariance. -/
private theorem dotProduct_pow_pow (t : ℝ) :
    (fun i : Fin (n + 1) ↦ t ^ (i : ℕ)) ⬝ᵥ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
        (fun i ↦ t ^ (i : ℕ)) = ∑ i ∈ range (n + 1), (t ^ 2) ^ i := by
  rw [one_mulVec, dotProduct, Fin.sum_univ_eq_sum_range (fun i ↦ t ^ i * t ^ i)]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `q(v,w) = t ∑_{i < n} (i + 1) t^{2i}` for the monomials and the identity covariance. -/
private theorem dotProduct_pow_deriv (t : ℝ) :
    (fun i : Fin (n + 1) ↦ t ^ (i : ℕ)) ⬝ᵥ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
        (fun i ↦ deriv (fun t : ℝ ↦ t ^ (i : ℕ)) t) =
      t * ∑ i ∈ range n, ((i : ℝ) + 1) * (t ^ 2) ^ i := by
  simp_rw [one_mulVec, dotProduct, deriv_pow_field]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ t ^ i * ((i : ℝ) * t ^ (i - 1))), sum_range_succ',
    Finset.mul_sum]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- `q(w,w) = ∑_{i < n} (i + 1)² t^{2i}` for the monomials and the identity covariance. -/
private theorem dotProduct_deriv_deriv (t : ℝ) :
    (fun i : Fin (n + 1) ↦ deriv (fun t : ℝ ↦ t ^ (i : ℕ)) t) ⬝ᵥ
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
        (fun i ↦ deriv (fun t : ℝ ↦ t ^ (i : ℕ)) t) =
      ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * (t ^ 2) ^ i := by
  simp_rw [one_mulVec, dotProduct, deriv_pow_field]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ (i : ℝ) * t ^ (i - 1) * ((i : ℝ) * t ^ (i - 1))), sum_range_succ']
  simp only [CharP.cast_eq_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- The geometric sum `∑_{i ≤ n} t^{2i}` is positive. -/
private theorem sum_sq_pow_pos (t : ℝ) : 0 < ∑ i ∈ range (n + 1), (t ^ 2) ^ i := by
  rw [sum_range_succ']
  simpa using add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ by positivity) one_pos

/-- The Gram expression of the monomials with identity covariance satisfies
`(1 − t²)² · zeroGram = q(v,v)² − (n + 1)² t^{2n}`. -/
private theorem one_sub_sq_mul_zeroGram_one_pow (t : ℝ) :
    (1 - t ^ 2) ^ 2 *
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).zeroGram (fun i t ↦ t ^ (i : ℕ)) t =
      (∑ i ∈ range (n + 1), (t ^ 2) ^ i) ^ 2 - ((n : ℝ) + 1) ^ 2 * (t ^ 2) ^ n := by
  rw [zeroGram_def, dotProduct_pow_pow, dotProduct_pow_deriv, dotProduct_deriv_deriv,
    ← one_sub_sq_mul_gram_eq]
  ring

end TauCeti

/-- For positive definite `S` and `n ≥ 1`, the Gram expression of the monomials
`1, t, …, tⁿ` is positive at every `t`: the value vector `(tⁱ)ᵢ` and the derivative vector
`(i tⁱ⁻¹)ᵢ` are linearly independent, as their first two entries `(1, t)` and `(0, 1)` show. -/
theorem Matrix.PosDef.zeroGram_pow_pos {n : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hS : S.PosDef) (hn : n ≠ 0) (t : ℝ) : 0 < S.zeroGram (fun i t ↦ t ^ (i : ℕ)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hS.zeroGram_pos_iff]
  intro x y hxy
  have h0 : x 0 = y 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 0
  have h1 : t * x 0 + x 1 = t * y 0 + y 1 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 1
  ext j
  fin_cases j
  · exact h0
  · simpa [h0] using h1

namespace TauCeti

/-- Away from `t = ±1`, the Edelman–Kostlan zero intensity of the monomials `1, t, …, tⁿ` with
identity covariance is Kac's intensity. -/
theorem zeroIntensity_one_pow_eq_kacIntensity {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).zeroIntensity (fun i t ↦ t ^ (i : ℕ)) t =
      kacIntensity n t := by
  have hA := sum_sq_pow_pos (n := n) t
  have hs : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  have hgeom : 1 - t ^ (2 * n + 2) = (1 - t ^ 2) * ∑ i ∈ range (n + 1), (t ^ 2) ^ i := by
    linear_combination geom_sum_mul (t ^ 2) (n + 1)
  have hG := one_sub_sq_mul_zeroGram_one_pow (n := n) t
  rw [zeroIntensity_def, dotProduct_pow_pow, kacIntensity, mul_comm Real.pi, ← div_div, hgeom,
    pow_mul]
  congr 1
  set A := ∑ i ∈ range (n + 1), (t ^ 2) ^ i
  set G := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).zeroGram (fun i t ↦ t ^ (i : ℕ)) t
  have key : 1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * (t ^ 2) ^ n / ((1 - t ^ 2) * A) ^ 2 =
      G / A ^ 2 := by
    field_simp
    linear_combination -hG
  rw [key, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hA.le]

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

/-- Kac's intensity is nonnegative. -/
theorem kacIntensity_nonneg (n : ℕ) (t : ℝ) : 0 ≤ kacIntensity n t :=
  div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le

/-- Kac's intensity is even: `ρₙ(−t) = ρₙ(t)`. -/
@[simp]
theorem kacIntensity_neg (n : ℕ) (t : ℝ) : kacIntensity n (-t) = kacIntensity n t := by
  rw [kacIntensity, kacIntensity, neg_sq, pow_mul, pow_mul, neg_sq,
    Even.neg_pow ⟨n + 1, by ring⟩]

/-- At `t = ±1`, where both denominators vanish, Kac's intensity takes the junk value `0`. -/
theorem kacIntensity_of_sq_eq_one (n : ℕ) {t : ℝ} (ht : t ^ 2 = 1) : kacIntensity n t = 0 := by
  have h : t ^ (2 * n + 2) = 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, ht, one_pow]
  simp [kacIntensity, ht, h]

/-- Kac's intensity under `t ↦ 1/t`: `ρₙ(1/t) = t² ρₙ(t)` for `t ≠ 0`. -/
theorem kacIntensity_inv (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    kacIntensity n t⁻¹ = t ^ 2 * kacIntensity n t := by
  rcases eq_or_ne (t ^ 2) 1 with h1 | h1
  · rw [kacIntensity_of_sq_eq_one n h1,
      kacIntensity_of_sq_eq_one n (by rw [inv_pow, h1, inv_one]), mul_zero]
  have hs : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr h1.symm
  have hs' : 1 - t ^ (2 * n + 2) ≠ 0 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
    exact sub_ne_zero.mpr
      (Ne.symm ((pow_eq_one_iff_of_nonneg (sq_nonneg t) n.succ_ne_zero).not.mpr h1))
  have key : 1 / (1 - t⁻¹ ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t⁻¹ ^ (2 * n) /
        (1 - t⁻¹ ^ (2 * n + 2)) ^ 2 =
      (t ^ 2) ^ 2 * (1 / (1 - t ^ 2) ^ 2 - ((n : ℝ) + 1) ^ 2 * t ^ (2 * n) /
        (1 - t ^ (2 * n + 2)) ^ 2) := by
    have ha : 1 - t⁻¹ ^ 2 = -(1 - t ^ 2) / t ^ 2 := by field_simp; ring
    have hb : 1 - t⁻¹ ^ (2 * n + 2) = -(1 - t ^ (2 * n + 2)) / t ^ (2 * n + 2) := by
      rw [inv_pow]; field_simp; ring
    rw [ha, hb, inv_pow]
    field_simp
    ring
  rw [kacIntensity, kacIntensity, key, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (sq_nonneg t), mul_div_assoc]

/-- Kac's intensity is at most `n / π`. -/
theorem kacIntensity_le (n : ℕ) (t : ℝ) : kacIntensity n t ≤ n / Real.pi := by
  rcases eq_or_ne (t ^ 2) 1 with h1 | h1
  · rw [kacIntensity_of_sq_eq_one n h1]
    positivity
  rw [← zeroIntensity_one_pow_eq_kacIntensity h1]
  refine (zeroIntensity_le _ _ _).trans ?_
  gcongr
  rw [dotProduct_pow_pow, dotProduct_deriv_deriv]
  have hA := sum_sq_pow_pos (n := n) t
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hA]
  calc ∑ i ∈ range n, ((i : ℝ) + 1) ^ 2 * (t ^ 2) ^ i
      ≤ ∑ i ∈ range n, (n : ℝ) ^ 2 * (t ^ 2) ^ i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
        gcongr
    _ ≤ (n : ℝ) ^ 2 * ∑ i ∈ range (n + 1), (t ^ 2) ^ i := by
        rw [← Finset.mul_sum, sum_range_succ]
        gcongr
        exact le_add_of_nonneg_right (by positivity)

/-- Kac's intensity is measurable. -/
@[fun_prop]
theorem measurable_kacIntensity (n : ℕ) : Measurable (kacIntensity n) := by
  unfold kacIntensity
  fun_prop

/-- The lower integral of `ρₙ` over `(0, 1)` is its integral over `[0, 1]`. -/
theorem setLIntegral_kacIntensity_Ioo_zero_one (n : ℕ) :
    ∫⁻ t in Ioo 0 1, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · refine Measure.integrableOn_of_bounded (M := n / Real.pi) measure_Ioo_lt_top.ne
      (measurable_kacIntensity n).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (kacIntensity_nonneg n t)]
    exact kacIntensity_le n t
  · exact ae_of_all _ (kacIntensity_nonneg n)

/-- The lower integral of `ρₙ` over `(−1, 0)` is its integral over `[0, 1]`. -/
theorem setLIntegral_kacIntensity_Ioo_neg_one_zero (n : ℕ) :
    ∫⁻ t in Ioo (-1) 0, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  have himage : Neg.neg '' Ioo (0 : ℝ) 1 = Ioo (-1) 0 := by simp
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn,
    ← setLIntegral_kacIntensity_Ioo_zero_one]
  simp

/-- The lower integral of `ρₙ` over `(1, ∞)` is its integral over `[0, 1]`. -/
theorem setLIntegral_kacIntensity_Ioi_one (n : ℕ) :
    ∫⁻ t in Ioi 1, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  have himage : Inv.inv '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    rw [Set.image_inv_eq_inv, inv_Ioo_0_left one_pos, inv_one]
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) inv_injective.injOn,
    ← setLIntegral_kacIntensity_Ioo_zero_one]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [kacIntensity_inv n hx.1.ne', abs_neg, abs_of_pos (by have := hx.1; positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ (by
      have := hx.1; positivity), one_mul]

/-- The lower integral of `ρₙ` over `(−∞, −1)` is its integral over `[0, 1]`. -/
theorem setLIntegral_kacIntensity_Iio_neg_one (n : ℕ) :
    ∫⁻ t in Iio (-1), ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  have himage : Neg.neg '' Ioi (1 : ℝ) = Iio (-1) := by simp
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn,
    ← setLIntegral_kacIntensity_Ioi_one]
  simp

/-- The lower integral of `ρₙ` over `ℝ` is four times its integral over `[0, 1]`. -/
theorem lintegral_kacIntensity (n : ℕ) :
    ∫⁻ t, ENNReal.ofReal (kacIntensity n t) =
      ENNReal.ofReal (4 * ∫ t in (0 : ℝ)..1, kacIntensity n t) := by
  have hcover : (Iio (-1) ∪ Ioo (-1) 0 ∪ Ioo 0 1 ∪ Ioi 1 : Set ℝ) =ᵐ[volume] univ := by
    refine ae_eq_univ.mpr (measure_mono_null (fun t ht ↦ ?_)
      ((Set.toFinite ({-1, 0, 1} : Set ℝ)).measure_zero volume))
    simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioo, mem_Ioi, not_or, not_and,
      not_lt] at ht
    simp only [mem_insert_iff, mem_singleton_iff]
    grind
  rw [← setLIntegral_univ, ← setLIntegral_congr hcover,
    lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun t ht ht' ↦ by
      simp only [mem_union, mem_Iio, mem_Ioo] at ht; grind),
    lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun t ht ht' ↦ by
      simp only [mem_union, mem_Iio, mem_Ioo] at ht ht'; grind),
    lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun t ht ht' ↦ by
      simp only [mem_Iio, mem_Ioo] at ht ht'; grind),
    setLIntegral_kacIntensity_Iio_neg_one, setLIntegral_kacIntensity_Ioo_neg_one_zero,
    setLIntegral_kacIntensity_Ioo_zero_one, setLIntegral_kacIntensity_Ioi_one,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

/-- Kac's intensity is integrable on `ℝ`. -/
theorem integrable_kacIntensity (n : ℕ) : Integrable (kacIntensity n) := by
  refine ⟨(measurable_kacIntensity n).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (kacIntensity_nonneg n))).mpr ?_⟩
  rw [lintegral_kacIntensity]
  exact ENNReal.ofReal_lt_top

end TauCeti
