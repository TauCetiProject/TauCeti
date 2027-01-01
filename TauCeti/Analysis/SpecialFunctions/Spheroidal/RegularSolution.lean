/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The solution of the spheroidal factor equation regular at `1`

The substitution `w = (1 - z²) ^ (m / 2) g` in the spheroidal wave equation of order `m : ℕ`, with
eigenvalue parameter `λ` and `γ² = c2`, gives the factor equation

`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`.

The point `z = 1` is a regular singular point with exponents `0` and `-m`, and the nearest other
singular point is `-1`. For all complex `λ` and `γ²` there is exactly one solution `h` that is
analytic at `1` with `h(1) = 1`. In powers of `t = z - 1` its coefficients satisfy

`2 (k + 1) (k + m + 1) h_{k+1} = (λ - (m + k) (m + k + 1)) h_k - γ² (2 h_{k-1} + h_{k-2})`.

They are polynomials in `(λ, γ²)`, and `2 ^ k ‖h_k‖` grows at most polynomially in `k`: for a
natural number `K ≥ m` with `‖λ‖ + 8 ‖γ²‖ ≤ K` one has `2 ^ k ‖h_k‖ ≤ choose (k + K) K`. This bound
is uniform on bounded sets of parameters, so the series converges for `|z - 1| < 2` and is analytic
there jointly in `(λ, γ², z)`.

## Main definitions

* `TauCeti.factorRegularCoeff`: the coefficients `h_k`.
* `TauCeti.factorRegular`: the solution `h`, the sum of the power series in `z - 1`.

## Main results

* `TauCeti.mul_factorRegularCoeff_add_one`: the recurrence, for every `k`.
* `TauCeti.norm_factorRegularCoeff_mul_two_pow_le`: the bound of the coefficients.
* `TauCeti.hasFPowerSeriesOnBall_factorRegular`: the power series converges for `|z - 1| < 2`.
* `TauCeti.factorRegular_one`, `TauCeti.deriv_factorRegular_one`: `h(1) = 1` and
  `h'(1) = (λ - m (m + 1)) / (2 (m + 1))`.
* `TauCeti.factorRegular_ode`: the factor equation for `|z - 1| < 2`.
* `AnalyticAt.eventuallyEq_mul_factorRegular`, `AnalyticOnNhd.eqOn_mul_factorRegular`: a solution
  `g` analytic at `1` is `g(1) h`, near `1` and on every preconnected set in the disc
  `|z - 1| < 2` that contains `1` and on which `g` is analytic.
* `AnalyticAt.eventuallyEq_mul_factorRegular_neg`: the reflected uniqueness result at `-1`.
* `TauCeti.analyticOnNhd_factorRegular`: joint analyticity in `(λ, γ², z)`.

## References

* NIST Digital Library of Mathematical Functions, <https://dlmf.nist.gov/>, §30.2(i), §30.3(i).
* G. Kristensson, *Second Order Differential Equations: Special Functions and Their
  Classification*, Springer, 2010, §8.6.2, p. 160, (8.19).

The coefficients and their recurrence are adapted from B. Braams, `lean-DLMF`
(`DLMF/Spheroidal/Spectrum/FrobeniusSeries.lean`), <https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Filter Metric Set FormalMultilinearSeries

open scoped Topology ENNReal

namespace TauCeti

/-! ### The coefficients -/

/-- The coefficients `h_k` of the solution `∑ h_k (z - 1) ^ k` with `h₀ = 1` of the spheroidal
factor equation `(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0`, with
`lam = λ` and `c2 = γ²`:
`2 (k + 1) (k + m + 1) h_{k+1} = (λ - (m + k) (m + k + 1)) h_k - γ² (2 h_{k-1} + h_{k-2})`, where
`h_{-1} = h_{-2} = 0`. -/
noncomputable def factorRegularCoeff (m : ℕ) (lam c2 : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (lam - m * (m + 1)) / (2 * (m + 1))
  | 2 => ((lam - (m + 1) * (m + 2)) * factorRegularCoeff m lam c2 1 -
      c2 * (2 * factorRegularCoeff m lam c2 0)) / (4 * (m + 2))
  | k + 3 => ((lam - (m + k + 2) * (m + k + 3)) * factorRegularCoeff m lam c2 (k + 2) -
      c2 * (2 * factorRegularCoeff m lam c2 (k + 1) + factorRegularCoeff m lam c2 k)) /
        (2 * (k + 3) * (k + m + 3))

variable (m : ℕ) (lam c2 : ℂ)

/-- The coefficient of index `0` is `1`. -/
@[simp]
theorem factorRegularCoeff_zero : factorRegularCoeff m lam c2 0 = 1 := by
  rw [factorRegularCoeff]

/-- The coefficient of index `1` is `(λ - m (m + 1)) / (2 (m + 1))`, independent of `γ²`. -/
@[simp]
theorem factorRegularCoeff_one :
    factorRegularCoeff m lam c2 1 = (lam - m * (m + 1)) / (2 * (m + 1)) := by
  rw [factorRegularCoeff]

/-- **The recurrence of the coefficients**, with the terms of negative index absent. -/
theorem mul_factorRegularCoeff_add_one (k : ℕ) :
    2 * ((k : ℂ) + 1) * (k + m + 1) * factorRegularCoeff m lam c2 (k + 1) =
      (lam - (m + k) * (m + k + 1)) * factorRegularCoeff m lam c2 k -
        c2 * ((if 1 ≤ k then 2 * factorRegularCoeff m lam c2 (k - 1) else 0) +
          if 2 ≤ k then factorRegularCoeff m lam c2 (k - 2) else 0) := by
  match k with
  | 0 =>
    have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    rw [zero_add, factorRegularCoeff_one, factorRegularCoeff_zero, ite_eq_right (by lia),
      ite_eq_right (by lia)]
    push_cast
    field_simp
    ring
  | 1 =>
    have : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
    rw [one_add_one_eq_two, factorRegularCoeff.eq_3, ite_eq_left le_rfl, ite_eq_right (by lia),
      Nat.sub_self]
    push_cast
    field_simp
    ring
  | k + 2 =>
    have : (k : ℂ) + 3 ≠ 0 := by exact_mod_cast (k + 2).succ_ne_zero
    have : (k : ℂ) + m + 3 ≠ 0 := by exact_mod_cast (k + m + 2).succ_ne_zero
    rw [factorRegularCoeff, ite_eq_left (by lia), ite_eq_left (by lia), Nat.add_sub_cancel,
      Nat.add_succ_sub_one]
    push_cast
    field_simp
    ring

/-- A sequence satisfying the recurrence of the coefficients is a multiple of
`TauCeti.factorRegularCoeff`. -/
private theorem eq_mul_factorRegularCoeff {m : ℕ} {lam c2 : ℂ} {a : ℕ → ℂ}
    (ha : ∀ k : ℕ, 2 * ((k : ℂ) + 1) * (k + m + 1) * a (k + 1) =
      (lam - (m + k) * (m + k + 1)) * a k -
        c2 * ((if 1 ≤ k then 2 * a (k - 1) else 0) + if 2 ≤ k then a (k - 2) else 0)) (k : ℕ) :
    a k = a 0 * factorRegularCoeff m lam c2 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [factorRegularCoeff_zero, mul_one]
    | k + 1 =>
      have h1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have h2 : (k : ℂ) + m + 1 ≠ 0 := by exact_mod_cast (k + m).succ_ne_zero
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2) ?_
      rw [ha, mul_left_comm, mul_factorRegularCoeff_add_one, ih k (by lia), ih (k - 1) (by lia),
        ih (k - 2) (by lia)]
      split_ifs <;> ring

variable {m lam c2} in
/-- The norm of the right side of the recurrence, when `2 ^ i ‖h_i‖ ≤ B` for all `i ≤ k`. -/
private theorem mul_norm_factorRegularCoeff_add_one_le {k : ℕ} {B : ℝ}
    (hB : ∀ i ≤ k, ‖factorRegularCoeff m lam c2 i‖ * 2 ^ i ≤ B) :
    ((k : ℝ) + 1) * (k + m + 1) * (‖factorRegularCoeff m lam c2 (k + 1)‖ * 2 ^ (k + 1)) ≤
      (((m : ℝ) + k) * (m + k + 1) + (‖lam‖ + 8 * ‖c2‖)) * B := by
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ _).trans (hB k le_rfl)
  have hleft : ‖2 * ((k : ℂ) + 1) * (k + m + 1)‖ = 2 * ((k : ℝ) + 1) * (k + m + 1) := by
    exact_mod_cast Complex.norm_natCast (2 * (k + 1) * (k + m + 1))
  have hcoef : ‖((m : ℂ) + k) * (m + k + 1)‖ = ((m : ℝ) + k) * (m + k + 1) := by
    exact_mod_cast Complex.norm_natCast ((m + k) * (m + k + 1))
  have h1 : ‖if 1 ≤ k then 2 * factorRegularCoeff m lam c2 (k - 1) else 0‖ * 2 ^ k ≤ 4 * B := by
    split_ifs with h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [norm_mul, Complex.norm_two, Nat.add_sub_cancel, pow_succ]
      linarith [hB j (by lia)]
    · rw [norm_zero, zero_mul]
      positivity
  have h2 : ‖if 2 ≤ k then factorRegularCoeff m lam c2 (k - 2) else 0‖ * 2 ^ k ≤ 4 * B := by
    split_ifs with h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [Nat.add_sub_cancel, pow_add]
      linarith [hB j (by lia)]
    · rw [norm_zero, zero_mul]
      positivity
  calc _ = ‖2 * ((k : ℂ) + 1) * (k + m + 1) * factorRegularCoeff m lam c2 (k + 1)‖ * 2 ^ k := by
        rw [norm_mul, hleft]
        ring
    _ ≤ ((‖lam‖ + ((m : ℝ) + k) * (m + k + 1)) * ‖factorRegularCoeff m lam c2 k‖ +
          ‖c2‖ * (‖if 1 ≤ k then 2 * factorRegularCoeff m lam c2 (k - 1) else 0‖ +
            ‖if 2 ≤ k then factorRegularCoeff m lam c2 (k - 2) else 0‖)) * 2 ^ k := by
        rw [mul_factorRegularCoeff_add_one, ← hcoef]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by positivity)
        rw [norm_mul, norm_mul]
        gcongr
        · exact norm_sub_le _ _
        · exact norm_add_le _ _
    _ = (‖lam‖ + ((m : ℝ) + k) * (m + k + 1)) * (‖factorRegularCoeff m lam c2 k‖ * 2 ^ k) +
          ‖c2‖ * (‖if 1 ≤ k then 2 * factorRegularCoeff m lam c2 (k - 1) else 0‖ * 2 ^ k +
            ‖if 2 ≤ k then factorRegularCoeff m lam c2 (k - 2) else 0‖ * 2 ^ k) := by ring
    _ ≤ (‖lam‖ + ((m : ℝ) + k) * (m + k + 1)) * B + ‖c2‖ * (4 * B + 4 * B) := by
        gcongr
        exact hB k le_rfl
    _ = _ := by ring

variable {m lam c2} in
/-- **The bound of the coefficients.** If `K ≥ m` is a natural number with `‖λ‖ + 8 ‖γ²‖ ≤ K`, then
`2 ^ k ‖h_k‖ ≤ choose (k + K) K` for all `k`. -/
theorem norm_factorRegularCoeff_mul_two_pow_le {K : ℕ} (hm : m ≤ K) (hK : ‖lam‖ + 8 * ‖c2‖ ≤ K)
    (k : ℕ) : ‖factorRegularCoeff m lam c2 k‖ * 2 ^ k ≤ ((k + K).choose K : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | k + 1 =>
      have hmK : (m : ℝ) ≤ K := by exact_mod_cast hm
      have hchoose : ((k + K).choose K : ℝ) * (k + K + 1) = (k + 1 + K).choose K * (k + 1) := by
        have h := Nat.choose_mul_succ_eq (k + K) K
        rw [add_right_comm, Nat.add_sub_cancel] at h
        rw [add_right_comm]
        exact_mod_cast h
      refine le_of_mul_le_mul_left ((mul_norm_factorRegularCoeff_add_one_le
        (B := ((k + K).choose K : ℝ)) fun i hi ↦ (ih i (by lia)).trans ?_).trans ?_)
        (by positivity : (0 : ℝ) < (k + 1) * (k + m + 1))
      · exact_mod_cast Nat.choose_le_choose K (by lia)
      calc _ ≤ ((k + m + 1) * (k + 1 + K)) * ((k + K).choose K : ℝ) := by
            gcongr
            nlinarith [mul_nonneg (add_nonneg (k.cast_nonneg (α := ℝ)) m.cast_nonneg)
              (sub_nonneg.2 hmK)]
        _ = ((k : ℝ) + 1) * (k + m + 1) * ((k + 1 + K).choose K : ℝ) := by
            linear_combination (k + m + 1 : ℝ) * hchoose

/-! ### The power series -/

/-- The solution `h` with `h(1) = 1` of the spheroidal factor equation
`(1 - z²) g'' - 2 (m + 1) z g' + (λ - m (m + 1) + γ² (1 - z²)) g = 0` that is analytic at `1`: the
sum of the power series `∑ h_k (z - 1) ^ k` with the coefficients `TauCeti.factorRegularCoeff`. The
series converges for `‖z - 1‖ < 2`. -/
noncomputable def factorRegular (m : ℕ) (lam c2 z : ℂ) : ℂ :=
  ∑' k, factorRegularCoeff m lam c2 k * (z - 1) ^ k

/-- The defining formula of `TauCeti.factorRegular`. -/
theorem factorRegular_def (z : ℂ) :
    factorRegular m lam c2 z = ∑' k, factorRegularCoeff m lam c2 k * (z - 1) ^ k := by
  rw [factorRegular]

variable {m lam c2} in
/-- The power series `∑ h_k (z - 1) ^ k` converges to `TauCeti.factorRegular` for
`‖z - 1‖ < 2`. -/
theorem hasSum_factorRegular {z : ℂ} (hz : ‖z - 1‖ < 2) :
    HasSum (fun k ↦ factorRegularCoeff m lam c2 k * (z - 1) ^ k) (factorRegular m lam c2 z) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (max (m : ℝ) (‖lam‖ + 8 * ‖c2‖))
  have hle := norm_factorRegularCoeff_mul_two_pow_le (m := m) (lam := lam) (c2 := c2)
    (by exact_mod_cast (le_max_left _ _).trans hK) ((le_max_right _ _).trans hK)
  rw [factorRegular_def]
  refine (Summable.of_norm_bounded (g := fun k ↦ ((k + K).choose K : ℝ) * (‖z - 1‖ / 2) ^ k)
    (summable_choose_mul_geometric_of_norm_lt_one K ?_) fun k ↦ ?_).hasSum
  · rw [Real.norm_of_nonneg (by positivity)]
    linarith
  · exact (norm_mul_pow_le_mul_div_pow two_pos (hle k) le_rfl)

/-- The value at `1` is `1`. -/
@[simp]
theorem factorRegular_one : factorRegular m lam c2 1 = 1 := by
  rw [factorRegular_def, tsum_eq_single 0 fun k hk ↦ by simp [hk]]
  simp

/-- In the variable `t = z - 1`, the power series represents `TauCeti.factorRegular` for
`‖t‖ < 2`. -/
private theorem hasFPowerSeriesOnBall_factorRegular_add_one :
    HasFPowerSeriesOnBall (fun t ↦ factorRegular m lam c2 (t + 1))
      (ofScalars ℂ (factorRegularCoeff m lam c2)) 0 2 :=
  hasFPowerSeriesOnBall_of_hasSum_mul_pow two_pos fun t ht ↦ by
    have h := hasSum_factorRegular (m := m) (lam := lam) (c2 := c2) (z := t + 1)
    rw [add_sub_cancel_right] at h
    exact h (by simpa using (eNorm_lt_ofReal_iff (r := 2)).1 (by simpa using ht))

/-- The power series `∑ h_k (z - 1) ^ k` represents `TauCeti.factorRegular` for `‖z - 1‖ < 2`. -/
theorem hasFPowerSeriesOnBall_factorRegular :
    HasFPowerSeriesOnBall (factorRegular m lam c2) (ofScalars ℂ (factorRegularCoeff m lam c2))
      1 2 := by
  simpa using (hasFPowerSeriesOnBall_factorRegular_add_one m lam c2).comp_sub 1

/-- The derivative at `1` is `(λ - m (m + 1)) / (2 (m + 1))`, independent of `γ²`. -/
@[simp]
theorem deriv_factorRegular_one :
    deriv (factorRegular m lam c2) 1 = (lam - m * (m + 1)) / (2 * (m + 1)) := by
  rw [(hasFPowerSeriesOnBall_factorRegular m lam c2).hasFPowerSeriesAt.deriv]
  simp

/-! ### The factor equation -/

variable {m lam c2} in
/-- The power series of the left side of the factor equation at `z = t + 1`, for a function `g`
with `g(t + 1) = ∑ a_k t ^ k`. -/
private theorem hasSum_factor_equation {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall (fun t ↦ g (t + 1)) (ofScalars ℂ a) 0 r) {t : ℂ} (ht : ‖t‖ₑ < r) :
    HasSum (fun k ↦ ((lam - (m + k) * (m + k + 1)) * a k -
        c2 * ((if 1 ≤ k then 2 * a (k - 1) else 0) + if 2 ≤ k then a (k - 2) else 0) -
          2 * ((k : ℂ) + 1) * (k + m + 1) * a (k + 1)) * t ^ k)
      ((1 - (t + 1) ^ 2) * deriv (deriv g) (t + 1) -
          2 * (m + 1) * (t + 1) * deriv g (t + 1) +
        (lam - m * (m + 1) + c2 * (1 - (t + 1) ^ 2)) * g (t + 1)) := by
  have hd : deriv (fun t ↦ g (t + 1)) = fun t ↦ deriv g (t + 1) :=
    funext fun t ↦ deriv_comp_add_const g 1 t
  have hdd (t : ℂ) : deriv (fun t ↦ deriv g (t + 1)) t = deriv (deriv g) (t + 1) :=
    deriv_comp_add_const (deriv g) 1 t
  -- the series of `g`, `t g`, `t² g`, `g'`, `t g'`, `t g''` and `t² g''`
  have h0 := hg.hasSum_ofScalars ht
  have h1 := hg.deriv_ofScalars.hasSum_ofScalars ht
  have h2 := hg.hasSum_mul_deriv_ofScalars ht
  have h3 := hg.deriv_ofScalars.hasSum_mul_deriv_ofScalars ht
  have h4 := hg.hasSum_sq_mul_deriv_deriv_ofScalars ht
  have h5 : HasSum (fun k ↦ (if 1 ≤ k then 2 * a (k - 1) else 0) * t ^ k)
      (2 * t * g (t + 1)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    convert h0.mul_left (2 * t) using 1
    · ext k
      simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel]
      ring
    · simp
  have h6 : HasSum (fun k ↦ (if 2 ≤ k then a (k - 2) else 0) * t ^ k)
      (t ^ 2 * g (t + 1)) := by
    refine (hasSum_nat_add_iff' 2).1 ?_
    convert h0.mul_left (t ^ 2) using 1
    · ext k
      simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel]
      ring
    · simp [Finset.sum_range_succ]
  simp only [hd, hdd] at h1 h2 h3 h4
  convert ((h0.mul_left (lam - m * (m + 1))).sub ((h5.add h6).mul_left c2)).sub
    (((h1.add h2).mul_left (2 * ((m : ℂ) + 1))).add ((h3.mul_left 2).add h4)) using 1
  · ext k
    ring
  · ring

variable {m lam c2} in
/-- **The factor equation.** For `‖z - 1‖ < 2` the function `h = TauCeti.factorRegular m λ γ²`
solves `(1 - z²) h'' - 2 (m + 1) z h' + (λ - m (m + 1) + γ² (1 - z²)) h = 0`. -/
theorem factorRegular_ode {z : ℂ} (hz : ‖z - 1‖ < 2) :
    (1 - z ^ 2) * deriv (deriv (factorRegular m lam c2)) z -
        2 * (m + 1) * z * deriv (factorRegular m lam c2) z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * factorRegular m lam c2 z = 0 := by
  have h := hasSum_factor_equation (m := m) (lam := lam) (c2 := c2)
    (hasFPowerSeriesOnBall_factorRegular_add_one m lam c2) (t := z - 1)
    (by simpa using eNorm_lt_ofReal_iff.2 hz)
  rw [sub_add_cancel] at h
  refine h.unique ((hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun k ↦ ?_)
  rw [mul_factorRegularCoeff_add_one, sub_self, zero_mul]

/-- The regular solution is analytic in the disc `|z - 1| < 2`. -/
theorem analyticOnNhd_factorRegular_ball :
    AnalyticOnNhd ℂ (factorRegular m lam c2) (ball 1 2) := by
  simpa [← Metric.eball_ofReal] using (hasFPowerSeriesOnBall_factorRegular m lam c2).analyticOnNhd

/-- The regular solution solves the factor equation near `0`. -/
theorem eventually_factorRegular_ode : ∀ᶠ z in 𝓝 (0 : ℂ),
    (1 - z ^ 2) * deriv (deriv (factorRegular m lam c2)) z -
        2 * (m + 1) * z * deriv (factorRegular m lam c2) z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * factorRegular m lam c2 z = 0 := by
  filter_upwards [isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ ball 1 2)] with z hz
  exact factorRegular_ode (mem_ball_iff_norm.1 hz)

variable {m lam c2} in
/-- **Uniqueness of the regular solution.** A function `g` that is analytic at `1` and solves the
factor equation on a punctured neighbourhood of `1` agrees near `1` with `g(1)` times
`TauCeti.factorRegular`. In particular it vanishes near `1` if `g(1) = 0`. -/
theorem _root_.AnalyticAt.eventuallyEq_mul_factorRegular {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 1)
    (hode : ∀ᶠ z in 𝓝[≠] 1, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    g =ᶠ[𝓝 1] fun z ↦ g 1 * factorRegular m lam c2 z := by
  obtain ⟨p, r, hp⟩ := hg
  have hG : HasFPowerSeriesOnBall (fun t ↦ g (t + 1)) (ofScalars ℂ p.coeff) 0 r := by
    simpa [ofScalars_coeff] using hp.comp_sub (-1)
  have hshift : Tendsto (fun t : ℂ ↦ t + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
    simp [Filter.Tendsto, Filter.map_add_right_nhdsNE]
  -- the power series of the left side of the equation has the coefficients `0`
  have hzero := ofScalars_coeff_eq_of_hasSum_nhdsNE (b := 0) (f := 0)
    (by
      filter_upwards [hshift.eventually hode,
        mem_nhdsWithin_of_mem_nhds (eball_mem_nhds (0 : ℂ) hp.r_pos)] with t ht htr
      simpa only [ht, Pi.zero_apply] using
        hasSum_factor_equation (m := m) (lam := lam) (c2 := c2) hG (mem_eball_zero_iff.1 htr))
    (.of_forall fun t ↦ by simp)
  have hcoeff := eq_mul_factorRegularCoeff fun k ↦ (sub_eq_zero.1 (congrFun hzero k)).symm
  have h0 : p.coeff 0 = g 1 := hp.hasFPowerSeriesAt.coeff_zero 1
  filter_upwards [eball_mem_nhds (1 : ℂ) hp.r_pos, ball_mem_nhds (1 : ℂ) two_pos] with z hz hz2
  have hsum := hG.hasSum_ofScalars (y := z - 1) (by simpa [eDist_eq_eNorm_sub] using hz)
  rw [sub_add_cancel] at hsum
  refine hsum.unique (((hasSum_factorRegular (mem_ball_iff_norm.1 hz2)).mul_left _).congr_fun
    fun k ↦ ?_)
  rw [hcoeff, h0, mul_assoc]

variable {m lam c2} in
/-- **Reflection.** The factor equation is invariant under `z ↦ -z`: if `g` solves it at `-z`,
then `w ↦ g (-w)` solves it at `z`. -/
theorem spheroidal_factor_equation_comp_neg {g : ℂ → ℂ} {z : ℂ}
    (h : (1 - (-z) ^ 2) * deriv (deriv g) (-z) - 2 * (m + 1) * (-z) * deriv g (-z) +
      (lam - m * (m + 1) + c2 * (1 - (-z) ^ 2)) * g (-z) = 0) :
    (1 - z ^ 2) * deriv (deriv fun w ↦ g (-w)) z - 2 * (m + 1) * z * deriv (fun w ↦ g (-w)) z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g (-z) = 0 := by
  rw [show deriv (fun w ↦ g (-w)) = -(fun w ↦ deriv g (-w)) from funext (deriv_comp_neg g),
    deriv.neg, deriv_comp_neg, Pi.neg_apply]
  linear_combination h

variable {m lam c2} in
/-- A function analytic at `-1` that solves the factor equation on a punctured neighbourhood
of `-1` agrees near `-1` with its value there times the reflected regular solution. -/
theorem _root_.AnalyticAt.eventuallyEq_mul_factorRegular_neg {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g (-1))
    (h : ∀ᶠ z in 𝓝[≠] (-1), (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    g =ᶠ[𝓝 (-1)] fun z ↦ g (-1) * factorRegular m lam c2 (-z) := by
  have ha : AnalyticAt ℂ (fun z ↦ g (-z)) 1 := hg.comp_of_eq analyticAt_id.neg rfl
  have he := ha.eventuallyEq_mul_factorRegular (m := m) (lam := lam) (c2 := c2) (by
    have hn : Tendsto Neg.neg (𝓝[≠] (1 : ℂ)) (𝓝[≠] (-1)) :=
      continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hz ↦
        fun he ↦ hz (neg_injective he)
    filter_upwards [hn.eventually h] with z hz
    exact spheroidal_factor_equation_comp_neg hz)
  have ht : Tendsto Neg.neg (𝓝 (-1 : ℂ)) (𝓝 1) := by
    simpa using continuous_neg.tendsto (-1 : ℂ)
  filter_upwards [ht.eventually he] with z hz
  simpa using hz

variable {m lam c2} in
/-- A function `g` that is analytic on a preconnected set `U` with `1 ∈ U` and `‖z - 1‖ < 2` on
`U`, and that solves the factor equation on a punctured neighbourhood of `1`, is `g(1)` times
`TauCeti.factorRegular` on `U`. -/
theorem _root_.AnalyticOnNhd.eqOn_mul_factorRegular {g : ℂ → ℂ} {U : Set ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) (h1 : 1 ∈ U) (hU2 : U ⊆ ball 1 2)
    (hode : ∀ᶠ z in 𝓝[≠] 1, (1 - z ^ 2) * deriv (deriv g) z - 2 * (m + 1) * z * deriv g z +
      (lam - m * (m + 1) + c2 * (1 - z ^ 2)) * g z = 0) :
    EqOn g (fun z ↦ g 1 * factorRegular m lam c2 z) U :=
  hg.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul fun z hz ↦
      (hasFPowerSeriesOnBall_factorRegular m lam c2).analyticOnNhd z (by
        simpa [eDist_eq_eNorm_sub] using eNorm_lt_ofReal_iff.2 (mem_ball_iff_norm.1 (hU2 hz))))
    hU h1 ((hg 1 h1).eventuallyEq_mul_factorRegular hode)

/-! ### Joint analyticity -/

/-- Each coefficient is jointly complex differentiable in `(λ, γ²)`. -/
theorem differentiable_factorRegularCoeff (k : ℕ) :
    Differentiable ℂ fun p : ℂ × ℂ ↦ factorRegularCoeff m p.1 p.2 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 =>
      simp only [factorRegularCoeff_one]
      fun_prop
    | 2 =>
      simp only [factorRegularCoeff]
      fun_prop
    | k + 3 =>
      have h := ih k (by lia)
      have h' := ih (k + 1) (by lia)
      have h'' := ih (k + 2) (by lia)
      rw [funext fun p : ℂ × ℂ ↦ factorRegularCoeff.eq_4 m p.1 p.2 k]
      fun_prop

/-- **Joint analyticity.** The solution regular at `1` is analytic in `(λ, γ², z)` for
`‖z - 1‖ < 2`. -/
theorem analyticOnNhd_factorRegular :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ ↦ factorRegular m p.1 p.2.1 p.2.2)
      (univ ×ˢ univ ×ˢ ball 1 2) := by
  rintro ⟨lam₀, c₀, z₀⟩ ⟨-, -, hz₀⟩
  obtain ⟨r, hzr, hr⟩ := exists_between (mem_ball_iff_norm.1 hz₀)
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hzr.le
  obtain ⟨K, hK⟩ := exists_nat_ge (max (m : ℝ) (‖lam₀‖ + 1 + 8 * (‖c₀‖ + 1)))
  have hmK : m ≤ K := by exact_mod_cast (le_max_left _ _).trans hK
  have hopen :
      IsOpen {p : ℂ × ℂ × ℂ | ‖p.1‖ < ‖lam₀‖ + 1 ∧ ‖p.2.1‖ < ‖c₀‖ + 1 ∧ ‖p.2.2 - 1‖ < r} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
        (isOpen_lt (continuous_snd.snd.sub continuous_const).norm continuous_const))
  refine (analyticOnNhd_tsum_of_summable_norm_of_finiteDimensional
    (F := fun k (p : ℂ × ℂ × ℂ) ↦ factorRegularCoeff m p.1 p.2.1 k * (p.2.2 - 1) ^ k)
    (u := fun k ↦ ((k + K).choose K : ℝ) * (r / 2) ^ k)
    (summable_choose_mul_geometric_of_norm_lt_one K ?_)
    (fun k ↦ ?_) hopen ?_ (lam₀, c₀, z₀) ⟨by simp, by simp, hzr⟩).congr
    (.of_forall fun p ↦ (factorRegular_def m p.1 p.2.1 p.2.2).symm)
  · rw [Real.norm_of_nonneg (by positivity)]
    linarith
  · have h : Differentiable ℂ fun p : ℂ × ℂ × ℂ ↦ factorRegularCoeff m p.1 p.2.1 k :=
      (differentiable_factorRegularCoeff m k).comp
        (by fun_prop : Differentiable ℂ fun p : ℂ × ℂ × ℂ ↦ (p.1, p.2.1))
    exact (h.mul (by fun_prop)).differentiableOn
  · rintro k ⟨lam, c2, z⟩ ⟨hlam, hc2, hz⟩
    dsimp only at hlam hc2 hz ⊢
    have h := (le_max_right _ _).trans hK
    exact norm_mul_pow_le_mul_div_pow two_pos
      (norm_factorRegularCoeff_mul_two_pow_le hmK (by linarith) k) hz.le

end TauCeti
