/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog
import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.NumberTheory.AbelSummation

/-!
# Summatory functions weighted by a power of the logarithm

For a sequence `f : ℕ → ℝ`, a natural number `k` and a real `x`, Ramaré writes
`M_k(f, x) = ∑_{n ≤ x} f(n) log^k n` (`TauCeti.logPowSum`), the sum running over
`Finset.Icc 1 ⌊x⌋₊`. So `M_0(f, x)` is the plain summatory function of `f`, and
`M_0(μ, x)` is the Mertens function `M(x)` (`TauCeti.logPowSum_moebius_zero`).

Explicit bounds for `M(x)` are often first proved for a weighted sum such as
`M_2(μ, x) = ∑_{n ≤ x} μ(n) log² n`, which Selberg's identity relates to prime sums, and then
transferred back to `M(x)`. The transfer is Abel summation against `1 / log^k t`, which gives
Ramaré's identity: for reals `D, D₀ ≥ 1`,
`M_0(f, D) = M_k(f, D) / log^k D + M_0(f, D₀) - M_k(f, D₀) / log^k D₀ + k I`, where
`I = ∫_{D₀}^D M_k(f, t) / (t log^{k+1} t) dt`
(`TauCeti.logPowSum_zero_eq_logPowSum_div_add_integral`).
For `k ≥ 1` the weighted sum vanishes below `2`, so the integrand vanishes near `t = 1`, where the
weight is singular.

For `k = 2`, a bound `|M_2(f, t)| ≤ (α log t - β) t` on `[D₁, D]`, with `D₁ > 1`, gives
`|M_0(f, D)| ≤ (α / log D - (β - 2α) / log² D) D + |E| - 2α D₁ / log² D₁ + (4α - 2β) J`,
where `E = M_0(f, D₁) - M_2(f, D₁) / log² D₁` is the boundary value and
`J = ∫_{D₁}^D dt / log³ t` (`TauCeti.abs_logPowSum_zero_le_add_integral`). When `2α ≤ β` and
`|E| ≤ 2α D₁ / log² D₁` the last two terms are nonpositive, and what remains is
`|M_0(f, D)| ≤ (α / log D - (β - 2α) / log² D) D`
(`TauCeti.abs_logPowSum_zero_le_of_abs_logPowSum_two_le`). This is the last step of Ramaré's
explicit bound for `M(x)`, applied with `f = μ`.

## Main declarations

* `TauCeti.logPowSum`: `M_k(f, x)`, with its values below `1` (and below `2` for `k ≥ 1`), at
  the natural numbers and at `k = 0`.
* `TauCeti.logPowSum_zero_eq_logPowSum_div_add_integral`: the identity above.
* `TauCeti.abs_logPowSum_zero_le_add_integral`: a bound on `M_2` gives a bound on `M_0`.
* `TauCeti.abs_logPowSum_zero_le_of_abs_logPowSum_two_le`: its form under the absorption
  conditions `2α ≤ β` and `|E| ≤ 2α D₁ / log² D₁`.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, Lemma 8.1 and the proof of Theorem 1.1. The source
  prints the integral of the identity with the sign `-`; Abel summation against `1 / log^k t`,
  whose derivative is negative, gives `+`.
-/

public section

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace TauCeti

variable {f : ℕ → ℝ} {k : ℕ} {x : ℝ}

/-! ### The weighted summatory function -/

/-- The summatory function `M_k(f, x) = ∑_{n ≤ x} f(n) log^k n` of `f` weighted by the `k`-th
power of the logarithm, at a real argument; the sum runs over `Finset.Icc 1 ⌊x⌋₊`, so
`M_k(f, x) = 0` for `x < 1`. -/
noncomputable def logPowSum (f : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, f n * Real.log n ^ k

theorem logPowSum_def (f : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    logPowSum f k x = ∑ n ∈ Icc 1 ⌊x⌋₊, f n * Real.log n ^ k := (rfl)

/-- `M_0(f, x)` is the plain summatory function `∑_{n ≤ x} f(n)`. -/
@[simp]
theorem logPowSum_zero (f : ℕ → ℝ) (x : ℝ) : logPowSum f 0 x = ∑ n ∈ Icc 1 ⌊x⌋₊, f n := by
  simp [logPowSum]

/-- `M_0(μ, x)` is the Mertens function `M(x)`. -/
theorem logPowSum_moebius_zero (x : ℝ) : logPowSum (fun n ↦ (μ n : ℝ)) 0 x = moebiusSum x := by
  simp [moebiusSum_def]

/-- `M_k(f, x) = 0` for `x < 1`: the sum is empty. -/
theorem logPowSum_of_lt_one (f : ℕ → ℝ) (k : ℕ) (hx : x < 1) : logPowSum f k x = 0 :=
  sum_Icc_one_natFloor_eq_zero _ hx

/-- For `k ≥ 1`, `M_k(f, x) = 0` for `x < 2`: the only possible term, at `n = 1`, carries the
factor `log 1 = 0`. -/
theorem logPowSum_of_lt_two (f : ℕ → ℝ) (hk : k ≠ 0) (hx : x < 2) : logPowSum f k x = 0 := by
  have hfloor : ⌊x⌋₊ < 2 := (Nat.floor_lt' two_ne_zero).mpr (by exact_mod_cast hx)
  refine sum_eq_zero fun n hn ↦ ?_
  obtain rfl : n = 1 := by have := mem_Icc.mp hn; omega
  simp [hk]

/-- At a natural number `N`, `M_k(f, N)` is the sum over `Finset.Icc 1 N`. -/
@[simp]
theorem logPowSum_natCast (f : ℕ → ℝ) (k N : ℕ) :
    logPowSum f k N = ∑ n ∈ Icc 1 N, f n * Real.log n ^ k := by
  simp [logPowSum]

/-- `M_k(f, ·)` is constant on each interval `[N, N + 1)`: `M_k(f, x) = M_k(f, ⌊x⌋₊)`. -/
@[simp high]
theorem logPowSum_natFloor (f : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    logPowSum f k ⌊x⌋₊ = logPowSum f k x := by
  simp [logPowSum]

/-- `M_k(f, ·)` jumps by `f(N + 1) log^k (N + 1)` at `N + 1`. -/
theorem logPowSum_natCast_add_one (f : ℕ → ℝ) (k N : ℕ) :
    logPowSum f k (N + 1) = logPowSum f k N + f (N + 1) * Real.log (N + 1) ^ k := by
  rw [← Nat.cast_add_one, logPowSum_natCast, logPowSum_natCast,
    sum_Icc_succ_top (Nat.le_add_left 1 N), Nat.cast_add_one]

/-- The step function `M_k(f, ·)` is interval integrable between any two reals. -/
theorem intervalIntegrable_logPowSum (f : ℕ → ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (logPowSum f k) volume a b := by
  have h := intervalIntegrable_mul_sum_Icc (fun n ↦ f n * Real.log n ^ k)
    (locallyIntegrableOn_const (1 : ℝ)) a b
  simp only [one_mul] at h
  exact h.congr fun t _ ↦ (logPowSum_def f k t).symm

/-! ### Ramaré's identity -/

/-- The derivative of the weight `(log t)^{-k}` at `t > 1` is `-k / (t log^{k+1} t)`. -/
private theorem hasDerivAt_inv_log_pow (k : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u ↦ (Real.log u ^ k)⁻¹) (-(k / (t * Real.log t ^ (k + 1)))) t := by
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  refine (((Real.hasDerivAt_log (by positivity)).pow k).inv (pow_ne_zero k hl)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · simp only [Pi.pow_apply, Nat.add_sub_cancel]
    field_simp
    ring

/-- For `k ≥ 1`, the boundary quantity `M_0(f, y) - M_k(f, y) / log^k y` is `f(1)` on `[1, 2)`. -/
private theorem logPowSum_zero_sub_div_of_lt_two (f : ℕ → ℝ) (hk : k ≠ 0) {y : ℝ} (hy₁ : 1 ≤ y)
    (hy₂ : y < 2) : logPowSum f 0 y - logPowSum f k y / Real.log y ^ k = f 1 := by
  have hfloor : ⌊y⌋₊ = 1 :=
    Nat.floor_eq_iff (by linarith) |>.mpr ⟨by exact_mod_cast hy₁, by norm_num; linarith⟩
  simp [logPowSum_of_lt_two f hk hy₂, hfloor]

/-- The integrand `M_k(f, t) / (t log^{k+1} t)` of Ramaré's identity is interval integrable on
every interval inside `(1, ∞)`. -/
private theorem intervalIntegrable_logPowSum_div (f : ℕ → ℝ) (k : ℕ) {a b : ℝ} (ha : 1 < a)
    (hb : 1 < b) :
    IntervalIntegrable (fun t ↦ logPowSum f k t / (t * Real.log t ^ (k + 1))) volume a b := by
  simpa only [div_eq_mul_inv, mul_inv] using (intervalIntegrable_logPowSum f k a b).mul_continuousOn
    ((Real.continuousOn_inv_div_log_pow (k + 1)).mono fun t ht ↦ lt_min ha hb |>.trans_le ht.1)

/-- Ramaré's identity for `1 < D₀ ≤ D` and `k ≥ 1`, by Abel summation against `(log t)^{-k}`. -/
private theorem logPowSum_zero_eq_of_one_lt (f : ℕ → ℝ) (hk : k ≠ 0) {D₀ D : ℝ} (hD₀ : 1 < D₀)
    (hD : D₀ ≤ D) :
    logPowSum f 0 D - logPowSum f k D / Real.log D ^ k -
        (logPowSum f 0 D₀ - logPowSum f k D₀ / Real.log D₀ ^ k) =
      k * ∫ t in D₀..D, logPowSum f k t / (t * Real.log t ^ (k + 1)) := by
  have hpos (t : ℝ) (ht : t ∈ Set.Icc D₀ D) : 1 < t := hD₀.trans_le ht.1
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc D₀ D) := hasDerivAt_inv_log_pow k (hpos t ht)
  have hcont : ContinuousOn (fun t ↦ -(k / (t * Real.log t ^ (k + 1)))) (Set.uIcc D₀ D) := by
    simp only [div_eq_mul_inv, mul_inv]
    exact (continuousOn_const.mul ((Real.continuousOn_inv_div_log_pow (k + 1)).mono
      fun t ht ↦ hpos t (Set.uIcc_of_le hD ▸ ht))).neg
  have habel := sum_mul_eq_sub_sub_integral_mul_of_hasDerivAt (fun n ↦ f n * Real.log n ^ k) hD
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht)) hcont.intervalIntegrable
  simp only [sum_Icc_zero_eq_sum_Icc_one (f := fun n ↦ f n * Real.log n ^ k) (by simp [hk]),
    ← logPowSum_def] at habel
  -- Past `⌊D₀⌋₊ ≥ 1` every `log n` is nonzero, so the weighted terms are `f(n)`.
  have hlhs : ∑ n ∈ Ioc ⌊D₀⌋₊ ⌊D⌋₊, (Real.log n ^ k)⁻¹ * (f n * Real.log n ^ k) =
      ∑ n ∈ Ioc ⌊D₀⌋₊ ⌊D⌋₊, f n := by
    refine sum_congr rfl fun n hn ↦ ?_
    have h₁ : 1 ≤ ⌊D₀⌋₊ := (Nat.one_le_floor_iff _).mpr hD₀.le
    have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by have := (mem_Ioc.mp hn).1; omega)
    field_simp [(Real.log_pos hn₁).ne']
  have hIcc (N : ℕ) : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  have hsplit : logPowSum f 0 D = logPowSum f 0 D₀ + ∑ n ∈ Ioc ⌊D₀⌋₊ ⌊D⌋₊, f n := by
    simp only [logPowSum_zero, hIcc]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hD)).symm
  have hint : ∫ t in D₀..D, -(k / (t * Real.log t ^ (k + 1))) * logPowSum f k t =
      -(k * ∫ t in D₀..D, logPowSum f k t / (t * Real.log t ^ (k + 1))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsplit, ← hlhs, habel, hint]
  ring

/-- Ramaré's identity for `1 ≤ D₀ ≤ D` and `k ≥ 1`. Below `2` the boundary quantity is constant
and the integrand vanishes, which reduces the case `D₀ < 2` to the base point
`max D₀ (3 / 2) ∈ (1, 2)`. -/
private theorem logPowSum_zero_eq_of_le (f : ℕ → ℝ) (hk : k ≠ 0) {D₀ D : ℝ} (hD₀ : 1 ≤ D₀)
    (hD : D₀ ≤ D) :
    logPowSum f 0 D - logPowSum f k D / Real.log D ^ k -
        (logPowSum f 0 D₀ - logPowSum f k D₀ / Real.log D₀ ^ k) =
      k * ∫ t in D₀..D, logPowSum f k t / (t * Real.log t ^ (k + 1)) := by
  rcases le_or_gt 2 D₀ with hD₀₂ | hD₀₂
  · exact logPowSum_zero_eq_of_one_lt f hk (by linarith) hD
  -- The integrand vanishes on `[a, b]` whenever `a, b < 2`.
  have hzero {a b : ℝ} (ha : a < 2) (hb : b < 2) :
      Set.EqOn (fun t ↦ logPowSum f k t / (t * Real.log t ^ (k + 1))) 0 (Set.uIcc a b) :=
    fun t ht ↦ by simp [logPowSum_of_lt_two f hk (ht.2.trans_lt (max_lt ha hb))]
  rw [logPowSum_zero_sub_div_of_lt_two f hk hD₀ hD₀₂]
  rcases lt_or_ge D 2 with hD₂ | hD₂
  · rw [logPowSum_zero_sub_div_of_lt_two f hk (hD₀.trans hD) hD₂,
      intervalIntegral.integral_congr (hzero hD₀₂ hD₂)]
    simp
  have ha₁ : 1 < max D₀ (3 / 2) := lt_max_of_lt_right (by norm_num)
  have ha₂ : max D₀ (3 / 2) < 2 := max_lt hD₀₂ (by norm_num)
  have hlow : IntervalIntegrable (fun t ↦ logPowSum f k t / (t * Real.log t ^ (k + 1))) volume
      D₀ (max D₀ (3 / 2)) :=
    (intervalIntegrable_congr ((hzero hD₀₂ ha₂).mono Set.uIoc_subset_uIcc)).mpr
      IntervalIntegrable.zero
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hlow
    (intervalIntegrable_logPowSum_div f k ha₁ (by linarith : 1 < D))
  rw [intervalIntegral.integral_congr (hzero hD₀₂ ha₂)] at hsplit
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, zero_add] at hsplit
  rw [← hsplit, ← logPowSum_zero_eq_of_one_lt f hk ha₁ (ha₂.le.trans hD₂),
    logPowSum_zero_sub_div_of_lt_two f hk ha₁.le ha₂]

/-- **Ramaré's identity.** For reals `D, D₀ ≥ 1` and every natural `k`,
`M_0(f, D) = M_k(f, D) / log^k D + M_0(f, D₀) - M_k(f, D₀) / log^k D₀ + k I`, where
`I = ∫_{D₀}^D M_k(f, t) / (t log^{k+1} t) dt`. For `k = 0` both sides are `M_0(f, D)`. For
`k ≥ 1` the condition `D, D₀ ≥ 1` cannot be dropped: for `f = 1_{n = 1}`, `k = 1`, `D₀ = 1/2`
and `D = 2` the left side is `1` and the right side is `0`. -/
theorem logPowSum_zero_eq_logPowSum_div_add_integral (f : ℕ → ℝ) (k : ℕ) {D₀ D : ℝ}
    (hD₀ : 1 ≤ D₀) (hD : 1 ≤ D) :
    logPowSum f 0 D = logPowSum f k D / Real.log D ^ k +
      (logPowSum f 0 D₀ - logPowSum f k D₀ / Real.log D₀ ^ k) +
        k * ∫ t in D₀..D, logPowSum f k t / (t * Real.log t ^ (k + 1)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rcases le_total D₀ D with h | h
  · linarith [logPowSum_zero_eq_of_le f hk hD₀ h]
  · rw [intervalIntegral.integral_symm]
    linarith [logPowSum_zero_eq_of_le f hk hD h]

/-! ### From a bound on `M_2` to a bound on `M_0` -/

/-- For `a, b > 1`, integrating `1 / log² t` by parts:
`∫_a^b (α log t - β) / log³ t dt = α (b / log² b - a / log² a) + (2α - β) ∫_a^b dt / log³ t`. -/
private theorem integral_mul_log_sub_div_log_pow_three (α β : ℝ) {a b : ℝ} (ha : 1 < a)
    (hb : 1 < b) :
    ∫ t in a..b, (α * Real.log t - β) / Real.log t ^ 3 =
      α * (b / Real.log b ^ 2 - a / Real.log a ^ 2) +
        (2 * α - β) * ∫ t in a..b, (Real.log t ^ 3)⁻¹ := by
  rw [intervalIntegral.integral_congr (g := fun t ↦ α * (Real.log t ^ 2)⁻¹ -
      β * (Real.log t ^ 3)⁻¹),
    intervalIntegral.integral_sub ((Real.intervalIntegrable_inv_log_pow 2 ha hb).const_mul α)
      ((Real.intervalIntegrable_inv_log_pow 3 ha hb).const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    Real.integral_inv_log_pow_eq_sub_add 2 ha hb]
  · push_cast
    ring
  · intro t ht
    have : Real.log t ≠ 0 := (Real.log_pos (lt_min ha hb |>.trans_le ht.1)).ne'
    field_simp

/-- A bound `|M_2(f, t)| ≤ (α log t - β) t` on `[a, b]`, with `1 < a ≤ b`, bounds the integral
term of Ramaré's identity at `k = 2`. -/
private theorem abs_integral_logPowSum_two_div_le {α β a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, |logPowSum f 2 t| ≤ (α * Real.log t - β) * t) :
    |∫ t in a..b, logPowSum f 2 t / (t * Real.log t ^ 3)| ≤
      ∫ t in a..b, (α * Real.log t - β) / Real.log t ^ 3 := by
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 1 < t := ha.trans_le (Set.uIcc_of_le hab ▸ ht).1
  have hcont : ContinuousOn (fun t ↦ (α * Real.log t - β) / Real.log t ^ 3) (Set.uIcc a b) := by
    simp only [div_eq_mul_inv]
    exact ((continuousOn_const.mul (Real.continuousOn_log.mono fun t ht ↦
      (zero_lt_one.trans (hpos t ht)).ne')).sub continuousOn_const).mul
        ((Real.continuousOn_inv_log_pow 3).mono hpos)
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab
      (intervalIntegrable_logPowSum_div f 2 ha (ha.trans_le hab)).abs
      hcont.intervalIntegrable fun t ht ↦ ?_)
  have ht₀ : 0 < t := zero_lt_one.trans (ha.trans_le ht.1)
  have hl : 0 < Real.log t := Real.log_pos (ha.trans_le ht.1)
  rw [abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 3),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc |logPowSum f 2 t| * Real.log t ^ 3 ≤ (α * Real.log t - β) * t * Real.log t ^ 3 := by
        gcongr
        exact h t ht
    _ = (α * Real.log t - β) * (t * Real.log t ^ 3) := by ring

/-- **A bound on `M_2` gives a bound on `M_0`.** Let `1 < D₁ ≤ D`, and suppose that
`|M_2(f, t)| ≤ (α log t - β) t` for every `t ∈ [D₁, D]`. With the boundary value
`E = M_0(f, D₁) - M_2(f, D₁) / log² D₁` and `J = ∫_{D₁}^D dt / log³ t`,
`|M_0(f, D)| ≤ (α / log D - (β - 2α) / log² D) D + (|E| - 2α D₁ / log² D₁) + (4α - 2β) J`. -/
theorem abs_logPowSum_zero_le_add_integral {α β D₁ D : ℝ} (hD₁ : 1 < D₁) (hD : D₁ ≤ D)
    (h : ∀ t ∈ Set.Icc D₁ D, |logPowSum f 2 t| ≤ (α * Real.log t - β) * t) :
    |logPowSum f 0 D| ≤ (α / Real.log D - (β - 2 * α) / Real.log D ^ 2) * D +
      (|logPowSum f 0 D₁ - logPowSum f 2 D₁ / Real.log D₁ ^ 2| - 2 * α * D₁ / Real.log D₁ ^ 2) +
        (4 * α - 2 * β) * ∫ t in D₁..D, (Real.log t ^ 3)⁻¹ := by
  have hw := logPowSum_zero_eq_logPowSum_div_add_integral f 2 hD₁.le (hD₁.le.trans hD)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at hw
  have hlD : 0 < Real.log D := Real.log_pos (hD₁.trans_le hD)
  have hlD₁ : 0 < Real.log D₁ := Real.log_pos hD₁
  calc |logPowSum f 0 D|
      ≤ |logPowSum f 2 D| / Real.log D ^ 2 +
          |logPowSum f 0 D₁ - logPowSum f 2 D₁ / Real.log D₁ ^ 2| +
            2 * ∫ t in D₁..D, (α * Real.log t - β) / Real.log t ^ 3 := by
        rw [hw]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) ?_)
        · rw [abs_div, abs_of_pos (pow_pos hlD 2)]
        · rw [abs_mul, abs_two]
          gcongr
          exact abs_integral_logPowSum_two_div_le hD₁ hD h
    _ ≤ (α * Real.log D - β) * D / Real.log D ^ 2 +
          |logPowSum f 0 D₁ - logPowSum f 2 D₁ / Real.log D₁ ^ 2| +
            2 * (α * (D / Real.log D ^ 2 - D₁ / Real.log D₁ ^ 2) +
              (2 * α - β) * ∫ t in D₁..D, (Real.log t ^ 3)⁻¹) := by
        rw [← integral_mul_log_sub_div_log_pow_three α β hD₁ (hD₁.trans_le hD)]
        gcongr
        exact h D ⟨hD, le_rfl⟩
    _ = _ := by
        field_simp
        ring

/-- **Ramaré's absorption.** Let `1 < D₁ ≤ D`, suppose that `|M_2(f, t)| ≤ (α log t - β) t` for
every `t ∈ [D₁, D]`, and that `2α ≤ β` and `|M_0(f, D₁) - M_2(f, D₁) / log² D₁| ≤ 2α D₁ / log² D₁`.
Then `|M_0(f, D)| ≤ (α / log D - (β - 2α) / log² D) D`: under these two conditions the last two
terms of `TauCeti.abs_logPowSum_zero_le_add_integral` are nonpositive. -/
theorem abs_logPowSum_zero_le_of_abs_logPowSum_two_le {α β D₁ D : ℝ} (hD₁ : 1 < D₁)
    (hD : D₁ ≤ D) (h : ∀ t ∈ Set.Icc D₁ D, |logPowSum f 2 t| ≤ (α * Real.log t - β) * t)
    (hαβ : 2 * α ≤ β)
    (hE : |logPowSum f 0 D₁ - logPowSum f 2 D₁ / Real.log D₁ ^ 2| ≤
      2 * α * D₁ / Real.log D₁ ^ 2) :
    |logPowSum f 0 D| ≤ (α / Real.log D - (β - 2 * α) / Real.log D ^ 2) * D := by
  have hJ := Real.integral_inv_log_pow_nonneg 3 hD₁ hD
  have := abs_logPowSum_zero_le_add_integral hD₁ hD h
  nlinarith

end TauCeti
