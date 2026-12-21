/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonIntegrable
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Improper-integral asymptotics and logarithmic decay

This file extends Mathlib's improper-integral estimates with a bound on tail integrals of
functions dominated by `C * t ^ r`, `r < -1`, an Abelian limit for the averages
`ε ∫_a^∞ t ^ (-ε - 1) g t`, integrability characterizations for
`(x ^ 2 + c ^ 2)⁻¹`, `(√(a ^ 2 + t ^ 2) * √(b ^ 2 + t ^ 2))⁻¹`, `(x ^ (k + 1))⁻¹`,
`t ^ a * log t`, `exp (-t) / t`, `exp u / u`, `w ^ a √(w / (w - 1))`, and
`x ^ (-(alpha + 1)) * sin x`, integrability at infinity of `(t (1 + log t) ^ 2)⁻¹`, and the
closed forms `∫_A^∞ dy / y² = 1 / A`, `∫_{-∞}^c e^{a s} ds = e^{a c} / a`,
`∫_c^∞ e^{a s} ds = -e^{a c} / a`, and `∫_0^∞ e^{-a s} ds = 1 / a` as Lebesgue integrals,
and `∫_0^∞ e^{-a s} ds = 1 / a`, `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)`, and
`∫_c^∞ t ^ a * log t dt = c ^ (a + 1) * (1 - (a + 1) * log c) / (a + 1) ^ 2` as Bochner integrals.

It also evaluates the power-weighted sine integral on the positive half-line for exponents between
zero and one.

## Main declarations

* `TauCeti.norm_integral_Ioi_le_of_norm_le_mul_rpow`: if `‖f t‖ ≤ C * t ^ r` for almost every
  `t > x`, where `r < -1` and `0 < x`, then `‖∫ t in Ioi x, f t‖ ≤ C * (-x ^ (r + 1) / (r + 1))`.
* `TauCeti.lintegral_Ioi_inv_sq`: `∫⁻ y in Ioi A, (1 / ‖y‖₊) ^ 2 = ofReal A⁻¹` for `0 < A`, the
  integrand being the density of the hyperbolic area measure.
* `TauCeti.integrableOn_Ioi_inv_pow_succ_iff` and `TauCeti.integral_Ioi_inv_pow_succ`:
  `(x ^ (k + 1))⁻¹` is integrable on `(c, ∞)` iff `1 ≤ k ∧ 0 < c`, and
  `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)` for every `k : ℕ` and `0 ≤ c`.
* `TauCeti.integrableOn_Ioi_sum_inv_pow_add_two_smul_iff` and
  `TauCeti.integral_Ioi_sum_inv_pow_add_two_smul`: a finite sum `∑_{m ∈ s} x^-(m+2) b m` with
  vector coefficients is integrable on `(c, ∞)` iff `0 < c` or all coefficients on `s` vanish,
  and integrates term by term for `0 ≤ c`.
* `TauCeti.integrableOn_Ioi_inv_sq_iff`, `TauCeti.integral_Ioi_inv_sq` and
  `TauCeti.integral_Ioc_inv_sq`: the case `k = 1`, `∫_c^∞ dx / x ^ 2 = 1 / c` (for `0 ≤ c`),
  and its windowed form `∫_a^b dx / x ^ 2 = 1 / a - 1 / b` when `a ≤ b` and `0 ∉ [a, b]`.
* `TauCeti.integrableOn_rpow_mul_sqrt_div_sub_one_iff`: `w ↦ w ^ a √(w / (w - 1))` is integrable
  on `(1, ∞)` iff `a < -1`.
* `TauCeti.lintegral_Iic_ofReal_exp_mul`, `TauCeti.lintegral_Ioi_ofReal_exp_mul`,
  `TauCeti.lintegral_Ioi_ofReal_exp_neg_mul`: `∫⁻ s in Iic c, ofReal (exp (a s)) =
  ofReal (exp (a c) / a)` for `0 < a`, `∫⁻ s in Ioi c, ofReal (exp (a s)) =
  ofReal (-exp (a c) / a)` for `a < 0`, and `∫⁻ s in Ioi 0, ofReal (exp (-a s)) = ofReal a⁻¹`
  for `0 < a`.
* `TauCeti.integral_Ioi_exp_neg_mul`: the Bochner integral `∫ s in Ioi 0, exp (-a s) = a⁻¹`
  for `0 ≤ a`.
* `TauCeti.integrableOn_exp_neg_div_Ioi_iff` and `TauCeti.integrableOn_exp_div_Iic_iff`:
  `exp (-t) / t` is integrable on `(a, ∞)` iff `0 < a`, and `exp u / u` is integrable on
  `(-∞, y]` iff `y < 0`.
* `TauCeti.integrableAtFilter_inv_mul_one_add_log_sq`: the function
  `t ↦ (t (1 + log t) ^ 2)⁻¹` is integrable at infinity.
* `TauCeti.integrableOn_Ioi_rpow_mul_log_iff` and `TauCeti.integral_Ioi_rpow_mul_log_of_le`:
  `t ^ a * log t` is integrable on `(c, ∞)` iff `a < -1 ∧ 0 < c`, and
  `∫ t in Ioi c, t ^ a * log t = c ^ (a + 1) * (1 - (a + 1) * log c) / (a + 1) ^ 2` for
  `a ≤ -1` and `0 ≤ c`.
* `TauCeti.integrable_inv_sq_add_sq_iff`: `(x ^ 2 + c ^ 2)⁻¹` is integrable iff `c ≠ 0`.
* `TauCeti.one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq` and
  `TauCeti.integrable_one_div_sqrt_mul_sqrt_iff`: for `0 ≤ a, b` the inverse product of two
  quadratic square roots is dominated by a Cauchy integrand at `min a b`, and it is integrable
  on `ℝ` iff `a ≠ 0 ∧ b ≠ 0`.
* `TauCeti.integrableOn_rpow_mul_sin_iff` and `TauCeti.integral_Ioi_rpow_mul_sin`:
  `x ^ (-(alpha + 1)) * sin x` is integrable on `(0, ∞)` iff `0 < alpha < 1`, and its value there
  is `Γ(alpha + 1)⁻¹ * (π / (2 * cos (π * alpha / 2)))`.
* `TauCeti.integrableOn_and_norm_integral_rpow_smul_le` and
  `TauCeti.tendsto_smul_integral_Ioi_rpow_smul_nhdsGT_zero`: tail integrability and norm bound
  for `t ^ (-ε - 1) • f t`, and the Abelian limit `ε ∫_a^∞ t ^ (-ε - 1) g t → L` as `ε → 0⁺`
  for any `a > 0`. Through Mathlib's `LSeries_eq_mul_integral` this is the Abelian theorem for
  Dirichlet series.
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

/-! ### Power-law tails and inverse natural powers -/

/-- If `‖f t‖ ≤ C * t ^ r` for almost every `t > x`, where `r < -1` and `0 < x`, then
`‖∫ t in Ioi x, f t‖ ≤ C * (-x ^ (r + 1) / (r + 1))`, the tail integral of the bound. No
regularity of `f` is needed: if `f` is not integrable, its integral is `0`. -/
theorem norm_integral_Ioi_le_of_norm_le_mul_rpow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {C r x : ℝ} (hr : r < -1)
    (hx : 0 < x) (h : ∀ᵐ t ∂volume.restrict (Ioi x), ‖f t‖ ≤ C * t ^ r) :
    ‖∫ t in Ioi x, f t‖ ≤ C * (-x ^ (r + 1) / (r + 1)) := by
  have hb := norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hr hx).const_mul C)
    h
  rwa [integral_const_mul, integral_Ioi_rpow_of_lt hr hx] at hb

/-- **The improper integral of `1 / y²`**: `∫_A^∞ dy / y² = 1 / A` for `0 < A`, as a Lebesgue
integral of the nonnegative function `(1 / ‖y‖₊) ^ 2`. -/
theorem lintegral_Ioi_inv_sq {A : ℝ} (hA : 0 < A) :
    ∫⁻ y in Ioi A, (((1 / ‖y‖₊) ^ 2 : NNReal) : ENNReal) = ENNReal.ofReal A⁻¹ := by
  have hint := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hA
  have hval : ∫ y in Ioi A, y ^ (-2 : ℝ) = A⁻¹ := by
    convert integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hA using 1
    norm_num [Real.rpow_neg_one]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      Real.rpow_nonneg (hA.trans hy).le _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy : 0 < y := hA.trans hy
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [Real.rpow_neg hy.le, Real.nnNorm_of_nonneg hy.le]

/-- The inverse power `x ↦ (x ^ (k + 1))⁻¹` is integrable on `(c, ∞)` if and only if `1 ≤ k` and
`0 < c`. -/
theorem integrableOn_Ioi_inv_pow_succ_iff {k : ℕ} {c : ℝ} :
    IntegrableOn (fun x : ℝ => (x ^ (k + 1))⁻¹) (Ioi c) ↔ 1 ≤ k ∧ 0 < c := by
  have heq {d : ℝ} (hd : 0 ≤ d) :
      EqOn (fun x : ℝ => x ^ (-(k + 1 : ℝ))) (fun x => (x ^ (k + 1))⁻¹) (Ioi d) :=
    fun x (hx : d < x) => by
      simp only
      rw [Real.rpow_neg (hd.trans_lt hx).le, ← Nat.cast_add_one, Real.rpow_natCast]
  refine ⟨fun h => ?_, fun ⟨hk, hc⟩ => ?_⟩
  · have hk : 1 ≤ k := by
      by_contra! hk0
      have hk0 : k = 0 := by omega
      subst hk0
      exact not_integrableOn_Ioi_inv (a := c) (by simpa using h)
    have hc : 0 < c := by
      by_contra! hc0
      have h0 : IntegrableOn (fun x : ℝ => (x ^ (k + 1))⁻¹) (Ioi 0) :=
        h.mono_set (Ioi_subset_Ioi hc0)
      exact not_integrableOn_Ioi_rpow (-(k + 1 : ℝ))
        (h0.congr_fun (heq le_rfl).symm measurableSet_Ioi)
    exact ⟨hk, hc⟩
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) hc).congr_fun (heq hc.le) measurableSet_Ioi

/-- **The improper integral of a natural inverse power**: `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)` for
every `k : ℕ` and `0 ≤ c`. At `k = 0` or `c = 0` the integrand is not integrable and both sides
vanish. -/
theorem integral_Ioi_inv_pow_succ (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioi c, (x ^ (k + 1))⁻¹ = (k * c ^ k)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [integral_undef (mt integrableOn_Ioi_inv_pow_succ_iff.1 (by simp))]
    simp
  rcases hc.eq_or_lt with rfl | hc
  · rw [integral_undef (mt integrableOn_Ioi_inv_pow_succ_iff.1 (by simp))]
    simp [zero_pow hk.ne']
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := integral_Ioi_rpow_of_lt (a := -(k + 1 : ℝ)) (by linarith) hc
  have heq : EqOn (fun x : ℝ => x ^ (-(k + 1 : ℝ))) (fun x => (x ^ (k + 1))⁻¹) (Ioi c) :=
    fun x (hx : c < x) => by
      simp only
      rw [Real.rpow_neg (hc.trans hx).le, ← Nat.cast_add_one, Real.rpow_natCast]
  rw [show -(k + 1 : ℝ) + 1 = -(k : ℝ) by ring, Real.rpow_neg hc.le, Real.rpow_natCast,
    setIntegral_congr_fun measurableSet_Ioi heq] at h
  rw [h]
  field_simp

/-- A finite inverse-power sum `∑_{m ∈ s} (x ^ (m + 2))⁻¹ • b m` is integrable on `(c, ∞)` if
and only if `0 < c` or every coefficient `b m` for `m ∈ s` vanishes: if any coefficient is
nonzero, the highest-order singularity makes the sum non-integrable near `0`. -/
theorem integrableOn_Ioi_sum_inv_pow_add_two_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : ℕ → E} {s : Finset ℕ} {c : ℝ} :
    IntegrableOn (fun x : ℝ ↦ ∑ m ∈ s, (x ^ (m + 2))⁻¹ • b m) (Ioi c) ↔
      0 < c ∨ ∀ m ∈ s, b m = 0 := by
  refine ⟨fun hint ↦ ?_, ?_⟩
  · by_contra! h
    obtain ⟨hc0, m₀, hm₀, hbm₀⟩ := h
    classical
    let t := s.filter fun m ↦ b m ≠ 0
    have ht : t.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨hm₀, hbm₀⟩⟩
    let M := t.max' ht
    have hM : M ∈ t := Finset.max'_mem t ht
    have hbM : 0 < ‖b M‖ := norm_pos_iff.2 (Finset.mem_filter.1 hM).2
    have hcont : Continuous fun x : ℝ ↦ b M + ∑ m ∈ t.erase M, x ^ (M - m) • b m := by fun_prop
    have hval0 : ‖b M + ∑ m ∈ t.erase M, (0 : ℝ) ^ (M - m) • b m‖ = ‖b M‖ := by
      rw [Finset.sum_eq_zero fun m hm ↦ by
        have hlt := lt_of_le_of_ne (Finset.le_max' t m (Finset.mem_of_mem_erase hm))
          (Finset.ne_of_mem_erase hm)
        rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_smul], add_zero]
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.1 <|
      (hcont.norm.continuousAt (x := 0)).tendsto.eventually_const_lt
        (by rw [hval0]; exact half_lt_self hbM)
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-((M + 2 : ℕ) : ℝ))) (Ioo 0 δ) := by
      refine ((hint.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hc0))).norm.const_mul
        (2 / ‖b M‖)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx0, hxδ⟩
      have hnorm : ‖b M‖ / 2 < ‖b M + ∑ m ∈ t.erase M, x ^ (M - m) • b m‖ :=
        hδ_lt (y := x) (by simpa [Real.dist_eq, abs_of_pos hx0] using hxδ)
      have hsum : x ^ (M + 2) • ∑ m ∈ s, (x ^ (m + 2))⁻¹ • b m =
          b M + ∑ m ∈ t.erase M, x ^ (M - m) • b m := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun m ↦ b m ≠ 0) s) fun m hm hmt ↦ by
            simp [show b m = 0 by simpa [t, hm] using hmt],
          Finset.smul_sum, ← Finset.add_sum_erase _ _ hM, smul_smul,
          mul_inv_cancel₀ (pow_ne_zero _ hx0.ne'), one_smul]
        refine congrArg (b M + ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
        have hmM : m ≤ M := Finset.le_max' t m (Finset.mem_of_mem_erase hm)
        rw [smul_smul, show M + 2 = (M - m) + (m + 2) by omega, pow_add,
          mul_inv_cancel_right₀ (pow_ne_zero _ hx0.ne')]
      rw [← hsum, norm_smul, Real.norm_of_nonneg (pow_nonneg hx0.le _)] at hnorm
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le,
        Real.rpow_natCast, inv_le_iff_one_le_mul₀ (pow_pos hx0 _), div_mul_eq_mul_div,
        div_mul_eq_mul_div, le_div_iff₀ hbM]
      linarith
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).1 hrpow
    have : (2 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 M
    linarith
  · rintro (hc | h0)
    · exact integrable_finsetSum _ fun m _ ↦
        (integrableOn_Ioi_inv_pow_succ_iff.2 ⟨Nat.succ_pos m, hc⟩).smul_const _
    · exact integrableOn_zero.congr_fun (fun x _ ↦
        (Finset.sum_eq_zero fun m hm ↦ by simp [h0 m hm]).symm) measurableSet_Ioi

/-- **The improper integral of a finite inverse-power sum**: for `0 ≤ c` and vectors `b m`,
`∫_c^∞ ∑_{m ∈ s} x^-(m+2) b m dx = ∑_{m ∈ s} ((m + 1) c^(m+1))⁻¹ b m`, by
`TauCeti.integral_Ioi_inv_pow_succ` term by term. At `c = 0` both sides vanish. -/
theorem integral_Ioi_sum_inv_pow_add_two_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (b : ℕ → E) (s : Finset ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioi c, ∑ m ∈ s, (x ^ (m + 2))⁻¹ • b m =
      ∑ m ∈ s, (((m : ℝ) + 1) * c ^ (m + 1))⁻¹ • b m := by
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, inv_zero, zero_smul, Finset.sum_const_zero]
    by_cases h0 : ∀ m ∈ s, b m = 0
    · rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun x _ ↦
        Finset.sum_eq_zero fun m hm ↦ by simp [h0 m hm], integral_zero]
    · exact integral_undef (mt integrableOn_Ioi_sum_inv_pow_add_two_smul_iff.1 (by simp [h0]))
  · rw [integral_finsetSum _ fun m _ ↦
      (integrableOn_Ioi_inv_pow_succ_iff.2 ⟨Nat.succ_pos m, hc⟩).smul_const _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_smul_const]
    have h := integral_Ioi_inv_pow_succ (m + 1) hc.le
    push_cast at h
    rw [h]

/-- The function `x ↦ (x ^ 2)⁻¹` is integrable on `(c, ∞)` if and only if `0 < c`: the case
`k = 1` of `TauCeti.integrableOn_Ioi_inv_pow_succ_iff`. -/
theorem integrableOn_Ioi_inv_sq_iff {c : ℝ} :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi c) ↔ 0 < c := by
  simpa using integrableOn_Ioi_inv_pow_succ_iff (k := 1) (c := c)

/-- **The improper integral of `1 / x ^ 2`**: `∫_c^∞ dx / x ^ 2 = 1 / c` for `0 ≤ c`, the case
`k = 1` of `TauCeti.integral_Ioi_inv_pow_succ`. At `c = 0` both sides are `0`, the integrand
not being integrable near `0`. -/
theorem integral_Ioi_inv_sq {c : ℝ} (hc : 0 ≤ c) : ∫ x in Ioi c, (x ^ 2)⁻¹ = c⁻¹ := by
  simpa using integral_Ioi_inv_pow_succ 1 hc

/-- `∫_a^b dx / x ^ 2 = 1 / a - 1 / b` over `(a, b]` when `a ≤ b` and `0 ∉ [a, b]`. -/
theorem integral_Ioc_inv_sq {a b : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    ∫ x in Ioc a b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  rw [← intervalIntegral.integral_of_le hab]
  have h := integral_zpow (a := a) (b := b) (n := -2)
    (Or.inr ⟨by norm_num, by rwa [uIcc_of_le hab]⟩)
  norm_num [zpow_neg] at h
  rw [h]
  ring

/-- The function `w ↦ w ^ a √(w / (w - 1))` is integrable on `(1, ∞)` if and only if `a < -1`:
near `1` it is `O((w - 1) ^ (-1 / 2))`, and on `(2, ∞)` it is comparable to `w ^ a`. -/
theorem integrableOn_rpow_mul_sqrt_div_sub_one_iff {a : ℝ} :
    IntegrableOn (fun w : ℝ ↦ w ^ a * √(w / (w - 1))) (Ioi 1) ↔ a < -1 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · refine (integrableOn_Ioi_rpow_iff zero_lt_one).1 <| h.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
    have hge : 1 ≤ √(w / (w - 1)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ (by linarith)]
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hw.le) _)]
    exact le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hw.le) _) hge
  · have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ w ^ a * √(w / (w - 1))) :=
      (by fun_prop : Measurable fun w : ℝ ↦ w ^ a * √(w / (w - 1))).aestronglyMeasurable
    rw [← Ioc_union_Ioi_eq_Ioi one_le_two]
    refine IntegrableOn.union ?_ ?_
    · have hi : IntegrableOn (fun w : ℝ ↦ √2 * (w - 1) ^ (-1 / 2 : ℝ)) (Ioc 1 2) := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two).1 ?_
        simpa [one_add_one_eq_two] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0)
          (b := 1) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_right 1).const_mul √2
      refine hi.mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w ⟨hw1, hw2⟩
      have hw0 : 0 < w - 1 := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hpow : w ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by linarith)
      have hsq : √(w / (w - 1)) ≤ √2 * (w - 1) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div' _ hw0.le, div_eq_mul_inv, Real.sqrt_eq_rpow (w - 1),
          ← Real.rpow_neg hw0.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
        gcongr
      calc w ^ a * √(w / (w - 1)) ≤ 1 * (√2 * (w - 1) ^ (-1 / 2 : ℝ)) := by gcongr
        _ = _ := one_mul _
    · refine ((integrableOn_Ioi_rpow_of_lt ha two_pos).const_mul √2).mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw2 : 2 < w)
      rw [Real.norm_of_nonneg (by positivity), mul_comm]
      gcongr
      rw [div_le_iff₀ (by linarith)]
      linarith

/-! ### Exponential tails -/

/-- `∫_{-∞}^c e^{a s} ds = e^{a c} / a` for `0 < a`, as a Lebesgue integral. -/
theorem lintegral_Iic_ofReal_exp_mul {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫⁻ s in Iic c, ENNReal.ofReal (Real.exp (a * s)) =
      ENNReal.ofReal (Real.exp (a * c) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic ha c)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Iic ha]

/-- `∫_c^∞ e^{a s} ds = -e^{a c} / a` for `a < 0`, as a Lebesgue integral. -/
theorem lintegral_Ioi_ofReal_exp_mul {a : ℝ} (ha : a < 0) (c : ℝ) :
    ∫⁻ s in Ioi c, ENNReal.ofReal (Real.exp (a * s)) =
      ENNReal.ofReal (-Real.exp (a * c) / a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha c)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi ha]

/-- `∫_0^∞ e^{-a s} ds = 1 / a` for `0 < a`, as a Lebesgue integral. -/
theorem lintegral_Ioi_ofReal_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-a * s)) = ENNReal.ofReal a⁻¹ := by
  rw [lintegral_Ioi_ofReal_exp_mul (neg_neg_of_pos ha)]
  simp

/-- `∫_0^∞ e^{-a s} ds = 1 / a` for `0 ≤ a`, as a Bochner integral. At `a = 0` both sides are `0`,
the constant `1` not being integrable on `(0, ∞)`. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in Ioi 0, Real.exp (-a * s) = a⁻¹ := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [measureReal_def]
  · rw [integral_exp_mul_Ioi (neg_neg_of_pos ha)]
    simp

/-- `t ↦ exp (-t) / t` is integrable on `(a, ∞)` if and only if `0 < a`. -/
theorem integrableOn_exp_neg_div_Ioi_iff {a : ℝ} :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t) (Ioi a) ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · by_contra! ha
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1) := by
      refine ((h.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))).const_mul
        (Real.exp 1)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg_one,
        mul_div_assoc', ← Real.exp_add, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (Real.one_le_exp (by linarith)) ht0.le
    exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h1)
  · refine Integrable.mono' (g := fun t : ℝ ↦ Real.exp (-t) / a)
      ((integrableOn_exp_neg_Ioi a).div_const a)
      (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-t) / t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : a < t)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (ha.trans ht)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha ht.le

/-- `u ↦ exp u / u` is integrable on `(-∞, y]` if and only if `y < 0`. -/
theorem integrableOn_exp_div_Iic_iff {y : ℝ} :
    IntegrableOn (fun u : ℝ ↦ Real.exp u / u) (Iic y) ↔ y < 0 := by
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have hiff := MeasurePreserving.integrableOn_comp_preimage
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun t : ℝ ↦ Real.exp (-t) / t) (s := Ioi (-y))
  have hpre : Neg.neg ⁻¹' Ioi (-y) = Iio y := by
    ext u
    simp
  simp only [hpre, Function.comp_def, neg_neg, div_neg] at hiff
  rw [← neg_pos, ← integrableOn_exp_neg_div_Ioi_iff, ← hiff]
  exact ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩

/-! ### Logarithmic weights -/

/-- The function `(t (1 + log t) ^ 2)⁻¹` is integrable at infinity. On `Ioi 1` it is dominated
by Mathlib's log-Cauchy density `(t (1 + (log t) ^ 2))⁻¹`. -/
theorem integrableAtFilter_inv_mul_one_add_log_sq :
    IntegrableAtFilter (fun u : ℝ ↦ (u * (1 + Real.log u) ^ 2)⁻¹) atTop := by
  refine ⟨Ioi 1, Ioi_mem_atTop 1, ?_⟩
  have hmaj : IntegrableOn (fun u : ℝ ↦ (u * (1 + Real.log u ^ 2))⁻¹) (Ioi (1 : ℝ)) :=
    ((integrableOn_Ioi_zero_inv_mul_one_add_log_sq (b := 1) one_ne_zero).congr_fun
      (fun u _ ↦ by rw [one_mul]) measurableSet_Ioi).mono_set (Ioi_subset_Ioi zero_le_one)
  refine MeasureTheory.Integrable.mono hmaj (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : (1 : ℝ) < u := hu
  have hL : (0 : ℝ) ≤ Real.log u := Real.log_nonneg hu1.le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  gcongr
  nlinarith

/-- The function `t ↦ t ^ a * log t` is integrable on `(c, ∞)` if and only if `a < -1` and
`0 < c`. -/
theorem integrableOn_Ioi_rpow_mul_log_iff {a c : ℝ} :
    IntegrableOn (fun t : ℝ ↦ t ^ a * Real.log t) (Ioi c) ↔ a < -1 ∧ 0 < c := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hc⟩ ↦ ?_⟩
  · have ha : a < -1 := by
      by_contra! ha
      set M := max c (Real.exp 1)
      have hM : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioi M) := by
        refine (h.mono_set (Ioi_subset_Ioi (le_max_left c _))).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htE : Real.exp 1 < t := (le_max_right c _).trans_lt ht
        have ht1 : 1 < t := (Real.one_lt_exp_iff.2 zero_lt_one).trans htE
        have hlog : 1 ≤ Real.log t := by
          simpa using Real.log_le_log (Real.exp_pos 1) htE.le
        rw [Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans ht1.le)), ← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le ht1.le ha).trans
          (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans ht1.le) _) hlog)
      exact not_integrableOn_Ioi_inv hM
    have hc : 0 < c := by
      by_contra! hc
      have h0 : IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioo 0 (Real.exp (-1))) := by
        refine (h.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hc))).norm.mono'
          (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, htE⟩
        have hlog : Real.log t ≤ -1 := by
          simpa using Real.log_le_log ht0 htE.le
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), norm_mul,
          Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.norm_eq_abs]
        exact le_mul_of_one_le_right (Real.rpow_nonneg ht0.le _)
          (by linarith [neg_le_abs (Real.log t)])
      have := (intervalIntegral.integrableOn_Ioo_rpow_iff (Real.exp_pos (-1))).1 h0
      linarith
    exact ⟨ha, hc⟩
  · set M := max c 1
    have hM1 : 1 ≤ M := le_max_right c 1
    have h_cpt : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.log t) (Ioc c M) := by
      refine (ContinuousOn.integrableOn_Icc (a := c) (b := M) ?_).mono_set Ioc_subset_Icc_self
      exact (continuousOn_id.rpow_const fun t (ht : t ∈ Icc c M) ↦
        Or.inl (hc.trans_le ht.1).ne').mul
        (continuousOn_log.mono fun t (ht : t ∈ Icc c M) ↦ (hc.trans_le ht.1).ne')
    have h_tail : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.log t) (Ioi M) := by
      simpa only [sub_sub_cancel] using
        (integrableOn_rpow_mul_log (η := -1 - a) (sub_pos.2 ha)).mono_set (Ioi_subset_Ioi hM1)
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_left c 1)]
    exact h_cpt.union h_tail

/-- **The improper integral `∫_c^∞ t ^ a * log t dt`** for `a ≤ -1` and `0 ≤ c`. At `a = -1` or
`c = 0` the integrand is not integrable and both sides vanish. -/
theorem integral_Ioi_rpow_mul_log_of_le {a c : ℝ} (ha : a ≤ -1) (hc : 0 ≤ c) :
    ∫ t in Ioi c, t ^ a * Real.log t =
      c ^ (a + 1) * (1 - (a + 1) * Real.log c) / (a + 1) ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [integral_undef (mt integrableOn_Ioi_rpow_mul_log_iff.1 (by simp))]
    simp
  rcases hc.eq_or_lt with rfl | hc
  · rw [integral_undef (mt integrableOn_Ioi_rpow_mul_log_iff.1 (by simp)),
      Real.zero_rpow (by linarith)]
    simp
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd : ∀ t ∈ Ici c,
      HasDerivAt (fun x : ℝ ↦ ((a + 1) * (x ^ (a + 1) * Real.log x) - x ^ (a + 1)) / (a + 1) ^ 2)
        (t ^ a * Real.log t) t := fun t (ht : c ≤ t) ↦ by
    have ht0 : t ≠ 0 := (hc.trans_le ht).ne'
    refine ((((Real.hasDerivAt_rpow_mul_log (a + 1) ht0).const_mul (a + 1)).sub
      (Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl ht0))).div_const
      ((a + 1) ^ 2)).congr_deriv ?_
    rw [add_sub_cancel_right]
    field_simp
    ring
  have hlim_log : Tendsto (fun t : ℝ ↦ t ^ (a + 1) * Real.log t) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop (by linarith : 0 < -(a + 1))).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, neg_neg, mul_comm]
  have hlim_rpow : Tendsto (fun t : ℝ ↦ t ^ (a + 1)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -(a + 1))
  have ht : Tendsto
      (fun t : ℝ ↦ ((a + 1) * (t ^ (a + 1) * Real.log t) - t ^ (a + 1)) / (a + 1) ^ 2)
      atTop (𝓝 0) := by
    simpa using ((hlim_log.const_mul (a + 1)).sub hlim_rpow).div_const ((a + 1) ^ 2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_Ioi_rpow_mul_log_iff.2 ⟨ha, hc⟩) ht]
  ring

/-! ### Quadratic and square-root denominators -/

/-- The inverse quadratic `x ↦ (x ^ 2 + c ^ 2)⁻¹` is integrable on `ℝ` if and only if `c ≠ 0`. -/
theorem integrable_inv_sq_add_sq_iff {c : ℝ} :
    Integrable (fun x : ℝ ↦ (x ^ 2 + c ^ 2)⁻¹) ↔ c ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · rintro rfl
    exact (integrableOn_Ioi_inv_sq_iff.1 (by simpa using h.integrableOn (s := Ioi 0))).false
  · have hscale (x : ℝ) : (c ^ 2)⁻¹ * (1 + (x / c) ^ 2)⁻¹ = (x ^ 2 + c ^ 2)⁻¹ := by
      field_simp [hc]
      ring
    exact ((integrable_inv_one_add_sq.comp_div hc).const_mul (c ^ 2)⁻¹).congr
      (Eventually.of_forall hscale)

/-- For nonnegative radii, the inverse product of two quadratic square roots is bounded by the
Cauchy integrand at their minimum radius. -/
theorem one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    1 / (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2)) ≤
      ((min a b) ^ 2 + t ^ 2)⁻¹ := by
  have hd : 0 ≤ min a b := le_min ha hb
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (min a b)) (sq_nonneg t)) with h0 | hpos
  · have hm : min a b = 0 := by nlinarith [sq_nonneg (min a b), sq_nonneg t]
    have ht : t = 0 := by nlinarith [sq_nonneg (min a b), sq_nonneg t]
    rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩
    · have ha0 : a = 0 := h ▸ hm
      rw [hm, ha0, ht]
      simp
    · have hb0 : b = 0 := h ▸ hm
      rw [hm, hb0, ht]
      simp
  · rw [one_div]
    apply inv_anti₀ hpos
    calc
      (min a b) ^ 2 + t ^ 2 =
          Real.sqrt ((min a b) ^ 2 + t ^ 2) * Real.sqrt ((min a b) ^ 2 + t ^ 2) :=
        (Real.mul_self_sqrt hpos.le).symm
      _ ≤ _ := by
        gcongr <;> nlinarith [min_le_left a b, min_le_right a b]

/-- The inverse product of `√(a² + t²)` and `√(b² + t²)` is integrable on the whole real line
if and only if both `a` and `b` are nonzero. -/
theorem integrable_one_div_sqrt_mul_sqrt_iff {a b : ℝ} :
    Integrable (fun t : ℝ ↦ 1 /
      (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2))) ↔ a ≠ 0 ∧ b ≠ 0 := by
  have hnot (c : ℝ) : ¬ Integrable (fun t : ℝ ↦
      1 / (Real.sqrt (0 ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2))) := by
    intro h
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1) := by
      refine ((h.integrableOn (s := Ioo 0 1)).const_mul (Real.sqrt (c ^ 2 + 1))).mono'
        (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg_one, zero_pow two_ne_zero,
        zero_add, Real.sqrt_sq ht0.le, mul_one_div, inv_eq_one_div]
      have hsq : Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt (c ^ 2 + 1) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rw [div_le_div_iff₀ ht0 (mul_pos ht0 (Real.sqrt_pos.2 (by positivity)))]
      nlinarith
    exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h1)
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · rintro rfl
    exact hnot b h
  · rintro rfl
    exact hnot a (by simpa only [mul_comm (Real.sqrt (a ^ 2 + _))] using h)
  · have hC : Integrable (fun t : ℝ ↦ ((min |a| |b|) ^ 2 + t ^ 2)⁻¹) := by
      simpa only [add_comm] using
        integrable_inv_sq_add_sq_iff.2 (lt_min (abs_pos.2 ha) (abs_pos.2 hb)).ne'
    refine hC.mono' (by fun_prop : Measurable fun t : ℝ ↦
      1 / (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa only [sq_abs] using
      one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq (abs_nonneg a) (abs_nonneg b) t

/-! ### Power-weighted sine integral -/

/-- The function `x ↦ x ^ (-(alpha + 1)) * sin x` is integrable on the positive half-line if and
only if `0 < alpha < 1`. -/
theorem integrableOn_rpow_mul_sin_iff {alpha : ℝ} :
    IntegrableOn (fun x : ℝ ↦ x ^ (-(alpha + 1)) * sin x) (Ioi 0) ↔ alpha ∈ Ioo 0 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun halpha ↦ ?_⟩
  · by_contra! hle
    refine not_integrableOn_Ioi_sin_sq_div (a := 1) <|
      (h.mono_set (Ioi_subset_Ioi zero_le_one)).norm.mono'
        (by fun_prop : Measurable fun t : ℝ ↦ sin t ^ 2 / t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hx0.le), norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.norm_eq_abs,
      div_eq_mul_inv, mul_comm, ← Real.rpow_neg_one]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
      (by rw [← sq_abs]; nlinarith [abs_sin_le_one x, abs_nonneg (sin x)])
      (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
  · by_contra! hge
    have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 1) := by
      refine ((h.mono_set Ioo_subset_Ioi_self).norm.const_mul 2).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx0, hx1⟩
      have hsin : x / 2 ≤ sin x := by
        linarith [sin_ge_sub_cube hx0.le,
          pow_le_of_le_one hx0.le hx1.le (Nat.succ_ne_zero 2)]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc x ^ (-1 : ℝ) ≤ x ^ (-alpha) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith)
        _ = 2 * (x ^ (-(alpha + 1)) * (x / 2)) := by
          rw [show -alpha = -(alpha + 1) + 1 by ring, Real.rpow_add_one hx0.ne']; ring
        _ ≤ 2 * ‖x ^ (-(alpha + 1)) * sin x‖ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx0.le _)).trans (le_abs_self _))
          zero_le_two
    exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h1)
  · rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
    refine IntegrableOn.union ?_ ?_
    · refine ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2
        (by linarith [halpha.2] : -1 < -alpha)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx0, _⟩
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.norm_eq_abs]
      calc x ^ (-(alpha + 1)) * |sin x|
          ≤ x ^ (-(alpha + 1)) * |x| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.rpow_nonneg hx0.le _)
        _ = x ^ (-alpha) := by
          rw [abs_of_pos hx0, show -alpha = -(alpha + 1) + 1 by ring, Real.rpow_add_one hx0.ne']
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine (integrableOn_Ioi_rpow_of_lt (a := -(alpha + 1)) (by linarith [halpha.1])
        one_pos).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx.le) _),
        Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hx.le) _) (abs_sin_le_one x)

/-- For `0 < alpha < 1`, the power-weighted sine integral on the positive half-line is
`Γ(alpha + 1)⁻¹ * (π / (2 * cos (π * alpha / 2)))`. -/
theorem integral_Ioi_rpow_mul_sin {alpha : ℝ} (halpha : alpha ∈ Ioo 0 1) :
    ∫ x in Ioi (0 : ℝ), x ^ (-(alpha + 1)) * sin x =
      (Real.Gamma (alpha + 1))⁻¹ * (Real.pi / (2 * Real.cos (Real.pi * alpha / 2))) := by
  have hint := integrableOn_rpow_mul_sin_iff.2 halpha
  have hlap_ex := TauCeti.integral_Ioi_rpow_neg_smul (E := ℝ) (by linarith [halpha.1]) hint
  simp only [smul_eq_mul] at hlap_ex
  rw [hlap_ex]
  have hlap : EqOn (fun s : ℝ ↦ s ^ alpha *
      ∫ x in Ioi (0 : ℝ), Real.exp (-(x * s)) * Real.sin x)
      (fun s ↦ s ^ alpha / (1 + s ^ 2)) (Ioi 0) := by
    intro s (hs : 0 < s)
    dsimp only
    rw [TauCeti.integral_Ioi_exp_neg_mul_mul_sin hs]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hlap]
  have hbeta := TauCeti.integral_rpow_div_one_add_sq (s := alpha + 1)
    (by linarith [halpha.1]) (by linarith [halpha.2])
  have htrig : Real.sin (Real.pi * (alpha + 1) / 2) =
      Real.cos (Real.pi * alpha / 2) := by
    rw [show Real.pi * (alpha + 1) / 2 = Real.pi * alpha / 2 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
  simpa only [add_sub_cancel_right, htrig] using
    congrArg (fun z ↦ (Real.Gamma (alpha + 1))⁻¹ * z) hbeta

/-! ### Abelian limit for power weights -/

/-- Let `a > 0`, `ε > 0`, and let `f` be locally integrable on `[a, ∞)`. If `‖f t‖ ≤ c` for all
`t > T`, then `t ^ (-ε - 1) • f t` is integrable on `(a, ∞)` and its integral has norm at most
`a ^ (-ε - 1) * ∫ t in Ioc a T, ‖f t‖ + c * (a ^ (-ε) / ε)`. -/
theorem integrableOn_and_norm_integral_rpow_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {a ε c T : ℝ} (ha : 0 < a) (hε : 0 < ε) (hf : LocallyIntegrableOn f (Ici a))
    (hc : ∀ t, T < t → ‖f t‖ ≤ c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1) • f t) (Ioi a) ∧
      ‖∫ t in Ioi a, t ^ (-ε - 1) • f t‖ ≤
        a ^ (-ε - 1) * (∫ t in Ioc a T, ‖f t‖) + c * (a ^ (-ε) / ε) := by
  have hc0 : 0 ≤ c := (norm_nonneg (f (T + 1))).trans (hc (T + 1) (lt_add_one T))
  have hw : IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  have hf_ioc : IntegrableOn f (Ioc a T) :=
    (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  set b : ℝ → ℝ :=
    fun t ↦ a ^ (-ε - 1) * (Ioc a T).indicator (fun t ↦ ‖f t‖) t + c * t ^ (-ε - 1)
  have hb_ind : IntegrableOn (fun t ↦ a ^ (-ε - 1) * (Ioc a T).indicator (fun t ↦ ‖f t‖) t)
      (Ioi a) :=
    ((IntegrableOn.integrable_indicator hf_ioc.norm measurableSet_Ioc).integrableOn).const_mul _
  have hb : IntegrableOn b (Ioi a) := hb_ind.add (hw.const_mul _)
  have hbound : ∀ t ∈ Ioi a, ‖t ^ (-ε - 1) • f t‖ ≤ b t := by
    intro t (ht : a < t)
    have hw0 : 0 ≤ t ^ (-ε - 1) := Real.rpow_nonneg (ha.trans ht).le _
    have hwa : t ^ (-ε - 1) ≤ a ^ (-ε - 1) :=
      Real.rpow_le_rpow_of_nonpos ha ht.le (by linarith)
    rw [norm_smul, Real.norm_of_nonneg hw0]
    by_cases htT : t ≤ T
    · have hmem : t ∈ Ioc a T := ⟨ht, htT⟩
      have hbt : b t = a ^ (-ε - 1) * ‖f t‖ + c * t ^ (-ε - 1) := by
        simp [b, indicator_of_mem hmem]
      rw [hbt]
      nlinarith [norm_nonneg (f t), mul_nonneg hc0 hw0]
    · have hmem : t ∉ Ioc a T := fun h ↦ htT h.2
      have hbt : b t = c * t ^ (-ε - 1) := by simp [b, indicator_of_notMem hmem]
      rw [hbt, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hc t (not_le.mp htT)) hw0
  have hbound_ae : ∀ᵐ t ∂(volume.restrict (Ioi a)), ‖t ^ (-ε - 1) • f t‖ ≤ b t :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hbound)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-ε - 1) • f t) (volume.restrict (Ioi a)) :=
    ((ContinuousOn.rpow_const continuousOn_id fun t (ht : a < t) ↦
      Or.inl (ha.trans ht).ne').aestronglyMeasurable measurableSet_Ioi).smul
      (hf.aestronglyMeasurable.mono_set Ioi_subset_Ici_self)
  have hw_val : ∫ t in Ioi a, t ^ (-ε - 1) = a ^ (-ε) / ε := by
    rw [integral_Ioi_rpow_of_lt (by linarith) ha, sub_add_cancel, neg_div_neg_eq]
  have hb_eq : ∫ t in Ioi a, b t =
      a ^ (-ε - 1) * (∫ t in Ioc a T, ‖f t‖) + c * (a ^ (-ε) / ε) := by
    rw [integral_add hb_ind (hw.const_mul _), integral_const_mul, integral_const_mul,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self, hw_val]
  exact ⟨hb.mono' hmeas hbound_ae, hb_eq ▸ norm_integral_le_of_norm_le hb hbound_ae⟩

/-- **An Abelian limit for the weights `ε t ^ (-ε - 1)`.** If `a > 0`, `g` is locally integrable on
`[a, ∞)` and `g t → L` as `t → ∞`, then `ε ∫_a^∞ t ^ (-ε - 1) g t → L` as `ε → 0⁺`. -/
theorem tendsto_smul_integral_Ioi_rpow_smul_nhdsGT_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {L : E} {a : ℝ} (ha : 0 < a)
    (hg : LocallyIntegrableOn g (Ici a)) (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun ε : ℝ ↦ ε • ∫ t in Ioi a, t ^ (-ε - 1) • g t) (𝓝[>] 0) (𝓝 L) := by
  have hgL : LocallyIntegrableOn (fun t ↦ g t - L) (Ici a) := hg.sub (locallyIntegrableOn_const L)
  have hL : Tendsto (fun ε : ℝ ↦ a ^ (-ε) • L) (𝓝[>] 0) (𝓝 L) := by
    have hpow : Tendsto (fun ε : ℝ ↦ a ^ (-ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ a ^ (-ε)) 0 :=
        continuousAt_const.rpow continuousAt_neg (Or.inl ha.ne')
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hpow.smul_const L
  have hsub : Tendsto (fun ε : ℝ ↦ ε • ∫ t in Ioi a, t ^ (-ε - 1) • (g t - L)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hlim.eventually (Metric.closedBall_mem_nhds L (half_pos hδ)))
    set K := ∫ t in Ioc a T, ‖g t - L‖
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε * a ^ (-ε - 1) * K + δ / 2 * a ^ (-ε)) 0 :=
      ((continuousAt_id.mul (continuousAt_const.rpow (continuousAt_neg.sub continuousAt_const)
        (Or.inl ha.ne'))).mul continuousAt_const).add
        (continuousAt_const.mul (continuousAt_const.rpow continuousAt_neg (Or.inl ha.ne')))
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * a ^ (-ε - 1) * K + δ / 2 * a ^ (-ε) < δ :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using half_pos hδ)
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε_lt (hε : 0 < ε)
    obtain ⟨_, hnorm⟩ := integrableOn_and_norm_integral_rpow_smul_le ha hε hgL fun t ht ↦ by
      simpa [dist_eq_norm] using hT t ht.le
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖∫ t in Ioi a, t ^ (-ε - 1) • (g t - L)‖
        ≤ ε * (a ^ (-ε - 1) * K + δ / 2 * (a ^ (-ε) / ε)) := mul_le_mul_of_nonneg_left hnorm hε.le
      _ = ε * a ^ (-ε - 1) * K + δ / 2 * a ^ (-ε) := by field_simp
      _ < δ := hε_lt
  have hsum : Tendsto (fun ε : ℝ ↦ (ε • ∫ t in Ioi a, t ^ (-ε - 1) • (g t - L)) + a ^ (-ε) • L)
      (𝓝[>] 0) (𝓝 L) := by
    simpa using hsub.add hL
  refine hsum.congr' ?_
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (Metric.closedBall_mem_nhds L zero_lt_one))
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1) • (g t - L)) (Ioi a) :=
    (integrableOn_and_norm_integral_rpow_smul_le ha hε hgL fun t ht ↦ by
      simpa [dist_eq_norm] using hT t ht.le).1
  have hw : IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  have hdecomp : (fun t : ℝ ↦ t ^ (-ε - 1) • g t) =
      fun t ↦ t ^ (-ε - 1) • (g t - L) + t ^ (-ε - 1) • L := by
    ext t; rw [← smul_add, sub_add_cancel]
  rw [hdecomp, integral_add hint (hw.smul_const L), integral_smul_const, smul_add, smul_smul,
    integral_Ioi_rpow_of_lt (by linarith) ha, sub_add_cancel, neg_div_neg_eq,
    mul_div_cancel₀ _ hε.ne']

end TauCeti
