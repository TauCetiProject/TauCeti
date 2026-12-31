/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.MellinWeight
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import TauCeti.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonIntegrable
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Improper-integral asymptotics and logarithmic decay

This file extends Mathlib's improper-integral estimates with a bound on tail integrals of
functions dominated by `C * t ^ r`, `r < -1`, an Abelian limit for the averages
`ε ∫_a^∞ t ^ (-ε - 1) g t`, integrability characterizations for
`(x ^ 2 + c ^ 2)⁻¹` for real `c`,
`(√(a ^ 2 + t ^ 2) * √(b ^ 2 + t ^ 2))⁻¹`,
`t ^ a * log t`, `exp (-t) / t`, `exp u / u`, `w ^ a √(w / (w - 1))`, and
`x ^ (-(alpha + 1)) * sin x`, integrability at infinity of `(t (1 + log t) ^ 2)⁻¹`, and the
closed forms `∫_A^∞ dy / y² = 1 / A`, `∫_{-∞}^c e^{a s} ds = e^{a c} / a`,
`∫_c^∞ e^{a s} ds = -e^{a c} / a`, and `∫_0^∞ e^{-a s} ds = 1 / a` as Lebesgue integrals,
and `∫_0^∞ e^{-a s} ds = 1 / a`, `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)`, and
`∫_c^∞ t ^ a * log t dt = c ^ (a + 1) * (1 - (a + 1) * log c) / (a + 1) ^ 2` as Bochner integrals.
For complex `c`, we prove that `c.re ≠ 0` suffices for integrability of `(x ^ 2 + c ^ 2)⁻¹`.

It also evaluates the power-weighted sine integral on the positive half-line for exponents between
zero and one.

## Main declarations

* `TauCeti.norm_integral_Ioi_le_of_norm_le_mul_rpow`: if `‖f t‖ ≤ C * t ^ r` for almost every
  `t > x`, where `r < -1` and `0 < x`, then `‖∫ t in Ioi x, f t‖ ≤ C * (-x ^ (r + 1) / (r + 1))`.
* `TauCeti.lintegral_Ici_ofReal_inv_eq_top`, `TauCeti.lintegral_Ioi_ofReal_inv_eq_top`, and
  `TauCeti.lintegral_Ici_ofReal_mul_inv_eq_top`: divergence of
  `∫⁻ t in Ici b, ENNReal.ofReal t⁻¹`, `∫⁻ t in Ioi b, ENNReal.ofReal t⁻¹`, and
  `∫⁻ t in Ici b, ENNReal.ofReal (a * t⁻¹)` for `0 < a` and any `b : ℝ`.
* `TauCeti.lintegral_Ioi_inv_sq`: `∫⁻ y in Ioi A, (1 / ‖y‖₊) ^ 2 = ofReal A⁻¹` for `0 < A`, the
  integrand being the density of the hyperbolic area measure.
* `TauCeti.integral_Ioi_inv_pow_succ`:
  `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)` for every `k : ℕ` and `0 ≤ c`.
* `TauCeti.mul_integral_inv_pow_succ`: its version on a bounded interval,
  `k ∫_c^d dx / x^(k+1) = 1 / c^k - 1 / d^k` for every `k : ℕ`, when `0` is not between `c` and `d`.
* `TauCeti.lintegral_Ici_ofReal_inv_pow_succ`: the same value for the Lebesgue integral
  `∫⁻ x in Ici c, ofReal (x ^ (k + 1))⁻¹`, for `k ≠ 0` and `0 < c`.
* `TauCeti.integral_Ioi_norm_le_of_le_inv_one_add_pow`: if `‖f u‖ ≤ D * ((1 + u) ^ (k + 2))⁻¹`
  for almost every `u > R`, with `-1 < R`, then
  `∫ u in Ioi R, ‖f u‖ ≤ D / ((k + 1) * (1 + R) ^ (k + 1))`.
* `TauCeti.integral_Ioi_norm_le_div_one_add_pow`: for `0 ≤ R`, the coarsened corollary
  `∫ u in Ioi R, ‖f u‖ ≤ (D / (k + 1)) / (1 + R) ^ k` losing one power of `1 + R`.
* `TauCeti.integrableOn_Ioi_sum_inv_pow_add_two_smul_iff` and
  `TauCeti.integral_Ioi_sum_inv_pow_add_two_smul`: a finite sum `∑_{m ∈ s} x^-(m+2) b m` with
  vector coefficients is integrable on `(c, ∞)` iff `0 < c` or all coefficients on `s` vanish,
  and integrates term by term for `0 ≤ c`.
* `TauCeti.integral_Ioi_inv_sq` and `TauCeti.integral_Ioc_inv_sq`: the case `k = 1`,
  `∫_c^∞ dx / x ^ 2 = 1 / c` (for `0 ≤ c`),
  and its windowed form `∫_a^b dx / x ^ 2 = 1 / a - 1 / b` when `a ≤ b` and `0 ∉ [a, b]`.
* `TauCeti.integrableOn_rpow_mul_sqrt_div_sub_one_iff`: `w ↦ w ^ a √(w / (w - 1))` is integrable
  on `(1, ∞)` iff `a < -1`.
* `TauCeti.lintegral_Iic_ofReal_exp_mul`, `TauCeti.lintegral_Ioi_ofReal_exp_mul`,
  `TauCeti.lintegral_Ioi_ofReal_exp_neg_mul`: `∫⁻ s in Iic c, ofReal (exp (a s)) =
  ofReal (exp (a c) / a)` for `0 < a`, `∫⁻ s in Ioi c, ofReal (exp (a s)) =
  ofReal (-exp (a c) / a)` for `a < 0`, and `∫⁻ s in Ioi 0, ofReal (exp (-a s)) = ofReal a⁻¹`
  for `0 < a`.
* `TauCeti.lintegral_Ioi_ofReal_mul_exp_neg_mul`: the exponential density has tails
  `∫⁻ s in Ioi c, ofReal (a * exp (-(a * s))) = ofReal (exp (-(a * c)))` for `0 < a`.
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
* `TauCeti.integrable_inv_ofReal_sq_add_sq` proves integrability of `(x ^ 2 + a ^ 2)⁻¹` on
  `ℝ` for complex `a` with `re a ≠ 0`.
* `TauCeti.one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq` and
  `TauCeti.integrable_one_div_sqrt_mul_sqrt_iff`: the inverse product of two quadratic square
  roots is dominated by a Cauchy integrand at `min |a| |b|`, and it is integrable on `ℝ` iff
  `a ≠ 0 ∧ b ≠ 0`.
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

/-- Divergence of `∫⁻ t in Ici b, ENNReal.ofReal t⁻¹` for any real `b`. -/
@[simp]
theorem lintegral_Ici_ofReal_inv_eq_top (b : ℝ) :
    ∫⁻ t in Ici b, ENNReal.ofReal t⁻¹ = ⊤ := by
  set c : ℝ := max b 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right b 1)
  have htop : ∫⁻ t in Ici c, ENNReal.ofReal t⁻¹ = ⊤ := by
    by_contra hne
    have hnonneg : ∀ᵐ t ∂volume.restrict (Ici c), 0 ≤ t⁻¹ :=
      ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ inv_nonneg.2 (hc.le.trans ht)
    exact not_integrableOn_Ici_inv
      ((lintegral_ofReal_ne_top_iff_integrable measurable_inv.aestronglyMeasurable hnonneg).1 hne)
  exact top_unique (htop ▸ lintegral_mono_set (Ici_subset_Ici.2 (le_max_left b 1)))

/-- Divergence of `∫⁻ t in Ioi b, ENNReal.ofReal t⁻¹` for any real `b`. -/
@[simp]
theorem lintegral_Ioi_ofReal_inv_eq_top (b : ℝ) :
    ∫⁻ t in Ioi b, ENNReal.ofReal t⁻¹ = ⊤ :=
  (setLIntegral_congr Ioi_ae_eq_Ici).trans (lintegral_Ici_ofReal_inv_eq_top b)

/-- Divergence of `∫⁻ t in Ici b, ENNReal.ofReal (a * t⁻¹)` for `a > 0` and any real `b`. -/
theorem lintegral_Ici_ofReal_mul_inv_eq_top {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫⁻ t in Ici b, ENNReal.ofReal (a * t⁻¹) = ⊤ := by
  simp_rw [ENNReal.ofReal_mul ha.le, lintegral_const_mul _ measurable_inv.ennreal_ofReal,
    lintegral_Ici_ofReal_inv_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne']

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

/-- **The improper integral of a natural inverse power**: `∫_c^∞ dx / x^(k+1) = 1 / (k c^k)` for
every `k : ℕ` and `0 ≤ c`. At `k = 0` or `c = 0` the integrand is not integrable and both sides
vanish. -/
theorem integral_Ioi_inv_pow_succ (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioi c, (x ^ (k + 1))⁻¹ = (k * c ^ k)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [integral_undef (mt integrableOn_Ioi_inv_pow_iff.1 (by simp))]
    simp
  rcases hc.eq_or_lt with rfl | hc
  · rw [integral_undef (mt integrableOn_Ioi_inv_pow_iff.1 (by simp))]
    simp [zero_pow hk.ne']
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := integral_Ioi_rpow_of_lt (a := -(k + 1 : ℝ)) (by linarith) hc
  rw [show -(k + 1 : ℝ) + 1 = -(k : ℝ) by ring, Real.rpow_neg_natCast_eq_inv_pow,
    ← Nat.cast_add_one, funext fun x ↦ Real.rpow_neg_natCast_eq_inv_pow x (k + 1)] at h
  rw [h]
  field_simp

/-- If `‖f u‖ ≤ D * ((1 + u) ^ (k + 2))⁻¹` for almost every `u > R`, with `-1 < R`, then
`∫ u in Ioi R, ‖f u‖ ≤ D / ((k + 1) * (1 + R) ^ (k + 1))`. No integrability assumption on `f` is
needed, since the Bochner integral vanishes when `‖f‖` is not integrable on `(R, ∞)`. -/
theorem integral_Ioi_norm_le_of_le_inv_one_add_pow {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {R D : ℝ} (k : ℕ) (hR : -1 < R)
    (hbound : ∀ᵐ u ∂volume.restrict (Ioi R), ‖f u‖ ≤ D * ((1 + u) ^ (k + 2))⁻¹) :
    ∫ u in Ioi R, ‖f u‖ ≤ D / (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1)) := by
  have hint : IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ (k + 2))⁻¹) (Ioi R) := by
    have h := (integrableOn_Ioi_inv_pow_iff (n := k + 2) (c := R + 1)).2
      ⟨by omega, by linarith⟩
    rw [← integrableOn_Ioi_comp_add_right_iff] at h
    exact h.congr_fun (fun u _ ↦ by dsimp only; rw [add_comm u 1]) measurableSet_Ioi
  have hval : ∫ u in Ioi R, ((1 + u) ^ (k + 2))⁻¹ =
      (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1))⁻¹ := by
    calc ∫ u in Ioi R, ((1 + u) ^ (k + 2))⁻¹
        = ∫ u in Ioi R, ((u + 1) ^ (k + 2))⁻¹ :=
          setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [add_comm]
      _ = ∫ u in Ioi (R + 1), (u ^ (k + 2))⁻¹ :=
          integral_comp_add_right_Ioi (fun u : ℝ ↦ (u ^ (k + 2))⁻¹) R 1
      _ = (((k + 1 : ℕ) : ℝ) * (R + 1) ^ (k + 1))⁻¹ :=
          integral_Ioi_inv_pow_succ (k + 1) (by linarith)
      _ = (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1))⁻¹ := by rw [add_comm R 1]
  calc ∫ u in Ioi R, ‖f u‖
      ≤ ∫ u in Ioi R, D * ((1 + u) ^ (k + 2))⁻¹ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hint.const_mul D) hbound
    _ = D * (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1))⁻¹ := by rw [integral_const_mul, hval]
    _ = D / (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1)) := by rw [div_eq_mul_inv]

/-- If `‖f u‖ ≤ D * ((1 + u) ^ (k + 2))⁻¹` for almost every `u > R` with `0 ≤ R`, then
`∫ u in Ioi R, ‖f u‖ ≤ (D / (k + 1)) / (1 + R) ^ k`, losing one power of `1 + R` compared to
`TauCeti.integral_Ioi_norm_le_of_le_inv_one_add_pow`. -/
theorem integral_Ioi_norm_le_div_one_add_pow {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {R D : ℝ} (k : ℕ) (hR : 0 ≤ R)
    (hbound : ∀ᵐ u ∂volume.restrict (Ioi R), ‖f u‖ ≤ D * ((1 + u) ^ (k + 2))⁻¹) :
    ∫ u in Ioi R, ‖f u‖ ≤ (D / ((k + 1 : ℕ) : ℝ)) / (1 + R) ^ k := by
  have hD0 : 0 ≤ D := by
    have : (ae (volume.restrict (Ioi R))).NeBot := ae_restrict_neBot.mpr (by simp)
    obtain ⟨u, hle, hu⟩ := (hbound.and (ae_restrict_mem measurableSet_Ioi)).exists
    have hu0 : 0 < (1 + u) ^ (k + 2) := by
      have : 0 < 1 + u := by linarith [mem_Ioi.1 hu]
      positivity
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle) (inv_pos.2 hu0)
  refine (integral_Ioi_norm_le_of_le_inv_one_add_pow k (by linarith) hbound).trans ?_
  rw [pow_succ, ← mul_assoc, div_mul_eq_div_div, div_mul_eq_div_div]
  exact div_le_self (by positivity) (by linarith)

/-- **The integral of a natural inverse power over a bounded interval**:
`k ∫_c^d dx / x^(k+1) = 1 / c^k - 1 / d^k` for every `k : ℕ`, when `0` is not between `c` and `d`.
At `k = 0` both sides vanish. -/
theorem mul_integral_inv_pow_succ (k : ℕ) {c d : ℝ} (h0 : (0 : ℝ) ∉ uIcc c d) :
    k * ∫ x in c..d, (x ^ (k + 1))⁻¹ = (c ^ k)⁻¹ - (d ^ k)⁻¹ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := integral_zpow (a := c) (b := d) (n := -(k + 1 : ℤ)) (Or.inr ⟨by lia, h0⟩)
  rw [show -(k + 1 : ℤ) + 1 = -(k : ℤ) by ring,
    show ((-(k + 1 : ℤ) : ℤ) : ℝ) + 1 = -(k : ℝ) by push_cast; ring] at h
  simp only [← Nat.cast_add_one, zpow_neg, zpow_natCast] at h
  rw [h, div_neg, mul_neg, mul_div_cancel₀ _ hk', neg_sub]

/-- **The improper integral of a natural inverse power**, as a Lebesgue integral:
`∫_c^∞ dx / x^(k+1) = 1 / (k c^k)` for `k ≠ 0` and `0 < c`. -/
theorem lintegral_Ici_ofReal_inv_pow_succ {k : ℕ} (hk : k ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Ici c, ENNReal.ofReal (x ^ (k + 1))⁻¹ = ENNReal.ofReal (k * c ^ k)⁻¹ := by
  rw [← integral_Ioi_inv_pow_succ k hc.le, ← setLIntegral_congr Ioi_ae_eq_Ici,
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_inv_pow_iff.2 ⟨by lia, hc⟩)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        inv_nonneg.2 (pow_nonneg (hc.trans hx).le _))]

-- Clearing the largest denominator gives a polynomial with constant coefficient `b M`.
private theorem tendsto_smul_sum_inv_pow_add_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : ℕ → E) {t : Finset ℕ} (M : ℕ) (hM : M ∈ t)
    (hle : ∀ m ∈ t, m ≤ M) :
    Tendsto (fun x : ℝ ↦ x ^ (M + 2) • ∑ m ∈ t, (x ^ (m + 2))⁻¹ • b m)
      (𝓝[>] 0) (𝓝 (b M)) := by
  let p := fun x : ℝ ↦ ∑ m ∈ t, x ^ (M - m) • b m
  have hp : Continuous p := by unfold p; fun_prop
  have hp0 : p 0 = b M := by
    unfold p
    rw [Finset.sum_eq_single_of_mem M hM]
    · simp
    · intro m hm hne
      rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (hle m hm) hne)), zero_smul]
  rw [← hp0]
  refine hp.continuousAt.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [smul_smul, ← pow_sub₀ x hx.ne' (Nat.add_le_add_right (hle m hm) 2),
    Nat.add_sub_add_right]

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
    -- Discard zero coefficients and use the pole of highest order, at index M.
    let t := s.filter fun m ↦ b m ≠ 0
    have ht : t.Nonempty := ⟨m₀, Finset.mem_filter.2 ⟨hm₀, hbm₀⟩⟩
    obtain ⟨M, hM, hle⟩ := t.exists_max_image id ht
    have hbM := (Finset.mem_filter.mp hM).2
    -- The rescaled norm tends to a positive limit, so stays above half of it near zero.
    have hlim := tendsto_smul_sum_inv_pow_add_two b M hM hle
    obtain ⟨δ, hδ, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hlim.norm.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hbM)))
    have hsum (x : ℝ) : ∑ m ∈ t, (x ^ (m + 2))⁻¹ • b m =
        ∑ m ∈ s, (x ^ (m + 2))⁻¹ • b m :=
      Finset.sum_filter_of_ne fun m _ hne hzero ↦ hne (by simp [hzero])
    -- The lower bound on the rescaled norm forces divergence like x^(-(M+2)).
    have hexp : -((M + 2 : ℕ) : ℝ) ≤ -1 := by push_cast; linarith
    refine not_integrableOn_Ioo_of_rpow_le_mul (C := (‖b M‖ / 2)⁻¹) hexp hδ ?_
      (hint.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hc0))).norm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hb : ‖b M‖ / 2 < ‖x ^ (M + 2) • ∑ m ∈ t, (x ^ (m + 2))⁻¹ • b m‖ := hbound hx
    rw [hsum, norm_smul, Real.norm_of_nonneg (pow_nonneg hx.1.le _)] at hb
    rw [Real.rpow_neg_natCast_eq_inv_pow]
    apply (le_inv_mul_iff₀ (half_pos (norm_pos_iff.mpr hbM))).mpr
    rw [mul_comm (‖b M‖ / 2)]
    exact (inv_mul_le_iff₀ (pow_pos hx.1 _)).mpr hb.le
  · rintro (hc | h0)
    · exact integrable_finsetSum _ fun m _ ↦
        (integrableOn_Ioi_inv_pow_iff.2 ⟨Nat.le_add_left 2 m, hc⟩).smul_const _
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
      (integrableOn_Ioi_inv_pow_iff.2 ⟨Nat.le_add_left 2 m, hc⟩).smul_const _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_smul_const]
    have h := integral_Ioi_inv_pow_succ (m + 1) hc.le
    push_cast at h
    rw [h]

/-- **The improper integral of `1 / x ^ 2`**: `∫_c^∞ dx / x ^ 2 = 1 / c` for `0 ≤ c`, the case
`k = 1` of `TauCeti.integral_Ioi_inv_pow_succ`. At `c = 0` both sides are `0`, the integrand
not being integrable near `0`. -/
theorem integral_Ioi_inv_sq {c : ℝ} (hc : 0 ≤ c) : ∫ x in Ioi c, (x ^ 2)⁻¹ = c⁻¹ := by
  simpa using integral_Ioi_inv_pow_succ 1 hc

/-- `∫_a^b dx / x ^ 2 = 1 / a - 1 / b` over `(a, b]` when `a ≤ b` and `0 ∉ [a, b]`. -/
theorem integral_Ioc_inv_sq {a b : ℝ} (hab : a ≤ b) (h0 : (0 : ℝ) ∉ Icc a b) :
    ∫ x in Ioc a b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  rw [← intervalIntegral.integral_of_le hab]
  simpa using mul_integral_inv_pow_succ 1 (by rwa [uIcc_of_le hab])

/-- The function `w ↦ w ^ a √(w / (w - 1))` is integrable on `(1, ∞)` if and only if `a < -1`:
translation by one gives the second Euler beta integrand with parameters `1 / 2` and `-a - 1`. -/
theorem integrableOn_rpow_mul_sqrt_div_sub_one_iff {a : ℝ} :
    IntegrableOn (fun w : ℝ ↦ w ^ a * √(w / (w - 1))) (Ioi 1) ↔ a < -1 := by
  have hshift := integrableOn_Ioi_comp_add_right_iff
    (f := fun w : ℝ ↦ w ^ a * √(w / (w - 1))) (a := 0) (c := 1)
  rw [zero_add] at hshift
  -- In the shifted variable the square roots contribute the half powers of the beta kernel.
  have hbeta : EqOn (fun x : ℝ ↦ (x + 1) ^ a * √((x + 1) / (x + 1 - 1)))
      (fun x ↦ x ^ (1 / 2 - 1 : ℝ) * (1 + x) ^ (-(1 / 2 + (-a - 1)))) (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    have hhalf : x ^ (1 / 2 - 1 : ℝ) = (√x)⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
    have hexp : -(1 / 2 + (-a - 1)) = a + 1 / 2 := by ring
    calc
      _ = (x + 1) ^ a * (√(x + 1) / √x) := by rw [add_sub_cancel_right, Real.sqrt_div' _ hx.le]
      _ = (√x)⁻¹ * (x + 1) ^ (a + 1 / 2) := by
        rw [Real.rpow_add (by positivity : 0 < x + 1), ← Real.sqrt_eq_rpow]
        ring
      _ = _ := by rw [hhalf, hexp, add_comm 1 x]
  have hcrit := integrableOn_rpow_mul_one_add_rpow_iff
    (a := 1 / 2) (b := -a - 1) (by norm_num)
  exact hshift.symm.trans ((integrableOn_congr_fun hbeta measurableSet_Ioi).trans
    (hcrit.trans (by rw [sub_pos, ← neg_lt_neg_iff, neg_neg])))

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

/-- `∫_c^∞ a e^{-a s} ds = e^{-a c}` for `0 < a`, as a Lebesgue integral: the exponential density
gives the half-line `(c, ∞)` the mass `e^{-a c}`. -/
theorem lintegral_Ioi_ofReal_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫⁻ s in Ioi c, ENNReal.ofReal (a * Real.exp (-(a * s))) =
      ENNReal.ofReal (Real.exp (-(a * c))) := by
  simp_rw [ENNReal.ofReal_mul ha.le, ← neg_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioi_ofReal_exp_mul (neg_neg_of_pos ha), ← ENNReal.ofReal_mul ha.le]
  congr 1
  field_simp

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
    refine not_integrableOn_Ioo_of_rpow_le_mul (C := Real.exp 1) le_rfl one_pos ?_
      (h.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
    rw [Real.rpow_neg_one, mul_div_assoc',
      ← Real.exp_add, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_exp (by linarith)) ht0.le
  · simpa [Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using
      integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (a := 1) (s := -1) ha (Or.inl one_pos)

/-- `u ↦ exp u / u` is integrable on `(-∞, y]` if and only if `y < 0`. -/
theorem integrableOn_exp_div_Iic_iff {y : ℝ} :
    IntegrableOn (fun u : ℝ ↦ Real.exp u / u) (Iic y) ↔ y < 0 := by
  rw [integrableOn_Iic_iff_integrableOn_Iio, ← neg_pos, ← integrableOn_exp_neg_div_Ioi_iff]
  constructor <;> intro h <;>
    simpa only [Set.neg_Iio, Set.neg_Ioi, neg_neg, div_neg, integrableOn_fun_neg_iff] using
      h.comp_neg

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
      refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := max c (Real.exp 1)) ha <|
        (h.mono_set (Ioi_subset_Ioi (le_max_left c _))).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htE : Real.exp 1 < t := (le_max_right c _).trans_lt ht
      have hlog : 1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 1) htE.le
      have ht0 := (Real.exp_pos 1).trans htE
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      exact le_mul_of_one_le_right (Real.rpow_nonneg ht0.le _) hlog
    have hc : 0 < c := by
      by_contra! hc
      refine not_integrableOn_Ioo_of_rpow_le_mul (C := 1) ha.le (Real.exp_pos (-1)) ?_
        (h.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hc))).norm
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, htE⟩
      have hlog : Real.log t ≤ -1 := by simpa using Real.log_le_log ht0 htE.le
      rw [one_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.norm_eq_abs]
      exact le_mul_of_one_le_right (Real.rpow_nonneg ht0.le _)
        (by linarith [neg_le_abs (Real.log t)])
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
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, neg_neg, mul_comm (Real.log t)]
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
  · simpa only [Real.rpow_neg_one] using integrable_sq_add_sq_rpow (s := 1) hc (by norm_num)

/-- The inverse quadratic `x ↦ (x ^ 2 + a ^ 2)⁻¹` with a complex parameter `a` off the imaginary
axis is integrable on `ℝ`. -/
theorem integrable_inv_ofReal_sq_add_sq {a : ℂ} (ha : a.re ≠ 0) :
    Integrable (fun x : ℝ ↦ ((x : ℂ) ^ 2 + a ^ 2)⁻¹) := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun h ↦ ha (by rw [h, Complex.zero_re])
  refine ((integrable_inv_sq_add_sq_iff.2 ha0.ne').const_mul (‖a‖ / |a.re|)).mono'
    (by fun_prop) (.of_forall fun x ↦ ?_)
  have hpos : 0 < |a.re| * (x ^ 2 + ‖a‖ ^ 2) := by positivity
  have heq : ‖a‖ / |a.re| * (x ^ 2 + ‖a‖ ^ 2)⁻¹ * ‖(x : ℂ) ^ 2 + a ^ 2‖ =
      ‖a‖ * ‖(x : ℂ) ^ 2 + a ^ 2‖ / (|a.re| * (x ^ 2 + ‖a‖ ^ 2)) := by
    field_simp
  rw [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.2 (ofReal_sq_add_sq_ne_zero ha x)), heq,
    one_le_div hpos]
  exact a.abs_re_mul_sq_add_norm_sq_le x

/-- The inverse product of two quadratic square roots is bounded by the Cauchy integrand
at the smaller of the two absolute radii. -/
theorem one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq (a b t : ℝ) :
    1 / (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2)) ≤
      ((min |a| |b|) ^ 2 + t ^ 2)⁻¹ := by
  rw [min_pow_of_nonneg (abs_nonneg a) (abs_nonneg b), sq_abs, sq_abs, ← min_add_add_right,
    one_div]
  generalize hx : a ^ 2 + t ^ 2 = x
  generalize hy : b ^ 2 + t ^ 2 = y
  have hx0 : 0 ≤ x := hx ▸ by positivity
  have hy0 : 0 ≤ y := hy ▸ by positivity
  rcases hx0.eq_or_lt with rfl | hx'
  · simp [min_eq_left hy0]
  rcases hy0.eq_or_lt with rfl | hy'
  · simp [min_eq_right hx0]
  apply inv_anti₀ (lt_min hx' hy')
  calc min x y = √(min x y) * √(min x y) := (Real.mul_self_sqrt (le_min hx0 hy0)).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (min_le_left _ _))
      (Real.sqrt_le_sqrt (min_le_right _ _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The inverse product of `√(a² + t²)` and `√(b² + t²)` is integrable on the whole real line
if and only if both `a` and `b` are nonzero. -/
theorem integrable_one_div_sqrt_mul_sqrt_iff {a b : ℝ} :
    Integrable (fun t : ℝ ↦ 1 /
      (Real.sqrt (a ^ 2 + t ^ 2) * Real.sqrt (b ^ 2 + t ^ 2))) ↔ a ≠ 0 ∧ b ≠ 0 := by
  have hnot (c : ℝ) : ¬ Integrable (fun t : ℝ ↦
      1 / (Real.sqrt (0 ^ 2 + t ^ 2) * Real.sqrt (c ^ 2 + t ^ 2))) := by
    intro h
    refine not_integrableOn_Ioo_of_rpow_le_mul (C := Real.sqrt (c ^ 2 + 1)) le_rfl one_pos
      ?_ h.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
    rw [Real.rpow_neg_one, zero_pow two_ne_zero,
      zero_add, Real.sqrt_sq ht0.le, mul_one_div, inv_eq_one_div]
    have hsq : Real.sqrt (c ^ 2 + t ^ 2) ≤ Real.sqrt (c ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_div_iff₀ ht0 (mul_pos ht0 (Real.sqrt_pos.2 (by positivity)))]
    nlinarith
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
    exact one_div_sqrt_mul_sqrt_le_inv_min_sq_add_sq a b t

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
      div_eq_mul_inv, mul_comm (sin x ^ 2), ← Real.rpow_neg_one]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
      (by rw [← sq_abs]; nlinarith [abs_sin_le_one x, abs_nonneg (sin x)])
      (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
  · by_contra! hge
    refine not_integrableOn_Ioo_of_rpow_le_mul (C := 2) le_rfl one_pos ?_
      (h.mono_set Ioo_subset_Ioi_self).norm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x ⟨hx0, hx1⟩
    have hsin : x / 2 ≤ sin x := by
      linarith [sin_ge_sub_cube hx0.le,
        pow_le_of_le_one hx0.le hx1.le (Nat.succ_ne_zero 2)]
    calc x ^ (-1 : ℝ) ≤ x ^ (-alpha) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith)
      _ = 2 * (x ^ (-(alpha + 1)) * (x / 2)) := by
        rw [show -alpha = -(alpha + 1) + 1 by ring, Real.rpow_add_one hx0.ne']; ring
      _ ≤ 2 * ‖x ^ (-(alpha + 1)) * sin x‖ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx0.le _)).trans (le_abs_self _))
        zero_le_two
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

/-- Let `a > 0`, `ε > 0`, and let `f` be locally integrable on `[a, ∞)`. If `‖f t‖ ≤ c` for
almost every `t > T`, then `t ^ (-ε - 1) • f t` is integrable on `(a, ∞)` and its integral has
norm at most `a ^ (-ε - 1) * ∫ t in Ioc a T, ‖f t‖ + c * (a ^ (-ε) / ε)`. -/
theorem integrableOn_and_norm_integral_rpow_smul_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {a ε c T : ℝ} (ha : 0 < a) (hε : 0 < ε) (hf : LocallyIntegrableOn f (Ici a))
    (hc : ∀ᵐ t ∂volume.restrict (Ioi T), ‖f t‖ ≤ c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1) • f t) (Ioi a) ∧
      ‖∫ t in Ioi a, t ^ (-ε - 1) • f t‖ ≤
        a ^ (-ε - 1) * (∫ t in Ioc a T, ‖f t‖) + c * (a ^ (-ε) / ε) := by
  have hc0 : 0 ≤ c := by
    have : (ae (volume.restrict (Ioi T))).NeBot := ae_restrict_neBot.mpr (by simp)
    obtain ⟨t, ht⟩ := hc.exists
    exact (norm_nonneg (f t)).trans ht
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
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi a), ‖t ^ (-ε - 1) • f t‖ ≤ b t := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hc ⊢
    filter_upwards [hc] with t htc
    intro (ht : a < t)
    have hw0 : 0 ≤ t ^ (-ε - 1) := Real.rpow_nonneg (ha.trans ht).le _
    have hwa : t ^ (-ε - 1) ≤ a ^ (-ε - 1) :=
      Real.rpow_le_rpow_of_nonpos ha ht.le (by linarith)
    rw [norm_smul, Real.norm_of_nonneg hw0]
    by_cases htT : t ≤ T
    · have hmem : t ∈ Ioc a T := ⟨ht, htT⟩
      simp only [b, indicator_of_mem hmem]
      exact (mul_le_mul_of_nonneg_right hwa (norm_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg hc0 hw0))
    · have hmem : t ∉ Ioc a T := fun h ↦ htT h.2
      simp only [b, indicator_of_notMem hmem, mul_zero, zero_add, mul_comm c]
      exact mul_le_mul_of_nonneg_left (htc (not_le.mp htT)) hw0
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
  exact ⟨hb.mono' hmeas hbound, hb_eq ▸ norm_integral_le_of_norm_le hb hbound⟩

-- Splitting off the limiting value leaves the mass of the weight times that value.
private theorem smul_integral_rpow_smul_sub_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {L : E} {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) (hint : IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1) • (g t - L)) (Ioi a)) :
    (ε • ∫ t in Ioi a, t ^ (-ε - 1) • g t) - a ^ (-ε) • L =
      ε • ∫ t in Ioi a, t ^ (-ε - 1) • (g t - L) := by
  have hw : IntegrableOn (fun t : ℝ ↦ t ^ (-ε - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  have hdecomp : (fun t : ℝ ↦ t ^ (-ε - 1) • g t) =
      fun t ↦ t ^ (-ε - 1) • (g t - L) + t ^ (-ε - 1) • L := by
    ext t
    rw [← smul_add, sub_add_cancel]
  rw [hdecomp, integral_add hint (hw.smul_const L), integral_smul_const, smul_add, smul_smul]
  rw [integral_Ioi_rpow_of_lt (by linarith) ha, sub_add_cancel, neg_div_neg_eq,
    mul_div_cancel₀ _ hε.ne', add_sub_cancel_right]

/-- **An Abelian limit for the weights `ε t ^ (-ε - 1)`.** If `a > 0`, `g` is locally integrable on
`[a, ∞)` and `g t → L` as `t → ∞`, then `ε ∫_a^∞ t ^ (-ε - 1) g t → L` as `ε → 0⁺`. -/
theorem tendsto_smul_integral_Ioi_rpow_smul_nhdsGT_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {L : E} {a : ℝ} (ha : 0 < a)
    (hg : LocallyIntegrableOn g (Ici a)) (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun ε : ℝ ↦ ε • ∫ t in Ioi a, t ^ (-ε - 1) • g t) (𝓝[>] 0) (𝓝 L) := by
  have hgL : LocallyIntegrableOn (fun t ↦ g t - L) (Ici a) := hg.sub (locallyIntegrableOn_const L)
  -- The mass of the weights tends to one as ε tends to zero from the right.
  have hL : Tendsto (fun ε : ℝ ↦ a ^ (-ε) • L) (𝓝[>] 0) (𝓝 L) := by
    have hpow : Tendsto (fun ε : ℝ ↦ a ^ (-ε)) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ a ^ (-ε)) 0 :=
        continuousAt_const.rpow continuousAt_neg (Or.inl ha.ne')
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hpow.smul_const L
  have hsub : Tendsto (fun ε : ℝ ↦ (ε • ∫ t in Ioi a, t ^ (-ε - 1) • g t) - a ^ (-ε) • L)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    -- Beyond T the error has norm at most δ / 2. The fixed initial interval contributes
    -- at most ε times a bounded factor, so only the tail bound survives in the limit.
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hlim.eventually (Metric.closedBall_mem_nhds L (half_pos hδ)))
    have htail : ∀ᵐ t ∂volume.restrict (Ioi T), ‖g t - L‖ ≤ δ / 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
      simpa [dist_eq_norm] using hT t ht.le
    set K := ∫ t in Ioc a T, ‖g t - L‖
    have hcont : ContinuousAt (fun ε : ℝ ↦ ε * a ^ (-ε - 1) * K + δ / 2 * a ^ (-ε)) 0 :=
      ((continuousAt_id.mul (continuousAt_const.rpow (continuousAt_neg.sub continuousAt_const)
        (Or.inl ha.ne'))).mul continuousAt_const).add
        (continuousAt_const.mul (continuousAt_const.rpow continuousAt_neg (Or.inl ha.ne')))
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * a ^ (-ε - 1) * K + δ / 2 * a ^ (-ε) < δ :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using half_pos hδ)
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε_lt (hε : 0 < ε)
    obtain ⟨hint, hnorm⟩ := integrableOn_and_norm_integral_rpow_smul_le ha hε hgL htail
    rw [smul_integral_rpow_smul_sub_const ha hε hint, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hε.le]
    calc ε * ‖∫ t in Ioi a, t ^ (-ε - 1) • (g t - L)‖
        ≤ ε * (a ^ (-ε - 1) * K + δ / 2 * (a ^ (-ε) / ε)) := mul_le_mul_of_nonneg_left hnorm hε.le
      _ = ε * a ^ (-ε - 1) * K + δ / 2 * a ^ (-ε) := by field_simp
      _ < δ := hε_lt
  simpa only [sub_add_cancel, zero_add] using hsub.add hL

end TauCeti
