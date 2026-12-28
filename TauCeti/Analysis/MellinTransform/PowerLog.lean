/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Mellin integrals of powers and logarithms

On `(1, ∞)`, the integral of `y ^ p * (log y) ^ k` converges absolutely exactly when
`Re p < -1`, and is `k! / (-(p + 1)) ^ (k + 1)`. With `y = exp u` the integrand,
including the Jacobian, becomes an exponentially damped monomial. The affine-logarithm
case evaluates the elementary terms in smoothed prime sums: `y * (c - log y)` at a pole at
one and `a + b * log y` for the contribution at zero. For a power alone, `hasMellin_cpow_Ioi` is
the statement as a Mellin transform.

On `(0, 1]` the substitution `y ↦ y⁻¹` turns the same integral, for `-1 < Re p`, into
`(-1) ^ k * k! / (p + 1) ^ (k + 1)`. For every `p ≠ -1`, the integral over `[ε, 1]` differs from
this closed form by at most
`ε ^ (Re p + 1) * k! * (1 + |log ε|) ^ k * max 1 ‖p + 1‖⁻¹ ^ k / ‖p + 1‖`, by integration by
parts in `k`; the bound decays like `1 / ‖p + 1‖` as `‖p + 1‖ → ∞`. When `-1 < Re p` the closed
form is the integral over `(0, 1]`, so this bounds the effect of the truncation.

The main-term application occurs in Levent Alpöge's `Deduction.mellin_Gchi_modOne`
(<https://github.com/leanprover-community/riemann-hypothesis>). Here the evaluation uses the
one-sided Laplace transform of a monomial, for arbitrary complex power and natural log degree.
-/

public section

open MeasureTheory Set TauCeti

namespace Complex

private theorem powerLog_exp_pullback (p : ℂ) (k : ℕ) (u : ℝ) :
    Real.exp u • (((Real.exp u : ℝ) : ℂ) ^ p * (Real.log (Real.exp u) : ℂ) ^ k) =
      Complex.exp ((p + 1) * u) * (u : ℂ) ^ k := by
  rw [Real.log_exp, Complex.real_smul, ofReal_exp_cpow, Complex.ofReal_exp,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The upper-tail logarithmic moment of a complex power is absolutely convergent exactly when
its power has real part strictly below `-1`. -/
@[simp]
theorem integrableOn_cpow_mul_log_pow_Ioi_one_iff (p : ℂ) (k : ℕ) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ p * (Real.log y : ℂ) ^ k) (Ioi 1) ↔
      p.re < -1 := by
  conv_lhs => rw [← Real.exp_zero, ← integrableOn_comp_exp_Ioi]
  simp only [powerLog_exp_pullback]
  constructor
  · intro hi
    -- For `u > 1`, the power of `u` cannot improve integrability of the exponential.
    have hnorm := (hi.mono_set (Ioi_subset_Ioi zero_le_one)).norm
    have hdecay : IntegrableOn (fun u : ℝ ↦ Real.exp ((p.re + 1) * u)) (Ioi 1) := by
      refine Integrable.mono' hnorm (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 1 ≤ u := le_of_lt (mem_Ioi.mp hu)
      rw [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans hu'), Real.norm_of_nonneg (Real.exp_pos _).le]
      simp only [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero,
        Complex.add_re, Complex.one_re]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hu')
    linarith [integrableOn_exp_mul_Ioi_iff.mp hdecay]
  · intro hp
    have hs : 0 < (-(p + 1)).re := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    simpa only [neg_neg, smul_eq_mul] using (hasLaplace_pow k hs).integrableOn

/-- For `Re p < -1`, the integral of `y ^ p * (log y) ^ k` over `(1, ∞)` is
`k! / (-(p + 1)) ^ (k + 1)`. -/
theorem integral_cpow_mul_log_pow_Ioi_one {p : ℂ} (hp : p.re < -1) (k : ℕ) :
    ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ p * (Real.log y : ℂ) ^ k =
      (k.factorial : ℂ) / (-(p + 1)) ^ (k + 1) := by
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
  simp only [powerLog_exp_pullback]
  have hs : 0 < (-(p + 1)).re := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  simpa only [neg_neg, smul_eq_mul] using (hasLaplace_pow k hs).integral_eq

private theorem cpow_mul_affine_log_eq (p a b : ℂ) (y : ℝ) :
    (y : ℂ) ^ p * (a + b * (Real.log y : ℂ)) =
      a * ((y : ℂ) ^ p * (Real.log y : ℂ) ^ 0) + b * ((y : ℂ) ^ p * (Real.log y : ℂ) ^ 1) := by
  simp only [pow_zero, pow_one, mul_one]
  ring

/-- An affine polynomial in `log y`, multiplied by a complex power with real part less than
`-1`, is integrable over `(1, ∞)`. -/
theorem integrableOn_cpow_mul_affine_log_Ioi_one (a b : ℂ) {p : ℂ} (hp : p.re < -1) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ p * (a + b * (Real.log y : ℂ))) (Ioi 1) := by
  have h0 := (integrableOn_cpow_mul_log_pow_Ioi_one_iff p 0).mpr hp
  have h1 := (integrableOn_cpow_mul_log_pow_Ioi_one_iff p 1).mpr hp
  exact ((h0.const_mul a).add (h1.const_mul b)).congr (.of_forall fun y ↦
    (cpow_mul_affine_log_eq p a b y).symm)

/-- The upper-tail integral of a complex power times `a + b * log y` is the sum of a simple
and a double reciprocal power at `p = -1`. -/
theorem integral_cpow_mul_affine_log_Ioi_one (a b : ℂ) {p : ℂ} (hp : p.re < -1) :
    ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ p * (a + b * (Real.log y : ℂ)) =
      a / (-(p + 1)) + b / (-(p + 1)) ^ 2 := by
  have h0 := (integrableOn_cpow_mul_log_pow_Ioi_one_iff p 0).mpr hp
  have h1 := (integrableOn_cpow_mul_log_pow_Ioi_one_iff p 1).mpr hp
  simp_rw [cpow_mul_affine_log_eq]
  rw [integral_add (h0.const_mul a) (h1.const_mul b), integral_const_mul, integral_const_mul,
    integral_cpow_mul_log_pow_Ioi_one hp 0, integral_cpow_mul_log_pow_Ioi_one hp 1]
  simp [div_eq_mul_inv]

/-- The Mellin transform of a power `t ^ a` restricted to `(1, ∞)`: for `Re s + Re a < 0` it
converges at `s`, with value `-1 / (s + a)`. The restriction to `(0, 1]` is Mathlib's
`hasMellin_cpow_Ioc`. -/
theorem _root_.hasMellin_cpow_Ioi (a : ℂ) {s : ℂ} (hs : s.re + a.re < 0) :
    HasMellin ((Ioi 1).indicator (fun t ↦ (t : ℂ) ^ a : ℝ → ℂ)) s (-1 / (s + a)) := by
  have hp : (s - 1 + a).re < -1 := by
    simp only [add_re, sub_re, one_re]
    linarith
  have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1 + a))
      (fun t ↦ (t : ℂ) ^ (s - 1) • (t : ℂ) ^ a) (Ioi 1) := fun t (ht : 1 < t) ↦
    cpow_add _ _ (ofReal_ne_zero.2 (one_pos.trans ht).ne')
  refine ⟨(mellinConvergent_indicator_Ioi_iff zero_le_one).2
    ((integrableOn_Ioi_cpow_of_lt hp one_pos).congr_fun heq measurableSet_Ioi), ?_⟩
  rw [mellin_indicator_Ioi _ zero_le_one, ← setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_cpow_of_lt hp one_pos, ofReal_one, one_cpow]
  congr 1
  ring

/-! ### Lower integrals over `(0, 1]` and `[ε, 1]` -/

private theorem cpow_mul_log_pow_comp_inv (p : ℂ) (k : ℕ) (y : ℝ) :
    (y : ℂ) ^ (-(p + 1) - 1) * (Real.log y⁻¹ : ℂ) ^ k =
      (-1) ^ k * ((y : ℂ) ^ (-p - 2) * (Real.log y : ℂ) ^ k) := by
  rw [Real.log_inv, ofReal_neg, neg_pow, show -(p + 1) - 1 = -p - 2 by ring]
  ring

/-- For `-1 < Re p`, `y ↦ y ^ p * (log y) ^ k` is integrable on `(0, 1]`. -/
theorem integrableOn_cpow_mul_log_pow_Ioc_zero_one {p : ℂ} (hp : -1 < p.re) (k : ℕ) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ p * (Real.log y : ℂ) ^ k) (Ioc 0 1) := by
  have h := (integrableOn_Ioc_cpow_smul_iff_integrableOn_Ioi_comp_inv
    (fun y : ℝ ↦ (Real.log y : ℂ) ^ k) (p + 1)).mpr <| by
      simp_rw [smul_eq_mul, cpow_mul_log_pow_comp_inv]
      refine ((integrableOn_cpow_mul_log_pow_Ioi_one_iff _ k).mpr ?_).const_mul _
      simp only [sub_re, neg_re, re_ofNat]
      linarith
  simpa only [add_sub_cancel_right, smul_eq_mul] using h

/-- For `-1 < Re p`, the integral of `y ^ p * (log y) ^ k` over `(0, 1]` is
`(-1) ^ k * k! / (p + 1) ^ (k + 1)`. -/
theorem integral_cpow_mul_log_pow_Ioc_zero_one {p : ℂ} (hp : -1 < p.re) (k : ℕ) :
    ∫ y in Ioc (0 : ℝ) 1, (y : ℂ) ^ p * (Real.log y : ℂ) ^ k =
      (-1) ^ k * k.factorial / (p + 1) ^ (k + 1) := by
  have h := integral_Ioc_cpow_smul_eq_integral_Ioi_comp_inv
    (fun y : ℝ ↦ (Real.log y : ℂ) ^ k) (p + 1)
  simp only [add_sub_cancel_right, smul_eq_mul, cpow_mul_log_pow_comp_inv] at h
  rw [h, integral_const_mul, integral_cpow_mul_log_pow_Ioi_one (by
    simp only [sub_re, neg_re, re_ofNat]; linarith) k, mul_div_assoc]
  congr 3
  ring

/-- On a set avoiding `0`, `y ↦ y ^ p * (log y) ^ k` is continuous. -/
theorem continuousOn_cpow_mul_log_pow (p : ℂ) (k : ℕ) {s : Set ℝ} (h : (0 : ℝ) ∉ s) :
    ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ p * (Real.log y : ℂ) ^ k) s := fun _ hy ↦
  ((continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_mem_of_not_mem hy h))).mul
    ((continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log (ne_of_mem_of_not_mem hy h))).pow k)).continuousWithinAt

/-- On an interval avoiding `0`, `y ↦ y ^ p * (log y) ^ k` is interval integrable. -/
theorem intervalIntegrable_cpow_mul_log_pow (p : ℂ) (k : ℕ) {a b : ℝ}
    (h : (0 : ℝ) ∉ uIcc a b) :
    IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ p * (Real.log y : ℂ) ^ k) volume a b :=
  (continuousOn_cpow_mul_log_pow p k h).intervalIntegrable

/-- Integration by parts on `[ε, 1]` lowers the power of the logarithm in
`∫ y in ε..1, y ^ p * (log y) ^ (k + 1)` by one, at the cost of the boundary term at `ε`. -/
theorem intervalIntegral_cpow_mul_log_pow_succ {p : ℂ} (hp : p ≠ -1) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) :
    ∫ y in ε..1, (y : ℂ) ^ p * (Real.log y : ℂ) ^ (k + 1) =
      -((ε : ℂ) ^ (p + 1) * (Real.log ε : ℂ) ^ (k + 1) / (p + 1)) -
        (k + 1) / (p + 1) * ∫ y in ε..1, (y : ℂ) ^ p * (Real.log y : ℂ) ^ k := by
  have hs : p + 1 ≠ 0 := by rwa [Ne, add_eq_zero_iff_eq_neg]
  have hne : (0 : ℝ) ∉ uIcc ε 1 := notMem_uIcc_of_lt hε one_pos
  have hu (y) (hy : y ∈ uIcc ε 1) : HasDerivAt (fun y : ℝ ↦ (Real.log y : ℂ) ^ (k + 1))
      ((k + 1 : ℕ) * (Real.log y : ℂ) ^ k * ((y : ℂ)⁻¹)) y := by
    have := ((Real.hasDerivAt_log (ne_of_mem_of_not_mem hy hne)).ofReal_comp).fun_pow (k + 1)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hv (y) (hy : y ∈ uIcc ε 1) : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (p + 1) / (p + 1))
      ((y : ℂ) ^ p) y := by
    have := (hasDerivAt_ofReal_cpow_const (ne_of_mem_of_not_mem hy hne) hs).div_const (p + 1)
    rwa [mul_div_cancel_left₀ _ hs, add_sub_cancel_right] at this
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ) ^ k) (uIcc ε 1) := by
    simpa using continuousOn_cpow_mul_log_pow 0 k hne
  have hinv : ContinuousOn (fun y : ℝ ↦ (y : ℂ)⁻¹) (uIcc ε 1) :=
    continuous_ofReal.continuousOn.inv₀ fun y hy ↦ ofReal_ne_zero.mpr (ne_of_mem_of_not_mem hy hne)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (((continuousOn_const.mul hlog).mul hinv).intervalIntegrable)
    (by simpa using intervalIntegrable_cpow_mul_log_pow p 0 hne)
  have hcongr : (∫ y in ε..1, (k + 1 : ℕ) * (Real.log y : ℂ) ^ k * ((y : ℂ)⁻¹) *
      ((y : ℂ) ^ (p + 1) / (p + 1))) =
      ∫ y in ε..1, (k + 1) / (p + 1) * ((y : ℂ) ^ p * (Real.log y : ℂ) ^ k) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_mem_of_not_mem hy hne)
    rw [cpow_add _ _ hy0, cpow_one]
    push_cast
    field_simp
  rw [hcongr, intervalIntegral.integral_const_mul] at hibp
  rw [show (fun y : ℝ ↦ (y : ℂ) ^ p * (Real.log y : ℂ) ^ (k + 1)) =
    fun y ↦ (Real.log y : ℂ) ^ (k + 1) * (y : ℂ) ^ p from funext fun y ↦ mul_comm _ _, hibp]
  simp only [Real.log_one, ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_sub]
  ring

/-- The arithmetic step of the induction in `Complex.norm_intervalIntegral_cpow_mul_log_pow_sub_le`:
`x ^ (k + 1) a + (k + 1) m (a k! (1 + x) ^ k m ^ k) ≤ a (k + 1)! (1 + x) ^ (k + 1) m ^ (k + 1)`
for `a, x ≥ 0` and `m ≥ 1`. -/
private theorem pow_succ_mul_add_le {a x m : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hm : 1 ≤ m) (k : ℕ) :
    x ^ (k + 1) * a + (k + 1) * m * (a * k.factorial * (1 + x) ^ k * m ^ k) ≤
      a * (k + 1).factorial * (1 + x) ^ (k + 1) * m ^ (k + 1) := by
  have h1 : (1 : ℝ) ≤ m ^ (k + 1) * (k + 1).factorial :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm)
      (mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have h2 : x ^ (k + 1) ≤ x * (1 + x) ^ k * (m ^ (k + 1) * (k + 1).factorial) :=
    calc x ^ (k + 1) = x * x ^ k * 1 := by ring
      _ ≤ x * (1 + x) ^ k * (m ^ (k + 1) * (k + 1).factorial) := by gcongr; linarith
  calc x ^ (k + 1) * a + (k + 1) * m * (a * k.factorial * (1 + x) ^ k * m ^ k) ≤
        x * (1 + x) ^ k * (m ^ (k + 1) * (k + 1).factorial) * a +
          (k + 1) * m * (a * k.factorial * (1 + x) ^ k * m ^ k) := by gcongr
    _ = a * (k + 1).factorial * (1 + x) ^ (k + 1) * m ^ (k + 1) := by
      push_cast [Nat.factorial_succ]
      ring

/-- For every `ε > 0` and every `p ≠ -1`, the integral of `y ^ p * (log y) ^ k` over `[ε, 1]`
differs from the closed form `(-1) ^ k * k! / (p + 1) ^ (k + 1)` by at most
`ε ^ (Re p + 1) * k! * (1 + |log ε|) ^ k * max 1 ‖p + 1‖⁻¹ ^ k / ‖p + 1‖`. When `-1 < Re p` the
closed form is the integral over `(0, 1]` (`Complex.integral_cpow_mul_log_pow_Ioc_zero_one`), so
this bounds the error of truncating that integral to `[ε, 1]`. -/
theorem norm_intervalIntegral_cpow_mul_log_pow_sub_le {p : ℂ} (hp : p ≠ -1) {ε : ℝ}
    (hε : 0 < ε) (k : ℕ) :
    ‖(∫ y in ε..1, (y : ℂ) ^ p * (Real.log y : ℂ) ^ k) -
        (-1) ^ k * k.factorial / (p + 1) ^ (k + 1)‖ ≤
      ε ^ (p.re + 1) * k.factorial * (1 + |Real.log ε|) ^ k * max 1 ‖p + 1‖⁻¹ ^ k /
        ‖p + 1‖ := by
  have hs : p + 1 ≠ 0 := by rwa [Ne, add_eq_zero_iff_eq_neg]
  have hnε : ‖(ε : ℂ) ^ (p + 1)‖ = ε ^ (p.re + 1) := by
    rw [norm_cpow_eq_rpow_re_of_pos hε, add_re, one_re]
  -- with `a = ε ^ (Re p + 1) / ‖p + 1‖`, the claim is `‖D k‖ ≤ a k! (1 + |log ε|) ^ k m ^ k`
  suffices h : ‖(∫ y in ε..1, (y : ℂ) ^ p * (Real.log y : ℂ) ^ k) -
      (-1) ^ k * k.factorial / (p + 1) ^ (k + 1)‖ ≤ ε ^ (p.re + 1) / ‖p + 1‖ * k.factorial *
        (1 + |Real.log ε|) ^ k * max 1 ‖p + 1‖⁻¹ ^ k by
    exact h.trans_eq (by ring)
  induction k with
  | zero =>
    have hne : (0 : ℝ) ∉ uIcc ε 1 := notMem_uIcc_of_lt hε one_pos
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [integral_cpow (Or.inr ⟨hp, hne⟩), ofReal_one, one_cpow, ← norm_neg, ← hnε, ← norm_div]
    exact le_of_eq (congrArg norm (by ring))
  | succ k ih =>
    have hck : ((-1) ^ (k + 1) * ((k + 1).factorial : ℂ) / (p + 1) ^ (k + 1 + 1)) =
        -((k + 1) / (p + 1) * ((-1) ^ k * k.factorial / (p + 1) ^ (k + 1))) := by
      push_cast [Nat.factorial_succ]
      field_simp
      ring
    rw [intervalIntegral_cpow_mul_log_pow_succ hp hε, hck]
    set D := (∫ y in ε..1, (y : ℂ) ^ p * (Real.log y : ℂ) ^ k) -
      (-1) ^ k * k.factorial / (p + 1) ^ (k + 1)
    have hk : ‖(k : ℂ) + 1‖ = k + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
    calc _ = ‖-((ε : ℂ) ^ (p + 1) * (Real.log ε : ℂ) ^ (k + 1) / (p + 1)) -
          (k + 1) / (p + 1) * D‖ := by
          congr 1
          ring
      _ ≤ |Real.log ε| ^ (k + 1) * (ε ^ (p.re + 1) / ‖p + 1‖) +
          (k + 1) * ‖p + 1‖⁻¹ * ‖D‖ := by
          refine (norm_sub_le _ _).trans_eq ?_
          simp only [norm_neg, norm_div, norm_mul, norm_pow, hnε, hk, norm_real, Real.norm_eq_abs]
          ring
      _ ≤ |Real.log ε| ^ (k + 1) * (ε ^ (p.re + 1) / ‖p + 1‖) +
          (k + 1) * max 1 ‖p + 1‖⁻¹ * (ε ^ (p.re + 1) / ‖p + 1‖ * k.factorial *
            (1 + |Real.log ε|) ^ k * max 1 ‖p + 1‖⁻¹ ^ k) := by
          gcongr
          exact le_max_right _ _
      _ ≤ _ := pow_succ_mul_add_le (by positivity) (abs_nonneg _) (le_max_left _ _) k

end Complex
