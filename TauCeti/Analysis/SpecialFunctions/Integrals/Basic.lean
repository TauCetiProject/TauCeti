/-
Copyright (c) 2026 The Tau Ceti contributors and Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Elementary interval integrals

Interval integrals of elementary functions in closed form or as series, continuing Mathlib's
`Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean`.

## Main declarations

* `TauCeti.lintegral_Ioo_neg_enorm`: the lower integral of `|h|` over `(-c, c)` for `0 ≤ c`.
* `TauCeti.integral_div_pow`: `∫ s in 0..c, (s / c)^m = c / (m + 1)` for every real `c`.
* `TauCeti.integral_rpow_sub_one_mul_pow`: the moments of `t ^ (a - 1)` from zero to any endpoint,
  for `0 < a + n`.
* `TauCeti.integral_Ioo_rpow_smul`: integrate `t ^ a • v` from zero to a nonnegative radius
  in a complete real normed space, for `-1 < a`.
* `TauCeti.integral_mul_sub_add`: the affine function `x ↦ K (x - a) + D` integrates to
  `K (b - a)² / 2 + D (b - a)` over `[a, b]`.
* `TauCeti.integral_sub_left_endpoint`, `TauCeti.integral_sub_mul_sub`: `x - a` and
  `(x - a) (b - x)` integrate to `(b - a)² / 2` and `(b - a)³ / 6` over `[a, b]`.
* `TauCeti.integral_mul_sub_mul_sub_add_interpolant`: the quadratic `K (r - t) (t + h - r) / 2`
  plus the linear interpolant between `p` at `t` and `q` at `t + h` integrates to
  `K h³ / 12 + (p + q) h / 2` over `[t, t + h]`.

* `TauCeti.intervalIntegrable_sub_const_rpow`: the weight `(x - c)^r` is interval integrable on
  every interval, for `r > -1`;
* `TauCeti.integral_sub_const_rpow`: `∫ x in a..b, (x - a)^r = (b - a)^(r + 1) / (r + 1)` for
  `r > -1`, and its square-root case `TauCeti.integral_sqrt_sub_const`:
  `∫ x in a..b, √(x - a) = (2 / 3) (b - a)^(3/2)`;
* `TauCeti.intervalIntegrable_sub_rpow`, `TauCeti.integral_sub_rpow`:
  `∫ x in a..b, (b - x)^r = (b - a)^(r + 1) / (r + 1)` for `r > -1`.
* `TauCeti.integral_abs_sub_rpow_of_le`: for `r > -1` and `a ≤ c ≤ b`,
  `∫ x in a..b, |x - c|^r = ((c - a)^(r + 1) + (b - c)^(r + 1)) / (r + 1)`.
* `TauCeti.integral_abs_abs_add_rpow_neg_sub_le`: for `0 ≤ a < 1`, the translate of `|x|^(-a)`
  by `h` differs from it by at most `4 |h|^(1 - a) / (1 - a)` in `L¹` of every interval.
* `TauCeti.integral_sub_rpow_le_of_lt_neg_one`: `∫ x in a..b - c, (b - x)^r ≤ c^(r + 1) / -(r + 1)`
  for `r < -1`.
* `TauCeti.integral_const_mul_rpow_le`: `∫ t in δ..1, c * t ^ T ≤ c / (T + 1)` for `T > -1`,
  `c ≥ 0` and `δ ≥ 0`.
* `TauCeti.integral_add_rpow_le_of_lt_neg_one`: `∫ s in 0..β, (r + s) ^ S ≤ r ^ (S + 1) / -(S + 1)`
  for `0 < r` and `S < -1`, uniformly in `β`.
* `TauCeti.integral_lt_abs_inv_sq`: `∫ t in {t | T < |t|}, (t²)⁻¹ = 2 / T` for `T ≥ 0`.
* `TauCeti.integral_inv_add_abs`: `∫ t in -T..T, (σ + |t|)⁻¹ = 2 log (1 + T / σ)` for `T ≥ 0`
  and `0 ∉ [[σ, σ + T]]`.
* `TauCeti.intervalIntegrable_inv_add_abs_sub`, `TauCeti.integral_inv_add_abs_sub`:
  `∫ t in a..b, (r + |t - z|)⁻¹ = log ((r + (z - a)) / r) + log ((r + (b - z)) / r)` for `r > 0`
  and `a ≤ z ≤ b`.
* `TauCeti.norm_integral_le_of_ae_norm_le_mul_sub_rpow`: an integral over `[0, t' - h]` of a
  function bounded by `A h (t' - s)^((α - 4)/2)` is at most `2 / (2 - α) A h^(α/2)` for `α < 2`.
* `TauCeti.integrable_one_div_sqrt_one_sub_sq` and `TauCeti.integral_one_div_sqrt_one_sub_sq`:
  `1 / √(1 - x²)` is integrable and `∫ x in a..b, 1 / √(1 - x²) = arcsin b - arcsin a`.
* `TauCeti.integral_pow_add_two_mul_sqrt_one_sub_sq`: the moments
  `Jₙ = ∫ x in -1..1, xⁿ √(1 - x²)` satisfy `(n + 4) Jₙ₊₂ = (n + 1) Jₙ`.
* `TauCeti.integral_exp_mul`: `∫ x in a..b, exp (c x) = (exp (c b) - exp (c a)) / c` for
  `c ≠ 0`, the real counterpart of Mathlib's `integral_exp_mul_complex`.
* `TauCeti.integral_smul_exp_mul_smul`:
  `∫ ρ in t..s, a • exp (a * (ρ - t)) • v = (exp (a * (s - t)) - 1) • v` in a complete real
  normed space, for every real `a`, including `a = 0`.
* `TauCeti.integral_exp_mul_pos`, `TauCeti.integral_exp_mul_le`: the exponential integral
  `E_λ(T) = ∫₀ᵀ e^{λr} dr` is positive for `T > 0` and at most `T e^{|λ|T}`;
  `TauCeti.hasDerivAt_integral_exp_mul_sub`: `z ↦ E_λ(z - t)` has derivative `1` at `t`.
* `TauCeti.integral_exp_neg_mul_abs_sub`, `TauCeti.integral_integral_exp_neg_mul_abs_sub`: the
  single and double integrals over `[0, t]` of the exponential kernel `exp (-k |s - u|)`.
* `TauCeti.integral_exp_neg_mul_le`: `∫ t in 0..T, exp (-(r t)) ≤ 1 / r` for `0 < r`.
* `TauCeti.norm_integral_le_of_exp_bound`, `TauCeti.norm_integral_le_of_exp_terminal_bound`:
  a function bounded by `M e^{-r t}` (or by `M e^{-r (T - t)}`) on `[0, T]` has integral of norm
  at most `M / r`.
* `TauCeti.integral_inv_mul_one_add_mul`:
  `∫ σ in s..t, 1 / (σ (1 + C σ)) = log (t / (1 + C t)) - log (s / (1 + C s))` when
  `σ (1 + C σ)` does not vanish on `[[s, t]]`.
* `TauCeti.integral_inv_linear_mul_eq_log_sub`:
  `∫ t in a₀..b₀, (z₀ + t * d)⁻¹ * d = log (u * (z₀ + b₀ * d)) - log (u * (z₀ + a₀ * d))`
  when `u * (z₀ + t * d) ∈ Complex.slitPlane` on `uIcc a₀ b₀`.
* `TauCeti.integral_cexp_intCast_mul_mul_I_arc`: `∫_α^{2π−α} e^{imθ} dθ = −2 sin(mα) / m` for
  `m ≠ 0`; the full period `[-π, π]` is `TauCeti.integral_cexp_intCast_mul_mul_I`, in
  `TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic`.
* `TauCeti.inv_mul_integral_cexp_intCast_mul_mul_I_arc`,
  `TauCeti.inv_mul_integral_cexp_zero_mul_mul_I_arc`:
  the normalised arc integral `(2π)⁻¹ ∫_α^{2π−α} e^{imθ} dθ` is
  `(−1)^m sin(m (π − α)) / (π m)` for `m ≠ 0` and `(π − α) / π` for `m = 0`.
* `TauCeti.setIntegral_Ioc_eq_intervalIntegral_arc`: for `α ∈ [0, π]`, a function on
  `(0, 2π]` equal to `g θ` where `cos θ < cos α` and to `0` where `cos θ > cos α`
  integrates to `∫_α^{2π−α} g θ dθ`, the level set `cos θ = cos α` being null.
* `TauCeti.setIntegral_Ioc_eq_intervalIntegral_neg_arc`: for the complementary arc, a
  `2π`-periodic function equal to `g θ` where `cos α < cos θ` and to `0` where `cos θ < cos α`
  integrates over `(0, 2π]` to `∫_{−α}^{α} g θ dθ`.
* `TauCeti.setIntegral_cexp_intCast_mul_add_intCast_mul_mul_I`:
  `∫∫_{(0,2π]²} exp ((d₁ θ + d₂ φ) i)` is `4π²` for `d = 0` in `ℤ²` and `0` otherwise, the
  orthogonality of the characters of the torus.
* `TauCeti.norm_integral_cexp_le`, `TauCeti.norm_integral_cexp_le_of_ne_zero`: the integral
  `∫ t in a..b, exp (t u i)` has modulus at most `|b - a|`, and at most `2 / |u|` for `u ≠ 0`.
* `TauCeti.norm_average_integral_cexp_le_one`: the averages `T⁻¹ ∫ t in 0..T, exp (t u i)` have
  modulus at most `1`.
* `TauCeti.tendsto_average_integral_cexp`: the averages `T⁻¹ ∫ t in 0..T, exp (t u i)` tend to
  `1` at `u = 0` and to `0` elsewhere as `T → ∞`.
* `TauCeti.integral_cos_pow_mul_cexp`: `∫ θ in -π..π, cosᵏ θ exp (n θ i)` in closed form, via the
  binomial expansion `TauCeti.cos_pow_mul_cexp` of `cosᵏ θ exp (n θ i)` into characters.
* `TauCeti.integral_sin_pow_even_eq_ascPochhammer`: the Wallis integral
  `∫ x in 0..π/2, sin²ⁿ x = (π/2) (1/2)ₙ / n!`, with the rising factorial `(1/2)ₙ`.
* `TauCeti.integral_pow_mul_sub`: `∫ x in p..r, xⁿ (x - p)` as a binomial sum in powers of `r - p`.
* `Real.integral_div_sub_sq_add_sq`: the integral of the Poisson kernel `η / ((t - x)² + η²)`
  over an interval is a difference of arctangents.
* `Real.tendsto_intervalIntegral_upperHalfPlanePoissonKernel`: the limiting mass of the
  normalized Poisson kernel on an oriented interval, with half weight at each endpoint.
* `Real.integral_one_div_add_sq`: `∫ t in 0..b, 1 / (a + t)² = a⁻¹ - (a + b)⁻¹` for
  `0 ∉ [[a, a + b]]`.
* `TauCeti.integral_one_div_add_mul_sq`:
  `∫ t in c..d, 1 / (a + t * r)² = (d - c) / ((a + c * r) * (a + d * r))` for
  `0 ∉ [[a + c * r, a + d * r]]`.
* `TauCeti.integral_sub_inv`: `∫ t in a..b, (t - c)⁻¹ = log |b - c| - log |a - c|` for
  `c ∉ uIcc a b`.
* `intervalIntegral.integral_pow_succ_div_const_sub`: successive moments with denominator `c - x`.
* `Complex.hasSum_integral_exp_mul_cos_mul_cexp`: `∫ θ in -π..π, e^{z cos θ} exp (n θ i)` as the
  sum of the termwise integrals of the exponential series of `e^{z cos θ}`, for complex `z`.
* `Complex.hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp`: for integer `n`, the same
  integral as the series `∑ₗ 2π (z / 2) ^ (2 l + |n|) / (l! (l + |n|)!)`.
* `TauCeti.integral_comp_sin_sq_neg`, `TauCeti.integral_comp_sin_sq_add_int_mul_pi`,
  `TauCeti.integral_comp_sin_sq_int_mul_pi`: the integral from `0` of an integrand
  `θ ↦ G (sin² θ)` (with `G` valued in a normed space) is odd and quasi-periodic in its upper
  limit.
* `TauCeti.integral_log_ofReal_add`: `∫ u in a..b, Complex.log (u + z)` in closed form when
  `u + z` remains in `Complex.slitPlane`.
-/

public section

open scoped Nat

namespace TauCeti

open MeasureTheory Set in
/-- The moments `∫₀ˣ t ^ (a - 1) tⁿ dt = x ^ a xⁿ / (a + n)` for `0 < a + n`, where the
integral converges. -/
theorem integral_rpow_sub_one_mul_pow {a x : ℝ} (n : ℕ) (ha : 0 < a + n) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * t ^ n = x ^ a * x ^ n / (a + n) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by simpa using ha.ne')]
    · simp [zero_pow hn]
  have hae : ∀ᵐ t : ℝ, t ∈ uIoc 0 x → t ^ (a - 1) * t ^ n = t ^ (a - 1 + n) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht _
    exact (Real.rpow_add_natCast ht _ _).symm
  have he : a - 1 + n + 1 = a + n := by ring
  rw [intervalIntegral.integral_congr_ae hae, integral_rpow (.inl (by linarith)), he,
    Real.zero_rpow ha.ne', sub_zero, Real.rpow_add_natCast hx]

open MeasureTheory Set in
/-- Integrating a real power times a fixed vector from zero to a nonnegative radius gives
the usual power primitive, including at radius zero. -/
theorem integral_Ioo_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a s : ℝ} (ha : -1 < a) (hs : 0 ≤ s) (v : E) :
    (∫ t in Ioo (0 : ℝ) s, t ^ a • v) = (s ^ (a + 1) / (a + 1)) • v := by
  rw [integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs, integral_rpow (Or.inl ha)]
  simp [Real.zero_rpow (by linarith : a + 1 ≠ 0)]

/-- The normalized integer power integrates to `c / (m + 1)` from zero to `c`,
including a zero or negative endpoint. -/
theorem integral_div_pow (c : ℝ) (m : ℕ) :
    (∫ s in 0..c, (s / c) ^ m) = c / (m + 1 : ℝ) := by
  by_cases hc : c = 0
  · simp [hc]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  field_simp [hc]


/-- The weight `(x - c)^r`, singular at `x = c`, is interval integrable between `a` and `b` for
`r > -1`, wherever `c` lies. -/
theorem intervalIntegrable_sub_const_rpow {r : ℝ} (hr : -1 < r) (c a b : ℝ) :
    IntervalIntegrable (fun x => (x - c) ^ r) MeasureTheory.volume a b := by
  simpa using
    (intervalIntegral.intervalIntegrable_rpow' hr (a := a - c) (b := b - c)).comp_sub_right c

/-- `∫ x in a..b, (x - a)^r = (b - a)^(r + 1) / (r + 1)` for `r > -1`. -/
theorem integral_sub_const_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    ∫ x in a..b, (x - a) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ r), sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

/-- `∫ x in a..b, √(x - a) = (2 / 3) (b - a)^(3/2)`, the case `r = 1 / 2` of
`TauCeti.integral_sub_const_rpow`. -/
theorem integral_sqrt_sub_const (a b : ℝ) :
    ∫ x in a..b, √(x - a) = 2 / 3 * (b - a) ^ (3 / 2 : ℝ) := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_sub_const_rpow (by norm_num) a b]
  norm_num
  ring

/-- `∫ x in a..b, (K * (x - a) + D) = K * (b - a)^2 / 2 + D * (b - a)`. -/
theorem integral_mul_sub_add (K D a b : ℝ) :
    ∫ x in a..b, (K * (x - a) + D) = K * (b - a) ^ 2 / 2 + D * (b - a) := by
  rw [show (fun x ↦ K * (x - a) + D) = (fun x ↦ K * x + (D - K * a)) by
    funext x
    ring, intervalIntegral.integral_mul_add]
  ring

/-- `∫ x in a..b, (x - a) = (b - a)^2 / 2`. -/
theorem integral_sub_left_endpoint (a b : ℝ) : ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
  simpa using integral_mul_sub_add 1 0 a b

/-- The quadratic `(x - a) (b - x)`, vanishing at both endpoints, integrates to
`(b - a)^3 / 6` over `[a, b]`. -/
theorem integral_sub_mul_sub (a b : ℝ) : ∫ x in a..b, (x - a) * (b - x) = (b - a) ^ 3 / 6 := by
  have hpoly : ∀ x, (x - a) * (b - x) = (b - a) * (x - a) - (x - a) ^ 2 := fun x ↦ by ring
  simp_rw [hpoly]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ (b - a) * (x - a)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - a) ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sub_left_endpoint,
    intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2), sub_self, integral_pow]
  ring

/-- The quadratic `K (r - t) (t + h - r) / 2`, vanishing at both endpoints, plus the linear
interpolant between the value `p` at `t` and the value `q` at `t + h` integrates to
`K h³ / 12 + (p + q) h / 2` over `[t, t + h]`, for every real `h`. -/
theorem integral_mul_sub_mul_sub_add_interpolant (K p q t h : ℝ) :
    ∫ r in t..t + h, (K * (r - t) * (t + h - r) / 2 + (1 - (r - t) / h) * p + (r - t) / h * q) =
      K * h ^ 3 / 12 + (p + q) * h / 2 := by
  have hpoly : ∀ r, K * (r - t) * (t + h - r) / 2 + (1 - (r - t) / h) * p + (r - t) / h * q =
      K / 2 * ((r - t) * (t + h - r)) + ((q - p) / h * (r - t) + p) := fun r ↦ by ring
  simp_rw [hpoly]
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun r : ℝ ↦
        K / 2 * ((r - t) * (t + h - r))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun r : ℝ ↦ (q - p) / h * (r - t) + p).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_sub_mul_sub, integral_mul_sub_add,
    add_sub_cancel_left]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp
    ring

/-- The weight `(b - x)^r`, singular at `x = b`, is interval integrable between `a` and `b` for
`r > -1`. -/
theorem intervalIntegrable_sub_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x => (b - x) ^ r) MeasureTheory.volume a b := by
  simpa using (intervalIntegral.intervalIntegrable_rpow' hr (a := b - a) (b := 0)).comp_sub_left b

/-- `∫ x in a..b, (b - x)^r = (b - a)^(r + 1) / (r + 1)` for `r > -1`. -/
theorem integral_sub_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    ∫ x in a..b, (b - x) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ r), sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

/-- The exact two-sided power integral, allowing the singularity at either endpoint. -/
theorem integral_abs_sub_rpow_of_le {r c a b : ℝ}
    (hr : -1 < r) (ha : a ≤ c) (hb : c ≤ b) :
    (∫ x in a..b, |x - c| ^ r) =
      ((c - a) ^ (r + 1) + (b - c) ^ (r + 1)) / (r + 1) := by
  have hl : Set.EqOn (fun x : ℝ ↦ |x - c| ^ r) (fun x ↦ (c - x) ^ r)
      (Set.uIcc a c) := by
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le ha] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  have hh : Set.EqOn (fun x : ℝ ↦ |x - c| ^ r) (fun x ↦ (x - c) ^ r)
      (Set.uIcc c b) := by
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le hb] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  have hli := (TauCeti.intervalIntegrable_sub_rpow hr a c).congr
    (hl.symm.mono Set.uIoc_subset_uIcc)
  have hri := (TauCeti.intervalIntegrable_sub_const_rpow hr c c b).congr
    (hh.symm.mono Set.uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hli hri,
    intervalIntegral.integral_congr hl,
    intervalIntegral.integral_congr hh,
    TauCeti.integral_sub_rpow hr a c, TauCeti.integral_sub_const_rpow hr c b, add_div]

open MeasureTheory Set in
open scoped ENNReal in
/-- The lower integral of `|h|` over `(-c, c)` is `c ^ 2`. -/
theorem lintegral_Ioo_neg_enorm {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ h in Ioo (-c) c, ‖h‖ₑ = ENNReal.ofReal (c ^ 2) := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (f := fun h : ℝ ↦ h)
      (continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  simp only [Real.norm_eq_abs]
  have h := integral_abs_sub_rpow_of_le (r := 1) (by norm_num) (neg_nonpos.mpr hc) hc
  norm_num [Real.rpow_two] at h
  rw [h]

open MeasureTheory Set _root_.intervalIntegral in
/-- For `0 ≤ a < 1`, `h ≥ 0` and `L ≥ 0`,
`∫_0^L | |x + h|^(-a) - |x|^(-a) | ≤ h^(1 - a) / (1 - a)`. -/
private theorem integral_zero_abs_abs_add_rpow_neg_sub_le {a h L : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    (hh : 0 ≤ h) (hL : 0 ≤ L) :
    ∫ x in (0 : ℝ)..L, |(|x + h| ^ (-a) - |x| ^ (-a))| ≤ h ^ (1 - a) / (1 - a) := by
  have hp : -1 < -a := by linarith
  have hg := intervalIntegrable_abs_rpow hp
  have hcongr : ∫ x in (0 : ℝ)..L, |(|x + h| ^ (-a) - |x| ^ (-a))| =
      ∫ x in (0 : ℝ)..L, (|x| ^ (-a) - |x + h| ^ (-a)) := by
    refine integral_congr_ae (.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le hL] at hx
    have hx0 : 0 < x := hx.1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ?_)]
    rw [abs_of_pos hx0, abs_of_pos (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
  -- `∫_0^L |x|^(-a) - ∫_h^(L+h) |x|^(-a) = ∫_0^h |x|^(-a) - ∫_L^(L+h) |x|^(-a)`.
  have htail : 0 ≤ ∫ x in L..L + h, |x| ^ (-a) :=
    integral_nonneg (by linarith) fun x _ ↦ Real.rpow_nonneg (abs_nonneg x) _
  have h0h := integral_abs_sub_rpow_of_le (r := -a) (c := 0) hp le_rfl hh
  simp only [sub_zero, sub_self, neg_add_eq_sub, Real.zero_rpow (by linarith : 1 - a ≠ 0),
    zero_add] at h0h
  rw [hcongr, integral_sub (hg 0 L) (intervalIntegrable_abs_add_rpow hp h 0 L),
    integral_comp_add_right (fun x ↦ |x| ^ (-a)),
    zero_add, ← integral_add_adjacent_intervals (hg 0 h) (hg h L),
    ← integral_add_adjacent_intervals (hg h L) (hg L (L + h)), h0h]
  linarith

open MeasureTheory Set _root_.intervalIntegral in
/-- For `0 ≤ a < 1`, `h ≥ 0` and `L ≥ 0`,
`∫_{-L-h}^L | |x + h|^(-a) - |x|^(-a) | ≤ 4 h^(1 - a) / (1 - a)`. -/
private theorem integral_abs_abs_add_rpow_neg_sub_le_of_nonneg {a h L : ℝ} (ha0 : 0 ≤ a)
    (ha : a < 1) (hh : 0 ≤ h) (hL : 0 ≤ L) :
    ∫ x in -L - h..L, |(|x + h| ^ (-a) - |x| ^ (-a))| ≤ 4 * (h ^ (1 - a) / (1 - a)) := by
  have hp : -1 < -a := by linarith
  have hg := intervalIntegrable_abs_rpow hp
  have hgs := intervalIntegrable_abs_add_rpow hp h
  have hF := intervalIntegrable_abs_abs_add_rpow_sub hp h
  have h0L := integral_zero_abs_abs_add_rpow_neg_sub_le ha0 ha hh hL
  have hleft : ∫ x in -L - h..-h, |(|x + h| ^ (-a) - |x| ^ (-a))| =
      ∫ x in (0 : ℝ)..L, |(|x + h| ^ (-a) - |x| ^ (-a))| := by
    -- The reflection `x ↦ -h - x` maps `[0, L]` onto `[-L - h, -h]` and swaps `|x|` with
    -- `|x + h|`.
    have := integral_comp_sub_left (fun x ↦ |(|x + h| ^ (-a) - |x| ^ (-a))|) (a := 0) (b := L)
      (-h)
    have hend : -h - L = -L - h := by ring
    rw [hend, sub_zero] at this
    rw [← this]
    refine integral_congr fun x _ ↦ ?_
    have hx₁ : -h - x + h = -x := by ring
    have hx₂ : -h - x = -(x + h) := by ring
    rw [hx₁, abs_neg, hx₂, abs_neg, abs_sub_comm]
  have h0h := integral_abs_sub_rpow_of_le (r := -a) (c := 0) hp (neg_nonpos.2 hh) hh
  simp only [sub_zero, zero_sub, neg_neg, neg_add_eq_sub] at h0h
  have hmid : ∫ x in -h..0, |(|x + h| ^ (-a) - |x| ^ (-a))| ≤ 2 * (h ^ (1 - a) / (1 - a)) := by
    calc ∫ x in -h..0, |(|x + h| ^ (-a) - |x| ^ (-a))|
        ≤ ∫ x in -h..0, (|x + h| ^ (-a) + |x| ^ (-a)) :=
          integral_mono_on (by linarith) (hF _ _) ((hgs _ _).add (hg _ _)) fun x _ ↦
            (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
      _ = ∫ x in -h..h, |x| ^ (-a) := by
          rw [integral_add (hgs _ _) (hg _ _), integral_comp_add_right (fun x ↦ |x| ^ (-a)),
            neg_add_cancel, zero_add, add_comm, integral_add_adjacent_intervals (hg _ _) (hg _ _)]
      _ = 2 * (h ^ (1 - a) / (1 - a)) := by
          rw [h0h]
          ring
  rw [← integral_add_adjacent_intervals (hF _ _) (hF (-h) L),
    ← integral_add_adjacent_intervals (hF (-h) 0) (hF 0 L), hleft]
  linarith

open MeasureTheory Set _root_.intervalIntegral in
/-- **The `L¹` modulus of continuity of `|x| ^ (-a)`.** For `0 ≤ a < 1`, translating the power
`|x| ^ (-a)` by `h` changes it by at most `4 |h| ^ (1 - a) / (1 - a)` in `L¹` of every interval:
`∫_u^v | |x + h| ^ (-a) - |x| ^ (-a) | ≤ 4 |h| ^ (1 - a) / (1 - a)`. -/
theorem integral_abs_abs_add_rpow_neg_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (h : ℝ)
    {u v : ℝ} :
    ∫ x in u..v, |(|x + h| ^ (-a) - |x| ^ (-a))| ≤ 4 * |h| ^ (1 - a) / (1 - a) := by
  have hp : -1 < -a := by linarith
  rcases le_total u v with huv | hvu
  swap
  · -- For `v ≤ u` the integral is `-∫_v^u` of a nonnegative function.
    have h0 : 0 ≤ ∫ x in v..u, |(|x + h| ^ (-a) - |x| ^ (-a))| :=
      integral_nonneg hvu fun x _ ↦ abs_nonneg _
    have h1 : 0 ≤ 4 * |h| ^ (1 - a) / (1 - a) := div_nonneg (by positivity) (by linarith)
    rw [integral_symm]
    linarith
  -- For `h ≥ 0`, the interval `[u, v]` lies in `[-L - h, L]` for `L = max |u| |v|`.
  have hpos (h : ℝ) (hh : 0 ≤ h) (u v : ℝ) (huv : u ≤ v) :
      ∫ x in u..v, |(|x + h| ^ (-a) - |x| ^ (-a))| ≤ 4 * (h ^ (1 - a) / (1 - a)) := by
    have hL : 0 ≤ max |u| |v| := le_max_of_le_left (abs_nonneg u)
    have hu : -max |u| |v| - h ≤ u := by
      linarith [neg_abs_le u, le_max_left |u| |v|]
    exact (integral_mono_interval hu huv ((le_abs_self v).trans (le_max_right _ _))
      (.of_forall fun x ↦ abs_nonneg _) (intervalIntegrable_abs_abs_add_rpow_sub hp h _ _)).trans
      (integral_abs_abs_add_rpow_neg_sub_le_of_nonneg ha0 ha hh hL)
  rw [mul_div_assoc]
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]
    exact hpos h hh u v huv
  · -- For `h ≤ 0`, the substitution `y = x + h` exchanges the roles of `x` and `x + h`.
    have := hpos (-h) (neg_nonneg.2 hh) (u + h) (v + h) (by linarith)
    rw [← integral_comp_add_right] at this
    rw [abs_of_nonpos hh]
    refine le_of_eq_of_le (integral_congr fun x _ ↦ ?_) this
    rw [add_neg_cancel_right, abs_sub_comm]

open MeasureTheory Set in
/-- Away from the singularity, the weight `(b - x)^r` with `r < -1` has integral at most
`c^(r + 1) / -(r + 1)` over `[a, b - c]`, uniformly in `a`. (If `a ≥ b`, the pole `x = b` lies in
the interval of integration, the integrand is not integrable and the integral is `0`.) -/
theorem integral_sub_rpow_le_of_lt_neg_one {r a b c : ℝ} (hr : r < -1) (hc : 0 < c) :
    ∫ x in a..b - c, (b - x) ^ r ≤ c ^ (r + 1) / -(r + 1) := by
  have hr₁ : 0 < -(r + 1) := by linarith
  rcases lt_or_ge 0 (b - a) with hba | hba
  · have hval : ∫ x in a..b - c, (b - x) ^ r = (c ^ (r + 1) - (b - a) ^ (r + 1)) / -(r + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ r), sub_sub_cancel,
        integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hc hba⟩),
        div_neg, ← neg_div, neg_sub]
    rw [hval]
    gcongr
    exact sub_le_self _ (Real.rpow_nonneg hba.le _)
  · -- the pole `x = b` lies in the interval of integration, so the integral is the junk value `0`
    have hnot : ¬ IntervalIntegrable (fun x => (b - x) ^ r) volume a (b - c) := by
      intro h
      have h1 := (h.comp_sub_left b)
      simp only [sub_sub_cancel] at h1
      have h2 : IntervalIntegrable (fun x : ℝ => x ^ r) volume 0 c :=
        h1.mono_set (by
          rw [uIcc_of_le hc.le, uIcc_of_le (hba.trans hc.le)]
          exact Icc_subset_Icc hba le_rfl)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le,
        intervalIntegral.integrableOn_Ioo_rpow_iff hc] at h2
      linarith
    rw [intervalIntegral.integral_undef hnot]
    positivity

/-- For `-1 < T`, a nonnegative constant `c` and `0 ≤ δ`, the integral of `c * t ^ T` over
`[δ, 1]` is at most `c / (T + 1)`. -/
theorem integral_const_mul_rpow_le {T c δ : ℝ} (hT : -1 < T) (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    (∫ t in δ..1, c * t ^ T) ≤ c / (T + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hT), Real.one_rpow]
  have hδpow : 0 ≤ δ ^ (T + 1) := Real.rpow_nonneg hδ _
  have hT1 : 0 < T + 1 := by linarith
  calc
    c * ((1 - δ ^ (T + 1)) / (T + 1)) ≤ c * (1 / (T + 1)) := by gcongr; linarith
    _ = c / (T + 1) := by rw [mul_one_div]

open MeasureTheory Real Set in
open scoped Interval in
/-- For `α < 2`, a function bounded by `A h (t' - s)^((α - 4)/2)` on `(0, t' - h]` has integral
over `[0, t' - h]` of norm at most `2 / (2 - α) A h^(α/2)`. This is the time integration, away from
the singular endpoint, behind temporal Hölder estimates with time step `h`. -/
theorem norm_integral_le_of_ae_norm_le_mul_sub_rpow {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℝ → G} {A h t' α : ℝ} (hh : 0 < h) (hht : h < t')
    (hα : α < 2) (hg : ∀ᵐ s, s ∈ Ioc 0 (t' - h) → ‖g s‖ ≤ A * h * (t' - s) ^ ((α - 4) / 2)) :
    ‖∫ s in 0..t' - h, g s‖ ≤ 2 / (2 - α) * A * h ^ (α / 2) := by
  have hA : 0 ≤ A := by
    by_contra hA
    have hnull : volume (Ioc 0 (t' - h)) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hg] with s hs hmem
      have hpos : 0 < (t' - s) ^ ((α - 4) / 2) := rpow_pos_of_pos (by linarith [hmem.2]) _
      have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hA) hh) hpos
      linarith [norm_nonneg (g s), hs hmem]
    simp [Real.volume_Ioc] at hnull
    linarith
  have hcont : ContinuousOn (fun s => (t' - s) ^ ((α - 4) / 2)) [[0, t' - h]] :=
    fun s hs => by
      rw [uIcc_of_le (by linarith)] at hs
      have hst : s < t' := by linarith [hs.2]
      exact ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (sub_pos.2 hst).ne')).continuousWithinAt
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hg
    (hcont.intervalIntegrable.const_mul (A * h))).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have hpow : h * h ^ ((α - 4) / 2 + 1) = h ^ (α / 2) := by
    rw [mul_comm, ← rpow_add_one hh.ne']
    congr 1
    ring
  calc A * h * ∫ s in 0..t' - h, (t' - s) ^ ((α - 4) / 2)
      ≤ A * h * (h ^ ((α - 4) / 2 + 1) / -((α - 4) / 2 + 1)) := by
        gcongr
        exact integral_sub_rpow_le_of_lt_neg_one (by linarith) hh
    _ = 2 / (2 - α) * A * h ^ (α / 2) := by
        rw [← hpow, show -((α - 4) / 2 + 1) = (2 - α) / 2 by ring]
        field_simp

open MeasureTheory Set in
/-- The function `1 / √(1 - x²)`, extended by `0` outside `(-1, 1)` as usual, is integrable on `ℝ`:
it is the derivative of the monotone function `arcsin` on `(-1, 1)`. -/
theorem integrable_one_div_sqrt_one_sub_sq :
    Integrable (fun x : ℝ => 1 / Real.sqrt (1 - x ^ 2)) := by
  have hint : IntegrableOn (fun x : ℝ => 1 / Real.sqrt (1 - x ^ 2)) (Ioc (-1) 1) := by
    simpa [one_div] using (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  refine hint.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  have hx' : 1 - x ^ 2 ≤ 0 := by
    by_contra h
    push Not at h
    exact hx ⟨by nlinarith, by nlinarith⟩
  rw [Real.sqrt_eq_zero_of_nonpos hx']
  simp

open MeasureTheory Set _root_.intervalIntegral in
/-- The integral of `1 / √(1 - x²)` is `arcsin`, between any two points (outside `(-1, 1)` the
integrand is `0` and `arcsin` is constant). -/
theorem integral_one_div_sqrt_one_sub_sq {a b : ℝ} :
    ∫ x in a..b, 1 / Real.sqrt (1 - x ^ 2) = Real.arcsin b - Real.arcsin a := by
  refine integral_eq_of_hasDerivAt_off_countable _ _ (s := {-1, 1}) (by simp)
    Real.continuous_arcsin.continuousOn (fun x hx => ?_)
    integrable_one_div_sqrt_one_sub_sq.intervalIntegrable
  have h1 : x ≠ -1 := fun h => hx.2 (by simp [h])
  have h2 : x ≠ 1 := fun h => hx.2 (by simp [h])
  simpa [one_div] using Real.hasDerivAt_arcsin h1 h2

open MeasureTheory Real Set _root_.intervalIntegral in
/-- Integration by parts against `(1 - x ^ 2) ^ (3 / 2)`: the moments
`Jₙ = ∫ x in -1..1, x ^ n * √(1 - x ^ 2)` of the semicircle height satisfy
`(n + 4) Jₙ₊₂ = (n + 1) Jₙ`. -/
theorem integral_pow_add_two_mul_sqrt_one_sub_sq (n : ℕ) :
    (n + 4 : ℝ) * ∫ x in -1..1, x ^ (n + 2) * √(1 - x ^ 2) =
      (n + 1) * ∫ x in -1..1, x ^ n * √(1 - x ^ 2) := by
  have hu (x : ℝ) (_ : x ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun y : ℝ ↦ y ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
    simpa using hasDerivAt_pow (n + 1) x
  have hv (x : ℝ) (_ : x ∈ uIcc (-1 : ℝ) 1) :
      HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ (3 / 2 : ℝ)) (-3 * x * √(1 - x ^ 2)) x := by
    convert ((hasDerivAt_pow 2 x).const_sub 1).rpow_const (p := 3 / 2)
      (Or.inr (by norm_num)) using 1
    have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [sqrt_eq_rpow, hexp]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous fun x : ℝ ↦ (n + 1 : ℝ) * x ^ n).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ ↦ -3 * x * √(1 - x ^ 2)).intervalIntegrable _ _)
  have hlhs : ∫ x in -1..1, x ^ (n + 1) * (-3 * x * √(1 - x ^ 2)) =
      -3 * ∫ x in -1..1, x ^ (n + 2) * √(1 - x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hrhs : ∫ x in -1..1, (n + 1 : ℝ) * x ^ n * (1 - x ^ 2) ^ (3 / 2 : ℝ) =
      (n + 1) * ((∫ x in -1..1, x ^ n * √(1 - x ^ 2)) -
        ∫ x in -1..1, x ^ (n + 2) * √(1 - x ^ 2)) := by
    have hint (k : ℕ) : IntervalIntegrable (fun x : ℝ ↦ x ^ k * √(1 - x ^ 2)) volume (-1) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * √(1 - x ^ 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hint n) (hint (n + 2)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have h0 : 0 ≤ 1 - x ^ 2 := by
      rw [uIcc_of_le (by norm_num), mem_Icc] at hx
      nlinarith [hx.1, hx.2]
    have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hexp, rpow_add' h0 (by norm_num), rpow_one, ← sqrt_eq_rpow]
    ring
  -- The boundary terms vanish because `(1 - x ^ 2) ^ (3 / 2)` is zero at `x = ±1`.
  rw [hlhs, hrhs] at hibp
  norm_num at hibp
  linarith

/-- The integral of `x ↦ exp (c x)` for a nonzero real `c`: an antiderivative is
`x ↦ exp (c x) / c`. The real counterpart of `integral_exp_mul_complex`. -/
theorem integral_exp_mul {a b c : ℝ} (hc : c ≠ 0) :
    ∫ x in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hc, integral_exp, smul_eq_mul,
    inv_mul_eq_div]

/-- The integral of `ρ ↦ a e^(a (ρ - t)) v` from `t` to `s` is `(e^(a (s - t)) - 1) v`: the
velocity of the exponential curve `ρ ↦ e^(a (ρ - t)) v` integrates to its increment. Unlike
`integral_exp_mul`, this holds for every real `a`, including `a = 0`. -/
theorem integral_smul_exp_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a t s : ℝ) (v : E) :
    ∫ ρ in t..s, a • Real.exp (a * (ρ - t)) • v = (Real.exp (a * (s - t)) - 1) • v := by
  have hderiv (ρ : ℝ) : HasDerivAt (fun ρ ↦ Real.exp (a * (ρ - t)) • v)
      (a • Real.exp (a * (ρ - t)) • v) ρ := by
    have := ((((hasDerivAt_id ρ).sub_const t).const_mul a).exp).smul_const v
    simp only [id_eq, mul_one] at this
    convert this using 1
    rw [smul_smul, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hderiv ρ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sub_smul]

open Set in
/-- The exponential kernel `u ↦ exp (-k |s - u|)` integrates to
`(2 - exp (-k s) - exp (-k (t - s))) / k` over `[0, t]`, for `k ≠ 0` and `0 ≤ s ≤ t`. -/
theorem integral_exp_neg_mul_abs_sub {k : ℝ} (hk : k ≠ 0) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    ∫ u in (0 : ℝ)..t, Real.exp (-(k * |s - u|)) =
      (2 - Real.exp (-(k * s)) - Real.exp (-(k * (t - s)))) / k := by
  have hc : Continuous fun u ↦ Real.exp (-(k * |s - u|)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h₁ : ∫ u in (0 : ℝ)..s, Real.exp (-(k * |s - u|)) =
      (∫ u in (0 : ℝ)..s, Real.exp (k * u)) * Real.exp (-(k * s)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs] at hu
    rw [abs_of_nonneg (sub_nonneg.2 hu.2), ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h₂ : ∫ u in s..t, Real.exp (-(k * |s - u|)) =
      (∫ u in s..t, Real.exp (-k * u)) * Real.exp (k * s) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hst] at hu
    rw [abs_of_nonpos (sub_nonpos.2 hu.1), ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have h₃ : Real.exp (-(k * (t - s))) = Real.exp (-k * t) * Real.exp (k * s) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [h₁, h₂, integral_exp_mul hk, integral_exp_mul (neg_ne_zero.2 hk), h₃]
  simp only [mul_zero, Real.exp_zero, neg_mul, Real.exp_neg (k * s)]
  field_simp
  ring

open Set in
/-- The double integral of the exponential kernel over the square `[0, t]²`:
`∫₀ᵗ ∫₀ᵗ exp (-k |s - u|) du ds = 2 (t - (1 - exp (-k t)) / k) / k`, for `k ≠ 0` and `t ≥ 0`. -/
theorem integral_integral_exp_neg_mul_abs_sub {k : ℝ} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, Real.exp (-(k * |s - u|)) =
      2 * (t - (1 - Real.exp (-(k * t))) / k) / k := by
  have h : EqOn (fun s ↦ ∫ u in (0 : ℝ)..t, Real.exp (-(k * |s - u|)))
      (fun s ↦ (2 - Real.exp (-k * s) - Real.exp (k * s) * Real.exp (-(k * t))) / k)
      (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h' : Real.exp (-(k * (t - s))) = Real.exp (k * s) * Real.exp (-(k * t)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    simp only [integral_exp_neg_mul_abs_sub hk hs.1 hs.2, h', neg_mul]
  have hc₁ : Continuous fun s ↦ Real.exp (-k * s) := by fun_prop
  have hc₂ : Continuous fun s ↦ Real.exp (k * s) * Real.exp (-(k * t)) := by fun_prop
  have hc₃ : Continuous fun s ↦ 2 - Real.exp (-k * s) := by fun_prop
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hc₃.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (hc₁.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, integral_exp_mul (neg_ne_zero.2 hk), integral_exp_mul hk,
    intervalIntegral.integral_const]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, sub_zero, neg_mul, Real.exp_neg (k * t)]
  field_simp
  ring

/-- The function `E_λ(T) = ∫₀ᵀ e^{λr} dr` is positive for `T > 0`. -/
theorem integral_exp_mul_pos (lam : ℝ) {T : ℝ} (hT : 0 < T) :
    0 < ∫ r in 0..T, Real.exp (lam * r) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun r ↦ Real.exp (lam * r)).intervalIntegrable _ _)
    (fun _ _ ↦ Real.exp_pos _) hT

/-- The map `z ↦ ∫ r in 0..(z - t), exp (lam * r)` has derivative `1` at `t`. -/
theorem hasDerivAt_integral_exp_mul_sub (lam t : ℝ) :
    HasDerivAt (fun z ↦ ∫ r in 0..(z - t), Real.exp (lam * r)) 1 t := by
  simpa using ((by fun_prop : Continuous fun r ↦ Real.exp (lam * r)).integral_hasStrictDerivAt
    0 (t - t)).hasDerivAt.comp_sub_const t t

/-- The function `E_λ(T) = ∫₀ᵀ e^{λr} dr` satisfies `E_λ(T) ≤ T e^{|λ|T}`. -/
theorem integral_exp_mul_le (lam T : ℝ) :
    ∫ r in 0..T, Real.exp (lam * r) ≤ T * Real.exp (|lam| * T) := by
  have hc : Continuous fun r ↦ Real.exp (lam * r) := by fun_prop
  rcases le_total 0 T with hT | hT
  · have := intervalIntegral.integral_mono_on (g := fun _ ↦ Real.exp (|lam| * T)) hT
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume))
      fun r hr ↦ Real.exp_le_exp.2 <| by
        nlinarith [le_abs_self lam, abs_nonneg lam, hr.1, hr.2]
    simpa using this
  · rw [intervalIntegral.integral_symm]
    have := intervalIntegral.integral_mono_on (f := fun _ ↦ Real.exp (|lam| * T)) hT
      (intervalIntegrable_const (μ := MeasureTheory.volume)) (hc.intervalIntegrable _ _)
      fun r hr ↦ Real.exp_le_exp.2 <| by
        nlinarith [le_abs_self lam, abs_nonneg lam, hr.1, hr.2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at this
    linarith

/-- The decaying exponential integrates to at most `1 / r` from zero to any real `T`. -/
theorem integral_exp_neg_mul_le {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ∫ t in 0..T, Real.exp (-(r * t)) ≤ 1 / r := by
  simp_rw [← neg_mul]
  rw [integral_exp_mul (neg_ne_zero.2 hr.ne')]
  field_simp
  simpa using Real.exp_nonneg (-r * T)

open MeasureTheory Set in
/-- A function bounded by `M e^{-r t}` on `[0, T]` has integral over `[0, T]` of norm at most
`M / r`, uniformly in `T`. -/
theorem norm_integral_le_of_exp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {M r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M * Real.exp (-(r * t))) :
    ‖∫ t in 0..T, u t‖ ≤ M / r := by
  have hM : 0 ≤ M := by
    simpa using (norm_nonneg _).trans (hbound 0 ⟨le_rfl, hT⟩)
  calc
    _ ≤ ∫ t in 0..T, M * Real.exp (-(r * t)) :=
      intervalIntegral.norm_integral_le_of_norm_le hT
        (ae_of_all _ fun t ht ↦ hbound t (Ioc_subset_Icc_self ht))
        ((by fun_prop : Continuous fun t : ℝ ↦ M * Real.exp (-(r * t))).intervalIntegrable _ _)
    _ ≤ M * (1 / r) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hr T) hM
    _ = M / r := mul_one_div M r

open Set in
/-- A function bounded by `M e^{-r (T - t)}` on `[0, T]`, decaying backwards from the end of the
segment, has integral over `[0, T]` of norm at most `M / r`. -/
theorem norm_integral_le_of_exp_terminal_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {M r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M * Real.exp (-(r * (T - t)))) :
    ‖∫ t in 0..T, u t‖ ≤ M / r := by
  have hb := norm_integral_le_of_exp_bound (u := fun t ↦ u (T - t)) hr hT fun t ht ↦ by
    simpa only [sub_sub_cancel] using hbound (T - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  simpa only [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero] using hb


open MeasureTheory Set in
/-- On an interval of nonnegative length `L`, an almost-everywhere bound by a nonnegative
multiple of the two endpoint exponentials gives an integral bound of that multiple times
`2 / scale` at positive `scale`. -/
theorem integral_le_of_le_mul_add_exp {f : ℝ → ℝ} {L scale K : ℝ}
    (hL : 0 ≤ L) (hscale : 0 < scale) (hK : 0 ≤ K) (hf : IntervalIntegrable f volume 0 L)
    (hbound : f ≤ᵐ[volume.restrict (Icc 0 L)]
      fun t ↦ K * (Real.exp (-scale * t) + Real.exp (-scale * (L - t)))) :
    (∫ t in (0 : ℝ)..L, f t) ≤ K * (2 / scale) := by
  have hA : Continuous (fun t : ℝ ↦ Real.exp (-scale * t)) := by fun_prop
  have hB : Continuous (fun t : ℝ ↦ Real.exp (-scale * (L - t))) := by fun_prop
  have hreflect : (∫ t : ℝ in 0..L, Real.exp (-scale * (L - t))) =
      ∫ t : ℝ in 0..L, Real.exp (-scale * t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t ↦ Real.exp (-scale * t)) L]
    simp only [sub_self, sub_zero]
  calc
    (∫ t in (0 : ℝ)..L, f t) ≤
        ∫ t in (0 : ℝ)..L,
          K * (Real.exp (-scale * t) + Real.exp (-scale * (L - t))) :=
      intervalIntegral.integral_mono_ae_restrict hL hf
        (((hA.add hB).const_mul K).intervalIntegrable 0 L) hbound
    _ = K * (2 * ∫ t : ℝ in 0..L, Real.exp (-scale * t)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hA.intervalIntegrable 0 L) (hB.intervalIntegrable 0 L),
        hreflect, ← two_mul]
    _ ≤ K * (2 / scale) := by
      have hExp : (∫ t : ℝ in 0..L, Real.exp (-scale * t)) ≤ 1 / scale := by
        simpa only [neg_mul] using TauCeti.integral_exp_neg_mul_le hscale L
      have htwo : (0 : ℝ) ≤ 2 := by norm_num
      exact mul_le_mul_of_nonneg_left
        (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hExp htwo) hK

/-- The integral of `σ ↦ 1 / (σ (1 + C σ))` between limits `s` and `t` such that `σ (1 + C σ)`
does not vanish on `[[s, t]]`: an antiderivative is `σ ↦ log (σ / (1 + C σ))` (recall that
`Real.log x = Real.log |x|`). -/
theorem integral_inv_mul_one_add_mul {s t C : ℝ}
    (h : ∀ σ ∈ Set.uIcc s t, σ * (1 + C * σ) ≠ 0) :
    ∫ σ in s..t, (σ * (1 + C * σ))⁻¹ =
      Real.log (t / (1 + C * t)) - Real.log (s / (1 + C * s)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro σ hσ
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp (h σ hσ)
    have := ((hasDerivAt_id' σ).div (((hasDerivAt_id' σ).const_mul C).const_add 1) h2).log
      (div_ne_zero h1 h2)
    exact this.congr_deriv (by simp only [Pi.div_apply]; field_simp; ring)
  · exact ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) h)

open Complex in
open scoped Real in
/-- `∫_α^{2π−α} e^{imθ} dθ = −2 sin(mα) / m` for `m ≠ 0`. -/
theorem integral_cexp_intCast_mul_mul_I_arc (α : ℝ) {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in α..2 * π - α, exp (m * θ * I) = -2 * (Real.sin (m * α) : ℂ) / m := by
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero hm' I_ne_zero
  simp_rw [mul_right_comm _ _ I]
  rw [integral_exp_mul_complex hc]
  have h2π : exp (m * I * ((2 * π - α : ℝ) : ℂ)) = exp (-((m * α : ℝ) : ℂ) * I) := by
    rw [show m * I * ((2 * π - α : ℝ) : ℂ) = m * (2 * π * I) + -((m * α : ℝ) : ℂ) * I by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, one_mul]
  have hα : exp (m * I * (α : ℂ)) = exp (((m * α : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  have h := Complex.two_sin ((m * α : ℝ) : ℂ)
  have hAB : exp (-((m * α : ℝ) : ℂ) * I) - exp (((m * α : ℝ) : ℂ) * I) =
      -2 * I * Complex.sin ((m * α : ℝ) : ℂ) := by
    linear_combination I * h +
      (exp (-((m * α : ℝ) : ℂ) * I) - exp (((m * α : ℝ) : ℂ) * I)) * I_sq
  rw [h2π, hα, hAB, ofReal_sin]
  field_simp

open Complex in
open scoped Real in
/-- `(2π)⁻¹ ∫_α^{2π−α} dθ = (π − α) / π`, the `m = 0` case of
`TauCeti.inv_mul_integral_cexp_intCast_mul_mul_I_arc`. -/
theorem inv_mul_integral_cexp_zero_mul_mul_I_arc (α : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ θ in α..2 * π - α, exp ((0 : ℂ) * θ * I) = ((π - α) / π : ℝ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [zero_mul, exp_zero, intervalIntegral.integral_const, real_smul, mul_one]
  push_cast
  field_simp
  ring

open Complex in
open scoped Real in
/-- `(2π)⁻¹ ∫_α^{2π−α} e^{imθ} dθ = (−1)^m sin(m (π − α)) / (π m)` for `m ≠ 0`. -/
theorem inv_mul_integral_cexp_intCast_mul_mul_I_arc (α : ℝ) {m : ℤ} (hm : m ≠ 0) :
    (2 * π : ℂ)⁻¹ * ∫ θ in α..2 * π - α, exp (m * θ * I) =
      ((-1 : ℝ) ^ m * Real.sin (m * (π - α)) / (π * m) : ℝ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hs : Real.sin (m * α) = -((-1) ^ m * Real.sin (m * (π - α))) := by
    rw [← Real.sin_int_mul_pi_sub]
    ring_nf
  rw [integral_cexp_intCast_mul_mul_I_arc α hm, hs]
  push_cast
  field_simp

open Complex Set in
open scoped Real in
/-- An integrand over `(0, 2π]` that equals `g θ` where `cos θ < cos α` and `0` where
`cos θ > cos α` integrates to `∫_α^{2π−α} g θ dθ`, for `α ∈ [0, π]`. -/
theorem setIntegral_Ioc_eq_intervalIntegral_arc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : α ∈ Icc 0 π) {f g : ℝ → E}
    (hf : ∀ θ, Real.cos θ ≠ Real.cos α → f θ = if Real.cos θ < Real.cos α then g θ else 0) :
    ∫ θ in Ioc 0 (2 * π), f θ = ∫ θ in α..2 * π - α, g θ := by
  have hae : ∀ᵐ θ : ℝ, Real.cos θ ≠ Real.cos α := Real.ae_cos_ne (Real.cos α)
  have hsub : Ioo α (2 * π - α) ⊆ Ioc 0 (2 * π) := fun x hx =>
    ⟨by linarith [hα.1, hx.1], by linarith [hα.1, hx.2]⟩
  rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc (g := (Ioo α (2 * π - α)).indicator g)
      (hae.mono fun θ hθ hmem => ?_),
    MeasureTheory.setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [hα.2])]
  replace hmem := Ioc_subset_Icc_self hmem
  rw [hf θ hθ]
  rcases em (θ ∈ Ioo α (2 * π - α)) with h | h
  · rw [indicator_of_mem h, ite_eq_left ((Real.cos_lt_cos_iff_mem_Ioo hα hmem).2 h)]
  · rw [indicator_of_notMem h, ite_eq_right (mt (Real.cos_lt_cos_iff_mem_Ioo hα hmem).1 h)]

open Set in
open scoped Real in
/-- A `2π`-periodic integrand that equals `g θ` where `cos α < cos θ` and `0` where
`cos θ < cos α` integrates over a period to `∫_{−α}^{α} g θ dθ`, for `α ∈ [0, π]`. The arc
complementary to that of `TauCeti.setIntegral_Ioc_eq_intervalIntegral_arc`. -/
theorem setIntegral_Ioc_eq_intervalIntegral_neg_arc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : α ∈ Icc 0 π) {f g : ℝ → E}
    (hper : Function.Periodic f (2 * π))
    (hf : ∀ θ, Real.cos θ ≠ Real.cos α → f θ = if Real.cos α < Real.cos θ then g θ else 0) :
    ∫ θ in Ioc 0 (2 * π), f θ = ∫ θ in -α..α, g θ := by
  have harc := setIntegral_Ioc_eq_intervalIntegral_arc (α := π - α)
    (f := fun θ => f (θ - π)) (g := fun θ => g (θ - π))
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ fun θ hθ => by
      rw [Real.cos_pi_sub] at hθ ⊢
      have h := hf (θ - π)
      rw [Real.cos_sub_pi] at h
      simpa only [lt_neg] using h fun h' => hθ (neg_eq_iff_eq_neg.1 h')
  have hshift := hper.intervalIntegral_add_eq 0 (-π)
  rw [← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_right] at harc
  rw [← intervalIntegral.integral_of_le (by positivity)]
  convert harc using 1
  · convert hshift using 2 <;> ring
  · congr 1 <;> ring

open MeasureTheory Set in
/-- The integral of the Fourier character `(θ, φ) ↦ exp ((d₁ θ + d₂ φ) i)` over the torus
`(0, 2π]²`, for `d ∈ ℤ²`: it is `4π²` when `d = 0`, and vanishes otherwise. It is the product of
two integrals `TauCeti.integral_add_two_pi_cexp_intCast_mul_mul_I` over the period `[0, 2π]`. -/
theorem setIntegral_cexp_intCast_mul_add_intCast_mul_mul_I (d : ℤ × ℤ) :
    ∫ p in Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi),
        Complex.exp ((d.1 * p.1 + d.2 * p.2 : ℝ) * Complex.I) =
      if d = 0 then ((4 * Real.pi ^ 2 : ℝ) : ℂ) else 0 := by
  have hcircle (k : ℤ) : ∫ θ in Ioc 0 (2 * Real.pi), Complex.exp ((k * θ : ℝ) * Complex.I) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    rw [← intervalIntegral.integral_of_le (by positivity)]
    simpa only [zero_add] using integral_add_two_pi_cexp_intCast_mul_mul_I k 0
  simp_rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul
    (fun x : ℝ => Complex.exp ((d.1 * x : ℝ) * Complex.I))
    (fun y : ℝ => Complex.exp ((d.2 * y : ℝ) * Complex.I)), hcircle, hcircle]
  rcases d with ⟨a, b⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp only [ha, hb, ite_true, Prod.mk_zero_zero]
      push_cast
      ring
    · simp [hb]
  · simp [ha]

/-- The interval integral `∫ t in a..b, exp (t u i)` has modulus at most `|b - a|`. -/
theorem norm_integral_cexp_le (u a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (↑(t * u) * Complex.I)‖ ≤ |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun t ↦ Complex.exp (↑(t * u) * Complex.I))
    fun t _ ↦ (Complex.norm_exp_ofReal_mul_I _).le
  rwa [one_mul] at h

/-- The averages `T⁻¹ ∫ t in 0..T, exp (t u i)` have modulus at most `1`. -/
theorem norm_average_integral_cexp_le_one (u T : ℝ) :
    ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (↑(t * u) * Complex.I)‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact inv_mul_le_one_of_le₀ (by simpa using norm_integral_cexp_le u 0 T) (abs_nonneg T)

/-- For `u ≠ 0` the interval integral `∫ t in a..b, exp (t u i)` has modulus at most `2 / |u|`,
uniformly in `a` and `b`. -/
theorem norm_integral_cexp_le_of_ne_zero {u : ℝ} (hu : u ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (↑(t * u) * Complex.I)‖ ≤ 2 / |u| := by
  have hc : (u : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hu) Complex.I_ne_zero
  have h : ∫ t in a..b, Complex.exp (↑(t * u) * Complex.I) =
      (Complex.exp (↑(b * u) * Complex.I) - Complex.exp (↑(a * u) * Complex.I)) /
        (u * Complex.I) := by
    simp_rw [show ∀ t : ℝ, (↑(t * u) : ℂ) * Complex.I = u * Complex.I * t from fun t ↦ by
      push_cast; ring]
    rw [integral_exp_mul_complex hc]
  rw [h, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact (norm_sub_le _ _).trans (by simp_rw [Complex.norm_exp_ofReal_mul_I]; norm_num)

open Filter Topology in
/-- The averages `T⁻¹ ∫ t in 0..T, exp (t u i)` tend to `1` at `u = 0` and to `0` elsewhere as
`T → ∞`. -/
theorem tendsto_average_integral_cexp (u : ℝ) :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (↑(t * u) * Complex.I))
      atTop (𝓝 (({0} : Set ℝ).indicator 1 u)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with T hT
    simp [hT]
  · rw [Set.indicator_of_notMem (by simpa using hu)]
    refine squeeze_zero_norm' ?_ ((tendsto_inv_atTop_zero.const_mul (2 / |u|)).trans
      (by rw [mul_zero]))
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, mul_comm]
    gcongr
    exact norm_integral_cexp_le_of_ne_zero hu 0 T

/-- The binomial expansion of `cosᵏ θ exp (n θ i)` into the Fourier characters
`exp ((2m - k + n) θ i)`. -/
theorem cos_pow_mul_cexp (k : ℕ) (n : ℤ) (θ : ℝ) :
    (Real.cos θ : ℂ) ^ k * Complex.exp (n * θ * Complex.I) =
      ∑ m ∈ Finset.range (k + 1), (1 / 2 : ℂ) ^ k * k.choose m *
        Complex.exp (((2 * m - k + n : ℤ) : ℂ) * θ * Complex.I) := by
  have hcos : (Real.cos θ : ℂ) =
      (1 / 2) * (Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I)) := by
    rw [Complex.ofReal_cos, ← Complex.two_cos]
    ring
  rw [hcos, mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  calc (1 / 2 : ℂ) ^ k * (Complex.exp (m * (θ * Complex.I)) *
        Complex.exp ((k - m : ℕ) * (-θ * Complex.I)) * k.choose m) *
        Complex.exp (n * θ * Complex.I)
      = (1 / 2 : ℂ) ^ k * k.choose m * Complex.exp (m * (θ * Complex.I) +
          (k - m : ℕ) * (-θ * Complex.I) + n * θ * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_add]
        ring
    _ = _ := by
        congr 3
        push_cast [hmk]
        ring

/-- The integral `∫ θ in -π..π, cosᵏ θ exp (n θ i)`, which is `2π` times the `n`-th Fourier
coefficient of the even function `cosᵏ`, read off the binomial expansion `cos_pow_mul_cexp` by
orthogonality of the characters. -/
theorem integral_cos_pow_mul_cexp (k : ℕ) (n : ℤ) :
    ∫ θ in -Real.pi..Real.pi, (Real.cos θ : ℂ) ^ k * Complex.exp (n * θ * Complex.I) =
      ∑ m ∈ Finset.range (k + 1),
        (1 / 2 : ℂ) ^ k * k.choose m * if 2 * m - k + n = 0 then 2 * (Real.pi : ℂ) else 0 := by
  simp_rw [cos_pow_mul_cexp]
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (by fun_prop : Continuous fun θ : ℝ => (1 / 2 : ℂ) ^ k * k.choose m *
      Complex.exp (((2 * m - k + n : ℤ) : ℂ) * θ * Complex.I)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_cexp_intCast_mul_mul_I]

/-- The Wallis integral over a quarter period: `∫ x in 0..π/2, sin²ⁿ x = (π/2) (1/2)ₙ / n!`, where
`(1/2)ₙ = (1/2)(3/2)⋯(n - 1/2)` is the rising factorial. This is the form in which it enters
hypergeometric series. -/
theorem integral_sin_pow_even_eq_ascPochhammer (n : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x ^ (2 * n) =
      Real.pi / 2 * ((ascPochhammer ℝ n).eval (1 / 2) / n !) := by
  have hprod : ∏ i ∈ Finset.range n, (2 * (i : ℝ) + 1) / (2 * i + 2) =
      (ascPochhammer ℝ n).eval (1 / 2) / n ! := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ascPochhammer_succ_eval, Nat.factorial_succ]
      push_cast
      field_simp
      ring
  -- the substitution `x ↦ π - x` shows that both halves of `[0, π]` contribute equally
  have hsymm : ∫ x in Real.pi / 2..Real.pi, Real.sin x ^ (2 * n) =
      ∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x ^ (2 * n) := by
    have := intervalIntegral.integral_comp_sub_left (fun x => Real.sin x ^ (2 * n)) Real.pi
      (a := 0) (b := Real.pi / 2)
    simp only [Real.sin_pi_sub, sub_zero] at this
    rw [this]
    ring_nf
  have hint (u v : ℝ) :
      IntervalIntegrable (fun x => Real.sin x ^ (2 * n)) MeasureTheory.volume u v :=
    (Real.continuous_sin.pow _).intervalIntegrable u v
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 (Real.pi / 2))
    (hint (Real.pi / 2) Real.pi)
  rw [hsymm, integral_sin_pow_even, hprod] at hadd
  linarith

/-- The integral of `x ^ n` against the linear weight `x - p` vanishing at `p`, over `[p, r]`, as
a binomial sum. -/
theorem integral_pow_mul_sub (p r : ℝ) (n : ℕ) :
    ∫ x in p..r, x ^ n * (x - p) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) / (k + 2) * p ^ (n - k) * (r - p) ^ (k + 2) := by
  have hexp (x : ℝ) : x ^ n * (x - p) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ (n - k) * (x - p) ^ (k + 1) := by
    conv_lhs => rw [show x = (x - p) + p by ring, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (k + 1)), integral_pow, sub_self,
    zero_pow (Nat.succ_ne_zero _)]
  push_cast
  field_simp
  ring

/-! ### Integrands depending only on `sin² θ`

A function of the form `θ ↦ G (sin θ ^ 2)` is even and `π`-periodic, which gives oddness and
quasi-periodicity of its integral from `0`. -/

/-- The integral from `0` of an integrand depending only on `sin² θ` is odd in its upper limit. -/
theorem integral_comp_sin_sq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℝ → E)
    (x : ℝ) :
    ∫ θ in (0 : ℝ)..-x, G (Real.sin θ ^ 2) = -∫ θ in (0 : ℝ)..x, G (Real.sin θ ^ 2) :=
  intervalIntegral.integral_zero_neg_of_even (g := fun θ ↦ G (Real.sin θ ^ 2))
    (.of_forall fun θ ↦ by simp only [Real.sin_neg, neg_sq]) x

open MeasureTheory in
/-- **Quasi-periodicity** of the integral from `0` of an integrand depending only on
`sin² θ`: adding `n` half-turns to the upper limit adds `2 n` times the integral over
`[0, π/2]`. -/
theorem integral_comp_sin_sq_add_int_mul_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E)
    (hG : IntervalIntegrable (fun θ ↦ G (Real.sin θ ^ 2)) volume 0 (Real.pi / 2)) (x : ℝ) (n : ℤ) :
    ∫ θ in (0 : ℝ)..x + n * Real.pi, G (Real.sin θ ^ 2) =
      (∫ θ in (0 : ℝ)..x, G (Real.sin θ ^ 2)) +
        (2 * (n : ℝ)) • ∫ θ in (0 : ℝ)..Real.pi / 2, G (Real.sin θ ^ 2) :=
  Function.Periodic.intervalIntegral_add_int_mul_eq_add_of_even
    (f := fun θ ↦ G (Real.sin θ ^ 2))
    (fun θ ↦ by simp only [Real.sin_add_pi, neg_sq])
    (.of_forall fun θ ↦ by simp only [Real.sin_neg, neg_sq]) hG 0 x n

/-- The integral from `0` to `n π` of an integrand depending only on `sin² θ` is `2 n` times its
integral over `[0, π/2]`, without any integrability assumption. -/
theorem integral_comp_sin_sq_int_mul_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E) (n : ℤ) :
    ∫ θ in (0 : ℝ)..n * Real.pi, G (Real.sin θ ^ 2) =
      (2 * (n : ℝ)) • ∫ θ in (0 : ℝ)..Real.pi / 2, G (Real.sin θ ^ 2) := by
  simpa only [zero_add] using Function.Periodic.intervalIntegral_add_int_mul_eq_of_even
    (f := fun θ ↦ G (Real.sin θ ^ 2)) (fun θ ↦ by simp only [Real.sin_add_pi, neg_sq])
    (.of_forall fun θ ↦ by simp only [Real.sin_neg, neg_sq]) 0 n

/-- For `S < -1`, the integral of `(r + s) ^ S` over `[0, β]` is at most `r ^ (S + 1) / -(S + 1)`,
uniformly in `β`. -/
theorem integral_add_rpow_le_of_lt_neg_one {r β S : ℝ} (hr : 0 < r) (hS : S < -1) :
    ∫ s in (0 : ℝ)..β, (r + s) ^ S ≤ r ^ (S + 1) / -(S + 1) := by
  have h := integral_sub_rpow_le_of_lt_neg_one (a := 0) (b := r + β) (c := r) hS hr
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ S) (r + β)] at h
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ S) r]
  convert h using 2 <;> ring

/-- For any `a b : ℝ` and `z : ℂ` such that `(u : ℂ) + z ∈ Complex.slitPlane` for all `u` in
`Set.uIcc a b`, `∫ u in a..b, Complex.log (u + z) = ((z + b) * log (z + b) - (z + b)) -
((z + a) * log (z + a) - (z + a))`. -/
theorem integral_log_ofReal_add {a b : ℝ} {z : ℂ}
    (h : ∀ u ∈ Set.uIcc a b, (u : ℂ) + z ∈ Complex.slitPlane) :
    ∫ u in a..b, Complex.log ((u : ℂ) + z) =
      ((z + b) * Complex.log (z + b) - (z + b)) - ((z + a) * Complex.log (z + a) - (z + a)) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + z) * Complex.log ((t : ℂ) + z) - ((t : ℂ) + z))
        (Complex.log ((u : ℂ) + z)) u := by
    intro u hu
    have hmem : (u : ℂ) + z ∈ Complex.slitPlane := h u hu
    have hlin := TauCeti.hasDerivAt_ofReal_add u z
    refine ((hlin.mul ((Complex.hasDerivAt_log hmem).comp u hlin)).sub hlin).congr_deriv ?_
    simp [mul_inv_cancel₀ (Complex.slitPlane_ne_zero hmem)]
  have hcont : ContinuousOn (fun u : ℝ ↦ Complex.log ((u : ℂ) + z)) (Set.uIcc a b) := by
    intro u hu
    have hd := (Complex.hasDerivAt_log (h u hu)).comp u (TauCeti.hasDerivAt_ofReal_add u z)
    exact hd.continuousAt.continuousWithinAt
  simpa [add_comm] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Fundamental theorem of calculus for `t ↦ (z₀ + t * d)⁻¹ * d` along a real segment mapped into
`Complex.slitPlane` after rotation by a constant `u`. -/
theorem integral_inv_linear_mul_eq_log_sub {u z₀ d : ℂ} {a₀ b₀ : ℝ}
    (hslit : ∀ t ∈ Set.uIcc a₀ b₀, u * (z₀ + (t : ℂ) * d) ∈ Complex.slitPlane) :
    ∫ t in a₀..b₀, (z₀ + (t : ℂ) * d)⁻¹ * d =
      Complex.log (u * (z₀ + (b₀ : ℂ) * d)) - Complex.log (u * (z₀ + (a₀ : ℂ) * d)) := by
  have hu : u ≠ 0 :=
    (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hslit a₀ Set.left_mem_uIcc))).1
  have heq : (fun t : ℝ => (u * d) / (u * (z₀ + (t : ℂ) * d))) =
      fun t : ℝ => (z₀ + (t : ℂ) * d)⁻¹ * d :=
    funext fun t => by rw [mul_div_mul_left _ _ hu, div_eq_inv_mul]
  have hint : IntervalIntegrable (fun t : ℝ => (z₀ + (t : ℂ) * d)⁻¹ * d)
      MeasureTheory.volume a₀ b₀ :=
    ContinuousOn.intervalIntegrable fun t ht =>
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.inv₀
        (mul_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hslit t ht))).2).mul
          continuousAt_const).continuousWithinAt
  simpa only [heq] using TauCeti.Contour.integral_deriv_div_eq_log_sub_log
    (f := fun t : ℝ => u * (z₀ + (t : ℂ) * d)) (f' := fun _ => u * d) (P := ∅)
    Set.countable_empty (by fun_prop)
    (fun t _ => by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add z₀).const_mul u)
    hslit (heq.symm ▸ hint)

open MeasureTheory Set in
/-- The integral of `t⁻²` over the tails `|t| > T` of the real line is `2/T`. At `T = 0` the
integrand is not integrable and both sides are `0`. -/
theorem integral_lt_abs_inv_sq {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in {t : ℝ | T < |t|}, (t ^ 2)⁻¹ = 2 / T := by
  rcases hT.eq_or_lt with rfl | hT
  · rw [div_zero]
    refine integral_undef fun h ↦ ?_
    have hsub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | 0 < |t|} := fun t ht ↦ abs_pos.mpr ht.1.ne'
    have h' : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioo 0 1) :=
      (IntegrableOn.mono_set h hsub).congr_fun
        (fun t ht ↦ by rw [Real.rpow_neg ht.1.le, Real.rpow_two]) measurableSet_Ioo
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h'
    norm_num at this
  have hS : MeasurableSet {t : ℝ | T < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hind : ({t : ℝ | T < |t|}.indicator fun t ↦ (t ^ 2)⁻¹) =
      fun t ↦ (Ioi T).indicator (fun u ↦ (u ^ 2)⁻¹) |t| := by
    ext t
    by_cases h : T < |t| <;> simp [indicator, h, sq_abs]
  have hpow : ∫ u in Ioi T, (u ^ 2)⁻¹ = ∫ u in Ioi T, u ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : T < u) ↦ by
      rw [Real.rpow_neg (hT.trans hu).le, Real.rpow_two]
  rw [← integral_indicator hS, hind, integral_comp_abs, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right hT.le, hpow, integral_Ioi_rpow_of_lt (by norm_num) hT]
  norm_num [Real.rpow_neg_one]
  ring

open Set in
/-- The integral of `(σ + |t|)⁻¹` over `[-T, T]` is `2 log(1 + T/σ)`, provided the integrand has
no pole there, that is `0 ∉ [[σ, σ + T]]` (for instance `σ > 0`). -/
theorem integral_inv_add_abs {σ T : ℝ} (hσ : (0 : ℝ) ∉ uIcc σ (σ + T)) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, (σ + |t|)⁻¹ = 2 * Real.log (1 + T / σ) := by
  have hσ0 : σ ≠ 0 := fun h ↦ hσ (h ▸ left_mem_uIcc)
  have hc : ContinuousOn (fun t : ℝ ↦ (σ + |t|)⁻¹) (uIcc (-T) T) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht h ↦ hσ <| by
      rw [uIcc_of_le (by linarith : -T ≤ T)] at ht
      rw [uIcc_of_le (by linarith : σ ≤ σ + T), ← h]
      exact ⟨by linarith [abs_nonneg t], by linarith [abs_le.2 ht]⟩
  have h0 : (0 : ℝ) ∈ uIcc (-T) T := mem_uIcc.2 (Or.inl ⟨by linarith, hT⟩)
  have hpos : ∫ t in (0 : ℝ)..T, (σ + |t|)⁻¹ = Real.log (1 + T / σ) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (σ + t)⁻¹) fun t ht ↦ by
        rw [uIcc_of_le hT] at ht; simp [abs_of_nonneg ht.1],
      intervalIntegral.integral_comp_add_left (fun t ↦ t⁻¹) σ, add_zero, integral_inv hσ]
    congr 1
    field_simp
  have hneg : ∫ t in (-T)..0, (σ + |t|)⁻¹ = ∫ t in (0 : ℝ)..T, (σ + |t|)⁻¹ := by
    simpa [abs_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := T) fun t ↦ (σ + |t|)⁻¹).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable.mono_set (uIcc_subset_uIcc left_mem_uIcc h0))
    (hc.intervalIntegrable.mono_set (uIcc_subset_uIcc h0 right_mem_uIcc)), hneg, hpos]
  ring

/-- For `r > 0` the function `t ↦ (r + |t - z|)⁻¹` is interval integrable on every interval. -/
theorem intervalIntegrable_inv_add_abs_sub {r : ℝ} (hr : 0 < r) (z a b : ℝ) :
    IntervalIntegrable (fun t ↦ (r + |t - z|)⁻¹) MeasureTheory.volume a b :=
  (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).intervalIntegrable _ _

open Set in
/-- For `r > 0` and `a ≤ z ≤ b`, the integral of `(r + |t - z|)⁻¹` over `[a, b]`, split at `z`,
is `log ((r + (z - a)) / r) + log ((r + (b - z)) / r)`. -/
theorem integral_inv_add_abs_sub {r z a b : ℝ} (hr : 0 < r) (ha : a ≤ z) (hb : z ≤ b) :
    ∫ t in a..b, (r + |t - z|)⁻¹ =
      Real.log ((r + (z - a)) / r) + Real.log ((r + (b - z)) / r) := by
  have hi := intervalIntegrable_inv_add_abs_sub hr z
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := z) (hi a z) (hi z b)]
  -- Below `z` the integrand is `(r + (z - t))⁻¹`, above it `(r + (t - z))⁻¹`; substituting
  -- `s = r + (z - t)`, respectively `s = r + (t - z)`, gives integrals of `s⁻¹`.
  have h₁ : ∫ t in a..z, (r + |t - z|)⁻¹ = ∫ s in r..r + (z - a), s⁻¹ := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (r + (z - t))⁻¹) fun t ht ↦ by
      rw [uIcc_of_le ha] at ht
      simp [abs_of_nonpos (sub_nonpos.2 ht.2)]]
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ (r + s)⁻¹),
      intervalIntegral.integral_comp_add_left (fun s ↦ s⁻¹)]
    simp
  have h₂ : ∫ t in z..b, (r + |t - z|)⁻¹ = ∫ s in r..r + (b - z), s⁻¹ := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (r + (t - z))⁻¹) fun t ht ↦ by
      rw [uIcc_of_le hb] at ht
      simp [abs_of_nonneg (sub_nonneg.2 ht.1)]]
    rw [intervalIntegral.integral_comp_sub_right (fun s ↦ (r + s)⁻¹),
      intervalIntegral.integral_comp_add_left (fun s ↦ s⁻¹)]
    simp
  rw [h₁, h₂, integral_inv_of_pos hr (by linarith), integral_inv_of_pos hr (by linarith)]

open Real Set in
/-- The integral of `(t - c)⁻¹` over any interval avoiding `c` is `log |b - c| - log |a - c|`. -/
theorem integral_sub_inv {a b c : ℝ} (hc : c ∉ uIcc a b) :
    ∫ t in a..b, (t - c)⁻¹ = log |b - c| - log |a - c| := by
  have h0 : (0 : ℝ) ∉ uIcc (a - c) (b - c) := fun h ↦ hc <| by
    rcases mem_uIcc.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u⁻¹) c, integral_inv h0,
    log_div (fun h ↦ h0 (h ▸ right_mem_uIcc)) (fun h ↦ h0 (h ▸ left_mem_uIcc)),
    log_abs, log_abs]

open Set _root_.intervalIntegral in
/-- The reciprocal-square kernel with a linear argument integrates to
`(d - c) / ((a + c * r) * (a + d * r))` whenever `a + t * r` does not vanish on `[[c, d]]`,
that is, `0 ∉ [[a + c * r, a + d * r]]`. Includes `r = 0` and reversed limits. -/
theorem integral_one_div_add_mul_sq {a c d r : ℝ} (h : (0 : ℝ) ∉ uIcc (a + c * r) (a + d * r)) :
    ∫ t : ℝ in c..d, 1 / (a + t * r) ^ 2 = (d - c) / ((a + c * r) * (a + d * r)) := by
  have hc : a + c * r ≠ 0 := fun h0 ↦ h (h0 ▸ left_mem_uIcc)
  have hd : a + d * r ≠ 0 := fun h0 ↦ h (h0 ▸ right_mem_uIcc)
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [mul_zero, add_zero, integral_const, smul_eq_mul, sq]
    field_simp
  · rw [integral_comp_mul_right (fun u : ℝ ↦ 1 / (a + u) ^ 2) hr,
      integral_comp_add_left (fun u : ℝ ↦ 1 / u ^ 2) a, smul_eq_mul]
    simp_rw [one_div, ← zpow_natCast, ← zpow_neg]
    rw [integral_zpow (Or.inr ⟨by norm_num, h⟩)]
    simp only [Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat,
      show (-2 : ℤ) + 1 = -1 by decide, show (-2 : ℝ) + 1 = -1 by norm_num, zpow_neg_one]
    have hc' : a + r * c ≠ 0 := by rwa [mul_comm]
    have hd' : a + r * d ≠ 0 := by rwa [mul_comm]
    field_simp [hc, hd, hc', hd', hr]
    ring

end TauCeti

namespace intervalIntegral

open MeasureTheory Set in
/-- The moments with denominator `c - x` are integrable on any interval avoiding `c`. -/
theorem intervalIntegrable_pow_div_const_sub {a b c : ℝ} {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] (n : ℕ) (hc : c ∉ uIcc a b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ n / (c - x)) μ a b := by
  apply ContinuousOn.intervalIntegrable
  refine (continuous_pow n).continuousOn.div (continuous_const.sub continuous_id).continuousOn ?_
  exact fun x hx ↦ sub_ne_zero.mpr (ne_of_mem_of_not_mem hx hc).symm

open Real Set in
/-- The zeroth moment with denominator `c - x`, on either side of the pole. -/
theorem integral_pow_zero_div_const_sub {a b c : ℝ} (hc : c ∉ uIcc a b) :
    (∫ x in a..b, x ^ 0 / (c - x)) = log |a - c| - log |b - c| := by
  simp only [pow_zero, one_div, ← neg_sub _ c, inv_neg]
  rw [integral_neg, TauCeti.integral_sub_inv hc, neg_sub]

open Set in
/-- The next moment with denominator `c - x` is `c` times the current one less the
corresponding monomial integral. The endpoints need not be ordered. -/
theorem integral_pow_succ_div_const_sub {a b c : ℝ} (n : ℕ) (hc : c ∉ uIcc a b) :
    (∫ x in a..b, x ^ (n + 1) / (c - x)) =
      c * (∫ x in a..b, x ^ n / (c - x)) - (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) := by
  rw [← integral_pow, ← integral_const_mul,
    ← integral_sub ((intervalIntegrable_pow_div_const_sub n hc).const_mul c)
      (intervalIntegrable_pow n)]
  apply integral_congr
  intro x hx
  have h : c - x ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hx hc).symm
  simp only [pow_succ]
  field_simp
  ring

end intervalIntegral

namespace Real

/-- The integral of the Poisson kernel `η / ((t - x)² + η²)` over `[a, b]` is a difference of
arctangents: a translate of Mathlib's `integral_div_sq_add_sq`. For `η = 0` both sides vanish. -/
theorem integral_div_sub_sq_add_sq (a b t η : ℝ) :
    ∫ x in a..b, η / ((t - x) ^ 2 + η ^ 2) = arctan ((b - t) / η) - arctan ((a - t) / η) := by
  simp_rw [← neg_sub _ t, neg_sq, add_comm _ (η ^ 2)]
  rw [intervalIntegral.integral_comp_sub_right (fun x => η / (η ^ 2 + x ^ 2)),
    integral_div_sq_add_sq]

open Filter Topology in
/-- As its height tends to zero from above, the normalized upper-half-plane Poisson kernel
has limiting mass `(sign (b - x) - sign (a - x)) / 2` on the oriented interval from `a` to `b`. -/
theorem tendsto_intervalIntegral_upperHalfPlanePoissonKernel (a b x : ℝ) :
    Tendsto (fun η : ℝ ↦ π⁻¹ * ∫ t in a..b, η / ((x - t) ^ 2 + η ^ 2))
      (𝓝[>] 0) (𝓝 ((sign (b - x) - sign (a - x)) / 2)) := by
  simp_rw [integral_div_sub_sq_add_sq]
  convert ((tendsto_arctan_div_nhdsGT_zero (b - x)).sub
    (tendsto_arctan_div_nhdsGT_zero (a - x))).const_mul π⁻¹ using 2
  field_simp

open Set intervalIntegral in
/-- The reciprocal-square kernel has an elementary integral on each interval avoiding its pole:
`∫ t in 0..b, 1 / (a + t)² = a⁻¹ - (a + b)⁻¹` when `a + t` does not vanish on `[[0, b]]`, that
is, when `0 ∉ [[a, a + b]]`. -/
theorem integral_one_div_add_sq {a b : ℝ} (h : (0 : ℝ) ∉ uIcc a (a + b)) :
    ∫ t : ℝ in 0..b, 1 / (a + t) ^ 2 = a⁻¹ - (a + b)⁻¹ := by
  have ha : a ≠ 0 := fun h0 ↦ h (h0 ▸ left_mem_uIcc)
  have hab : a + b ≠ 0 := fun h0 ↦ h (h0 ▸ right_mem_uIcc)
  have h1 := TauCeti.integral_one_div_add_mul_sq (a := a) (c := 0) (d := b) (r := 1)
    (by simpa using h)
  simp only [mul_one, add_zero, sub_zero] at h1
  rw [h1, inv_sub_inv ha hab, add_sub_cancel_left]

end Real

namespace Complex

/-- Termwise integration of the exponential series `e^{z cos θ} = ∑ₖ zᵏ cosᵏ θ / k!` against the
Fourier character `exp (n θ i)` over `[-π, π]`, for a complex coefficient `z`. -/
theorem hasSum_integral_exp_mul_cos_mul_cexp (z : ℂ) (n : ℤ) :
    HasSum (fun k : ℕ => z ^ k / k ! *
        ∫ θ in -Real.pi..Real.pi, (Real.cos θ : ℂ) ^ k * exp (n * θ * I))
      (∫ θ in -Real.pi..Real.pi, exp (z * Real.cos θ) * exp (n * θ * I)) := by
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => ‖z‖ ^ k / k !)
    (fun k => by fun_prop) (fun k => MeasureTheory.ae_of_all _ fun θ _ => ?_)
    (MeasureTheory.ae_of_all _ fun _ _ => Real.summable_pow_div_factorial ‖z‖)
    intervalIntegrable_const (MeasureTheory.ae_of_all _ fun θ _ => ?_)
  · have harg : (n : ℂ) * θ * I = ((n * θ : ℝ) : ℂ) * I := by
      push_cast
      ring
    have hexp : ‖exp (n * θ * I)‖ = 1 := by
      rw [harg, norm_exp_ofReal_mul_I]
    have hcos : ‖(Real.cos θ : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one θ
    rw [norm_mul, norm_mul, hexp, mul_one, norm_div, norm_pow, norm_natCast, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hcos)
  · have h := (NormedSpace.expSeries_div_hasSum_exp (z * Real.cos θ)).mul_right
      (exp (n * θ * I))
    rw [← exp_eq_exp_ℂ] at h
    convert h using 2 with k
    ring

/-- The series of `∫ θ in -π..π, e^{z cos θ} exp (n θ i)` for an integer `n` and complex `z`:
it is `∑ₗ 2π (z / 2) ^ (2 l + |n|) / (l! (l + |n|)!)`, which for real `z` is the series of
`2π I_{|n|}(z)`. Of the termwise integrals in `hasSum_integral_exp_mul_cos_mul_cexp`, evaluated by
`TauCeti.integral_cos_pow_mul_cexp`, only those of the exponents `k = 2 l + |n|` survive. -/
theorem hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp (z : ℂ) (n : ℤ) :
    HasSum (fun l : ℕ => 2 * Real.pi * ((z / 2) ^ (2 * l + n.natAbs) / (l ! * (l + n.natAbs)!)))
      (∫ θ in -Real.pi..Real.pi, exp (z * Real.cos θ) * exp (n * θ * I)) := by
  wlog hn : 0 ≤ n generalizing n
  · convert this (-n) (by omega) using 1
    · simp only [Int.natAbs_neg]
    · have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun θ : ℝ => exp (z * Real.cos θ) * exp (((-n : ℤ) : ℂ) * θ * I))
      rw [neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [Real.cos_neg, ofReal_neg, Int.cast_neg, neg_mul, mul_neg, neg_neg]
  lift n to ℕ using hn
  rw [Int.natAbs_natCast]
  have h := hasSum_integral_exp_mul_cos_mul_cexp z n
  simp only [TauCeti.integral_cos_pow_mul_cexp] at h
  rw [Int.cast_natCast] at h
  -- Only the exponents `k = 2 l + n` contribute.
  have hz : ∀ k ∉ Set.range (fun l : ℕ => 2 * l + n),
      z ^ k / k ! * (∑ m ∈ Finset.range (k + 1), (1 / 2 : ℂ) ^ k * k.choose m *
        if 2 * (m : ℤ) - k + n = 0 then 2 * (Real.pi : ℂ) else 0) = 0 := by
    intro k hk
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    rw [ite_eq_right fun hm => hk ⟨m, by dsimp only; omega⟩, mul_zero]
  have hinj : Function.Injective fun l : ℕ => 2 * l + n := fun a b hab => by simpa using hab
  rw [← hinj.hasSum_iff hz] at h
  -- At `k = 2 l + n` only `m = l` contributes.
  convert h using 1
  ext l
  dsimp only [Function.comp_apply]
  rw [Finset.sum_eq_single l (fun m _ hm => by rw [ite_eq_right (by omega), mul_zero])
    (fun hl => absurd (Finset.mem_range.mpr (by omega)) hl), ite_eq_left (by push_cast; ring)]
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ 2 * l + n)
  rw [show 2 * l + n - l = l + n by omega] at hfac
  have hc : ((2 * l + n).choose l : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [← hfac, div_pow]
  push_cast
  field_simp
  rw [mul_assoc, ← mul_pow]
  norm_num

end Complex
