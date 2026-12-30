/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# The local parameter under translation, period rescaling, and differentiation

Identities for the local parameter `𝕢 h z = exp (2 π I z / h)` at a cusp: translating
the argument multiplies by an exponential, so that `𝕢 h` has period `h`, for positive width
`‖𝕢 h z‖ ≤ e^{-2π A / h}` exactly when `A ≤ Im z` (at width one, `‖exp (2 π I τ)‖ < 1` exactly
on the upper half-plane), the `m`-th power of the local parameter at
period `m * h` is the local parameter at period `h`, the values at the integer offsets `b < p`
satisfy the roots-of-unity orthogonality relation for every integer frequency, the parameter
differentiates to itself times `2πi/h`, and the logarithmic derivative of any periodic
function of nonzero width `h` factors through its cusp function along the parameter.

## Main declarations

* `TauCeti.Periodic.analyticAt_invQParam`, `invQParam_qParam_eventuallyEq`, and
  `analyticAt_of_comp_invQParam`: the logarithmic cusp coordinate is an analytic local
  inverse of the exponential cusp coordinate on the slit plane.
* `TauCeti.Periodic.analyticAt_cuspFunction_iff`: a raw complex function is analytic at its
  logarithmic lift exactly when its cusp function is analytic at the slit-plane point.

* `TauCeti.Periodic.qParam_zpow`: `𝕢 h z ^ n = exp (2 π I n z / h)`.
* `TauCeti.Periodic.qParam_sub`: `𝕢 h (z - j) = 𝕢 h z * exp (-2 π I j / h)`.
* `TauCeti.Periodic.qParam_add`: `𝕢 h (z + w) = 𝕢 h z * 𝕢 h w`.
* `TauCeti.Periodic.periodic_qParam`: the parameter `𝕢 h` has period `h`.
* `TauCeti.Periodic.qParam_add_half`: translation by half a period negates the parameter.
* `TauCeti.Periodic.qParam_add_mul_I_zpow`: along the vertical ray from `z`, the integer powers
  of the local parameter acquire the factor `e^{-2πmt/h}`; this decays when `h > 0` and `m > 0`.
* `TauCeti.Periodic.norm_qParam_le_iff`: for positive width `h`,
  `‖𝕢 h z‖ ≤ e^{-2π A / h}` iff `A ≤ Im z`, the non-strict companion of Mathlib's
  `Function.Periodic.norm_qParam_lt_iff`.
* `TauCeti.Periodic.norm_qParam_mul`: `‖𝕢 h (s * z)‖ = e^{-2π (Re s Im z + Im s Re z) / h}`.
* `TauCeti.Periodic.qParam_intCast_add_mul`: `𝕢 h ((k + s) * z) = 𝕢 h (s * z) * 𝕢 h z ^ k`.
* `TauCeti.Periodic.norm_qParam_ofReal_mul_le_exp`,
  `TauCeti.Periodic.norm_qParam_ofReal_mul_le_exp_max`: bounds for `‖𝕢 h (α * z)‖`, `α` real, on a
  half-plane `y₀ ≤ Im z` (for `0 ≤ α` and `0 ≤ h`) and on a strip `y₀ ≤ Im z ≤ y₁`.
* `TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_natCast_mul_div`,
  `TauCeti.Periodic.exp_two_pi_mul_I_mul_natCast_mul_I_mul_div`: the `n`-th term
  `exp (2 π I n z / h)` of a `q`-series has norm `e^{-2π n Im z / h}`, and on the imaginary axis
  `z = I t` it is the real number `e^{-2π n t / h}`.
* `TauCeti.Periodic.qParam_nat_mul_pow`: `𝕢 (m * h) z ^ m = 𝕢 h z` for `m ≠ 0`.
* `TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_zpow`: `exp (π I t z) = 𝕢 h z ^ m` when
  `h t = 2 m` with `m ∈ ℤ` and `h ≠ 0`.
* `TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_le_iff`,
  `TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff`,
  `TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff`: the width-one and width-two cases of the
  norm criteria, `‖exp (2 π I τ)‖ ≤ e^{-2π t}` iff `t ≤ Im τ`, and `‖exp (2 π I τ)‖ < 1`, or
  `‖exp (π I τ)‖ < 1`, iff `0 < Im τ`.
* `TauCeti.Periodic.norm_exp_pi_mul_I_mul`, `TauCeti.Periodic.norm_exp_pi_mul_I_mul_sq_lt_one`:
  `‖exp (π I τ)‖ = e^{-π Im τ}`, and `‖exp (π I τ) ^ 2‖ < 1` for `0 < Im τ`.
* `TauCeti.Periodic.sum_qParam_natCast_zpow`: the roots-of-unity orthogonality relation
  `∑_{b < p} 𝕢 p b ^ m = if p ∣ m then p else 0` for `m ∈ ℤ`.
* `TauCeti.Periodic.hasDerivAt_qParam` (with `deriv_qParam`): the `q`-parameter
  differentiates to itself times `2πi/h`.
* `TauCeti.Periodic.deriv_eq_deriv_cuspFunction_mul_deriv_qParam`: the chain rule for the
  derivative of a periodic function of nonzero width through its cusp function.
* `TauCeti.Periodic.logDeriv_eq_logDeriv_cuspFunction_mul_deriv_qParam`: the same chain rule
  for the logarithmic derivative.

## References

* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft this file ports onto the current Mathlib pin.
-/

public section

open Complex
open scoped Real Topology

namespace TauCeti.Periodic

open Function.Periodic

local notation "𝕢" => Function.Periodic.qParam

variable {h : ℝ}

/-- An integer power of the local parameter `𝕢 h z` is `exp (2 π I n z / h)`. -/
theorem qParam_zpow (z : ℂ) (n : ℤ) : 𝕢 h z ^ n = exp (2 * π * I * n * z / h) := by
  rw [qParam, ← Complex.exp_intCast_mul]
  congr 1
  ring

/-- Translation by `j` in the argument of `qParam` corresponds to multiplication by
`exp (-2 π I j / h)`. -/
theorem qParam_sub (z j : ℂ) : 𝕢 h (z - j) = 𝕢 h z * exp (-2 * π * I * j / h) := by
  simp only [qParam, ← Complex.exp_add]
  ring_nf

/-- The local parameter turns a sum in its argument into a product. -/
theorem qParam_add (z w : ℂ) : 𝕢 h (z + w) = 𝕢 h z * 𝕢 h w := by
  simp only [qParam, ← Complex.exp_add]
  congr 1
  ring

/-- The cusp coordinates of opposite arguments multiply to one. -/
@[simp]
theorem qParam_neg_mul_self (z : ℂ) : 𝕢 h (-z) * 𝕢 h z = 1 := by
  rw [← qParam_add, neg_add_cancel]
  simp [Function.Periodic.qParam]

/-- The local parameter `𝕢 h` has period `h`. -/
theorem periodic_qParam (h : ℝ) : Function.Periodic (𝕢 h) h := fun z ↦ by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have : -2 * π * I * -(h : ℂ) / h = 2 * π * I := by
    field_simp [ofReal_ne_zero.mpr hh]
  rw [← sub_neg_eq_add, qParam_sub, this, exp_two_pi_mul_I, mul_one]

/-- Translating by half a period negates the local parameter. -/
theorem qParam_add_half (hh : h ≠ 0) (z : ℂ) :
    𝕢 h (z + (h : ℂ) / 2) = -𝕢 h z := by
  have he : 2 * π * I * (z + (h : ℂ) / 2) / h = 2 * π * I * z / h + π * I := by
    field_simp [Complex.ofReal_ne_zero.mpr hh]
  simp only [qParam, he, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Along the vertical ray from `z`, the integer powers of the local parameter acquire an
exponential factor: `𝕢 h (z + t I) ^ m = 𝕢 h z ^ m * e^{-2πmt/h}`. When `h > 0` and `m > 0`, this
factor decays exponentially as `t` increases. -/
theorem qParam_add_mul_I_zpow (z : ℂ) (t : ℝ) (m : ℤ) :
    𝕢 h (z + t * I) ^ m = 𝕢 h z ^ m * (Real.exp (-(2 * π * m / h * t)) : ℂ) := by
  rw [qParam_zpow, qParam_zpow, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * π * m * t / h) * I_sq

/-- For positive width `h`, the local parameter satisfies `‖𝕢 h z‖ ≤ e^{-2π A / h}` exactly when
`A ≤ Im z`: the non-strict companion of Mathlib's `Function.Periodic.norm_qParam_lt_iff`. -/
theorem norm_qParam_le_iff (hh : 0 < h) (A : ℝ) (z : ℂ) :
    ‖𝕢 h z‖ ≤ Real.exp (-2 * π * A / h) ↔ A ≤ z.im := by
  rw [norm_qParam, Real.exp_le_exp, div_le_div_iff_of_pos_right hh, mul_le_mul_left_of_neg]
  simpa using Real.pi_pos

/-- The norm of the local parameter at a complex multiple `s * z`: the real part of `s` scales
the height `Im z` and the imaginary part of `s` the horizontal coordinate `Re z`. -/
theorem norm_qParam_mul (h : ℝ) (s z : ℂ) :
    ‖𝕢 h (s * z)‖ = Real.exp (-2 * π * (s.re * z.im + s.im * z.re) / h) := by
  rw [norm_qParam, mul_im]

/-- Adding an integer to the exponent `s` of the shifted monomial `𝕢 h (s * z)` multiplies it by
the corresponding integer power of the local parameter. -/
theorem qParam_intCast_add_mul (k : ℤ) (s z : ℂ) :
    𝕢 h ((k + s) * z) = 𝕢 h (s * z) * 𝕢 h z ^ k := by
  rw [qParam_zpow, qParam, qParam, ← Complex.exp_add]
  congr 1
  ring

/-- For a nonnegative real exponent `α` and nonnegative width, the shifted monomial `𝕢 h (α * z)` is
bounded on the half-plane `y₀ ≤ Im z` by its modulus `e^{-2π α y₀ / h}` at height `y₀`. -/
theorem norm_qParam_ofReal_mul_le_exp (hh : 0 ≤ h) {α y₀ : ℝ} (hα : 0 ≤ α) {z : ℂ}
    (hz : y₀ ≤ z.im) : ‖𝕢 h (α * z)‖ ≤ Real.exp (-2 * π * (α * y₀) / h) := by
  rw [norm_qParam, im_ofReal_mul, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ hh
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hz hα]

/-- For a real exponent `α` of any sign, the shifted monomial `𝕢 h (α * z)` is bounded on the
horizontal strip `y₀ ≤ Im z ≤ y₁` by the larger of its moduli at the heights `y₀` and `y₁`. -/
theorem norm_qParam_ofReal_mul_le_exp_max (h α : ℝ) {y₀ y₁ : ℝ} {z : ℂ}
    (hz : z.im ∈ Set.Icc y₀ y₁) :
    ‖𝕢 h (α * z)‖ ≤ Real.exp (max (-2 * π * (α * y₀) / h) (-2 * π * (α * y₁) / h)) := by
  have hlin (y : ℝ) : -2 * π * (α * y) / h = -2 * π * α / h * y := by ring
  rw [norm_qParam, im_ofReal_mul, Real.exp_le_exp, hlin, hlin, hlin]
  rcases le_total 0 (-2 * π * α / h) with hc | hc
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hz.2 hc)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hz.1 hc)

/-- The `n`-th term `exp (2 π I n z / h)` of a `q`-series of width `h` has norm
`e^{-2π n Im z / h}`. -/
theorem norm_exp_two_pi_mul_I_mul_natCast_mul_div (n : ℕ) (h : ℝ) (z : ℂ) :
    ‖exp (2 * π * I * n * z / h)‖ = Real.exp (-(2 * π * n * z.im / h)) := by
  have he : exp (2 * π * I * n * z / h) = 𝕢 h (n * z) := by
    rw [qParam]
    congr 1
    ring
  rw [he, norm_qParam]
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
  congr 1
  ring

/-- On the imaginary axis `z = I t`, the `n`-th term `exp (2 π I n z / h)` of a `q`-series of
width `h` is the real number `e^{-2π n t / h}`. -/
theorem exp_two_pi_mul_I_mul_natCast_mul_I_mul_div (n : ℕ) (h t : ℝ) :
    exp (2 * π * I * n * (I * t) / h) = (Real.exp (-(2 * π * n * t / h)) : ℂ) := by
  rw [ofReal_exp]
  congr 1
  push_cast
  linear_combination (2 * π * n * t / h : ℂ) * I_mul_I

/-- The `m`-th power of the local parameter at period `m * h` is the local parameter at
period `h`. -/
theorem qParam_nat_mul_pow {m : ℕ} (hm : m ≠ 0) (z : ℂ) : 𝕢 (m * h) z ^ m = 𝕢 h z := by
  simp only [qParam, ← Complex.exp_natCast_mul, ofReal_mul, ofReal_natCast]
  rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm)]

/-- If `h t = 2 m` with `m ∈ ℤ` and `h ≠ 0`, then `exp (π I t z)` is the `m`-th power of the
local parameter `𝕢 h z = exp (2 π I z / h)`. This is how a term `exp (π I t z)` whose exponent
`t` lies in the lattice `(2 / h) ℤ` becomes an integer power of the local parameter. -/
theorem exp_pi_mul_I_mul_eq_qParam_zpow (hh : h ≠ 0) {t : ℝ} {m : ℤ} (ht : h * t = 2 * m)
    (z : ℂ) : exp (π * I * t * z) = 𝕢 h z ^ m := by
  rw [qParam_zpow]
  congr 1
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have ht' : (h : ℂ) * t = 2 * m := by exact_mod_cast ht
  rw [eq_div_iff hh']
  linear_combination (π * I * z) * ht'

/-- The local parameter at width two is `exp (π I z)`. -/
theorem exp_pi_mul_I_mul_eq_qParam_two (z : ℂ) : exp (π * I * z) = 𝕢 2 z := by
  simpa using exp_pi_mul_I_mul_eq_qParam_zpow
    (h := 2) (t := 1) (m := 1) (by norm_num) (by norm_num) z

/-- `‖exp (2 π I τ)‖ ≤ e^{-2π t}` exactly when `t ≤ Im τ`: the width-one case of
`TauCeti.Periodic.norm_qParam_le_iff`. -/
@[simp]
theorem norm_exp_two_pi_mul_I_mul_le_iff {t : ℝ} {τ : ℂ} :
    ‖exp (2 * π * I * τ)‖ ≤ Real.exp (-(2 * π * t)) ↔ t ≤ τ.im := by
  simpa [qParam] using norm_qParam_le_iff one_pos t τ

/-- The nome `exp (2 π I τ)` has norm less than `1` exactly on the upper half-plane: the
width-one case of `Function.Periodic.norm_qParam_lt_iff`. -/
@[simp]
theorem norm_exp_two_pi_mul_I_mul_lt_one_iff {τ : ℂ} :
    ‖exp (2 * π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  simpa [qParam] using norm_qParam_lt_iff one_pos 0 τ

/-- The square root `exp (π I τ)` of the nome has norm less than `1` exactly on the upper
half-plane: the width-two case of `Function.Periodic.norm_qParam_lt_iff`. -/
@[simp]
theorem norm_exp_pi_mul_I_mul_lt_one_iff {τ : ℂ} : ‖exp (π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  simpa [exp_pi_mul_I_mul_eq_qParam_two] using norm_qParam_lt_iff two_pos 0 τ

/-- The square root `exp (π I τ)` of the nome has norm `e^{-π Im τ}`. -/
theorem norm_exp_pi_mul_I_mul (τ : ℂ) : ‖exp (π * I * τ)‖ = Real.exp (-(π * τ.im)) := by
  rw [norm_exp]
  simp

/-- On the upper half-plane the nome `exp (π I τ) ^ 2 = exp (2 π I τ)`, in its squared spelling,
has norm less than `1`. -/
theorem norm_exp_pi_mul_I_mul_sq_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖exp (π * I * τ) ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (norm_exp_pi_mul_I_mul_lt_one_iff.2 hτ) two_ne_zero

/-- **Orthogonality of the `p`-th roots of unity**, in the local-parameter spelling: the
values `𝕢 p b = exp (2 π I b / p)` at the integer offsets `b < p` are the `p`-th roots of
unity, so summing their `m`-th powers, for any integer `m`, gives `p` when `p ∣ m` and `0`
otherwise.

This is the identity that makes a sum over the offsets `b < p` of a translated
`q`-expansion pick out the coefficients in the arithmetic progression `p ℕ`. -/
theorem sum_qParam_natCast_zpow {p : ℕ} (m : ℤ) :
    ∑ b ∈ Finset.range p, 𝕢 (p : ℝ) (b : ℂ) ^ m = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  -- Every value `𝕢 p b` is the `b`-th power of the primitive root `ζ = 𝕢 p 1`.
  have hζ : IsPrimitiveRoot (𝕢 (p : ℝ) 1) p := by
    simpa [qParam] using Complex.isPrimitiveRoot_exp p hp
  rw [← hζ.sum_zpow_pow_eq m, Fin.sum_univ_eq_sum_range (fun b ↦ (𝕢 (p : ℝ) 1 ^ m) ^ b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [qParam_zpow, qParam_zpow, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- The `q`-parameter differentiates to itself times `2πi/h`. For `h = 0` the parameter
is the constant `1`, whose derivative is genuinely `0` — the value the division junk
`2πi/0 = 0` also produces — so the statement is unconditional. -/
theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (𝕢 h) (𝕢 h z * (2 * π * I / h)) z := by
  simpa only [Function.Periodic.qParam, id_eq, mul_one] using!
    (((hasDerivAt_id z).const_mul (2 * (π : ℂ) * I)).div_const h).cexp

/-- The derivative of the `q`-parameter, in rewrite form. -/
@[simp]
theorem deriv_qParam (h : ℝ) (z : ℂ) : deriv (𝕢 h) z = 𝕢 h z * (2 * π * I / h) :=
  (hasDerivAt_qParam h z).deriv

/-- The chain rule for the derivative of a periodic function through its cusp function:
`deriv g` factors through `deriv (cuspFunction h g)` along the `q`-parameter, for nonzero
width `h`. The statement needs no differentiability: where `g` is not differentiable,
neither is the cusp function at `𝕢 h z` — the composition `cuspFunction h g ∘ 𝕢 h` is `g` —
so both derivatives take the junk value `0`. -/
theorem deriv_eq_deriv_cuspFunction_mul_deriv_qParam {g : ℂ → ℂ} (hh : h ≠ 0)
    (hg : Function.Periodic g h) (z : ℂ) :
    deriv g z = deriv (cuspFunction h g) (𝕢 h z) * deriv (𝕢 h) z := by
  have hfun : g = cuspFunction h g ∘ 𝕢 h :=
    funext fun w ↦ (eq_cuspFunction hh hg w).symm
  rcases em (DifferentiableAt ℂ g z) with hd | hd
  · conv_lhs => rw [hfun]
    exact deriv_comp z (differentiableAt_cuspFunction hh hg hd)
      (hasDerivAt_qParam h z).differentiableAt
  · have hnc : ¬DifferentiableAt ℂ (cuspFunction h g) (𝕢 h z) := fun hc ↦ hd <| by
      rw [hfun]
      exact hc.comp z (hasDerivAt_qParam h z).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnc, zero_mul]

/-- The chain rule for the logarithmic derivative of a periodic function through its
cusp function, for nonzero width `h`. It follows from
`deriv_eq_deriv_cuspFunction_mul_deriv_qParam` since `cuspFunction h g (𝕢 h z) = g z`. -/
theorem logDeriv_eq_logDeriv_cuspFunction_mul_deriv_qParam {g : ℂ → ℂ} (hh : h ≠ 0)
    (hg : Function.Periodic g h) (z : ℂ) :
    logDeriv g z = logDeriv (cuspFunction h g) (𝕢 h z) * deriv (𝕢 h) z := by
  rw [logDeriv_apply, logDeriv_apply, deriv_eq_deriv_cuspFunction_mul_deriv_qParam hh hg,
    eq_cuspFunction hh hg, mul_div_right_comm]

/-- The logarithmic cusp coordinate is analytic off its branch cut. -/
theorem analyticAt_invQParam {h : ℝ} {q : ℂ} (hq : q ∈ slitPlane) :
    AnalyticAt ℂ (invQParam h) q := by
  have ha : AnalyticAt ℂ ((fun _ : ℂ ↦ (h : ℂ) / (2 * π * I)) * Complex.log) q :=
    analyticAt_const.mul (analyticAt_clog hq)
  apply ha.congr
  exact Filter.Eventually.of_forall (fun z ↦ by simp only [Pi.mul_apply, invQParam])

/-- The exponential cusp coordinate locally inverts its logarithmic lift on the slit plane. -/
theorem invQParam_qParam_eventuallyEq {h : ℝ} (hh : h ≠ 0) {q : ℂ}
    (hq : q ∈ slitPlane) :
    (fun z ↦ invQParam h (qParam h z)) =ᶠ[𝓝 (invQParam h q)] id := by
  have hmul : (2 * π * I) * invQParam h q / h = Complex.log q := by
    simp only [invQParam]
    field_simp [Complex.ofReal_ne_zero.mpr hh]
  have hlim : Filter.Tendsto (fun z : ℂ ↦ (2 * π * I) * z / h)
      (𝓝 (invQParam h q)) (𝓝 (Complex.log q)) := by
    rw [← hmul]
    exact ((continuous_const.mul continuous_id).div_const (h : ℂ)).continuousAt.tendsto
  have hleft := Complex.expOpenPartialHomeomorph.eventually_left_inverse' hq
  filter_upwards [hlim.eventually hleft] with z hz
  -- The partial homeomorphism and its inverse coerce to exp and log. This definitional
  -- change exposes their eventual left-inverse identity before the linear rescaling.
  change Complex.log (Complex.exp ((2 * π * I) * z / h)) = (2 * π * I) * z / h at hz
  simp only [invQParam, qParam]
  rw [hz]
  simp only [id_eq]
  field_simp [Complex.ofReal_ne_zero.mpr hh]

/-- Analyticity of the logarithmic cusp pullback implies analyticity of the original germ. -/
theorem analyticAt_of_comp_invQParam {h : ℝ} (hh : h ≠ 0) {f : ℂ → ℂ} {q : ℂ}
    (hq : q ∈ slitPlane)
    (hf : AnalyticAt ℂ (f ∘ invQParam h) q) : AnalyticAt ℂ f (invQParam h q) := by
  have hqp : AnalyticAt ℂ (qParam h) (invQParam h q) :=
    differentiable_qParam.analyticAt _
  have hcomp := hf.comp_of_eq hqp (qParam_right_inv hh (slitPlane_ne_zero hq))
  apply hcomp.congr
  filter_upwards [invQParam_qParam_eventuallyEq hh hq] with z hz
  simp only [Function.comp_apply, hz, id_eq]

/-- Off the logarithmic branch cut, cusp analyticity is exactly analyticity of the lift. -/
theorem analyticAt_cuspFunction_iff {h : ℝ} (hh : h ≠ 0) {g : ℂ → ℂ} {q : ℂ}
    (hq : q ∈ slitPlane) :
    AnalyticAt ℂ (Function.Periodic.cuspFunction h g) q ↔
      AnalyticAt ℂ g (invQParam h q) := by
  have heq : Function.Periodic.cuspFunction h g =ᶠ[𝓝 q] g ∘ invQParam h := by
    filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hq)] with z hz
    exact Function.Periodic.cuspFunction_eq_of_ne_zero h g hz
  constructor
  · intro hg
    exact analyticAt_of_comp_invQParam hh hq (hg.congr heq)
  · intro hg
    exact (hg.comp (analyticAt_invQParam hq)).congr heq.symm

end TauCeti.Periodic

end
