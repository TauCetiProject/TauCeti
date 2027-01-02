/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.Normed.Ring.Sqrt

/-!
# Elementary Gaussian bounds and derivatives

A polynomial weight times a real Gaussian is bounded above, and completing the square absorbs a
linear tilt into half the Gaussian weight. This file records an explicit upper bound for
`(1 + r) ^ m * exp (-a r²)` (the scalar estimate behind the decay of Gaussian Schwartz functions),
the uniform bound `exp (-b u² - c u) ≤ exp (c² / (2 b)) * exp (-(b / 2) u²)` for `0 < b`,
the linear growth `α r exp (-α r²) t ≤ exp (-α (r - t)²) - exp (-α r²)` for `α ≥ 0` and
`0 ≤ t ≤ r`, which makes a Gaussian a barrier with a positive inward slope at a sphere,
the cocompact decay of `t ↦ exp (c - δ * t ^ 2)`, and modulus and vertical-shift bounds for
`z ↦ exp (δ * (z - θ) ^ 2)`, the real derivatives of `e^{∓x²/2}`, together with the complex
derivatives of `w ↦ exp (a (w - b)²)` and `w ↦ exp (z w - w²/2)`.

## Main results

* `TauCeti.one_add_pow_mul_exp_neg_mul_sq_le`: an explicit upper bound for
  `(1 + r) ^ m * exp (-a r²)`.
* `TauCeti.abs_pow_mul_exp_neg_mul_sq_le`: the bound `√(n! / (2 a) ^ n)` for
  `|y| ^ n * exp (-a y²)`.
* `TauCeti.isBigO_pow_mul_exp_neg_mul_sq`: `x ^ n * exp (-b x²) = O(exp (-a x²))` for `a < b`.
* `TauCeti.abs_pow_mul_exp_neg_pi_mul_sq_le`: an exponential majorant for a monomial times the
  standard Gaussian.
* `TauCeti.exp_mul_sq_mul_exp_neg_mul_sq`: the cancellation `exp (c y²) exp (-c y²) = 1`.
* `TauCeti.exp_neg_mul_sq_sub_mul_le`: uniform completing-the-square bound for
  `exp (-b u² - c u)` when `0 < b`.
* `TauCeti.mul_exp_neg_mul_sq_mul_le_exp_neg_mul_sub_sq_sub`: moving inward from radius `r`, the
  Gaussian `exp (-α s²)` grows at least linearly, at rate `α r exp (-α r²)`.
* `TauCeti.norm_exp_ofReal_mul_sub_sq`, `TauCeti.exp_mul_sq_add_mul`: modulus and
  square-completion for complex Gaussians.
* `TauCeti.norm_exp_ofReal_mul_I_sub_sq_mul_div_two`: the modulus `exp (-θ² B / 2)` of
  `exp (i θ A - θ² B / 2)`.
* `TauCeti.norm_exp_ofReal_mul_sq_add_ofReal_mul_le`: the bound `exp (δ + |ω|)` for
  `exp (δ z² + ω z)` on the closed strip `0 ≤ re z ≤ 1`.
* `TauCeti.exp_neg_mul_intCast_sq_le`, `TauCeti.norm_exp_ofReal_mul_add_mul_I_sq_le`,
  `TauCeti.norm_exp_ofReal_mul_add_intCast_mul_I_sq_le`,
  `TauCeti.norm_exp_ofReal_mul_sq_mul_add_mul_I_sq_le`: vertical-shift Gaussian decay bounds.
* `TauCeti.tendsto_exp_sub_mul_sq_cocompact`,
  `TauCeti.tendstoUniformly_exp_ofReal_mul_add_mul_I_sq_smul`: cocompact decay and uniform damping.
* `TauCeti.hasDerivAt_exp_neg_sq_div_two`, `TauCeti.hasDerivAt_exp_sq_div_two`: the derivatives
  of the standard Gaussian weight `e^{-x²/2}` and of its reciprocal `e^{x²/2}`.
* `TauCeti.hasDerivAt_exp_neg_mul_sq`, `TauCeti.iteratedDeriv_two_exp_neg_mul_sq`: the first two
  derivatives of `e^{-bx²}`.
* `TauCeti.hasDerivAt_mul_pow_mul_exp`: the derivative of the monomial-weighted Gaussian
  `c τ^d exp (-τ² r / 2)` at `τ ≠ 0`.
* `Complex.hasDerivAt_cexp_mul_sub_sq`: the complex derivative of `w ↦ exp (a (w - b)²)`, for
  complex `a` and `b`; Gaussian kernels such as `z ↦ exp (-(c (t - z))²)` and
  `w ↦ exp (-(z + w)² / 2)` are the cases `a = -c²`, `b = t` and `a = -1/2`, `b = -z`.
* `Complex.hasDerivAt_cexp_mul_sub_sq_div_two`: the complex derivative of `w ↦ exp (z w - w²/2)`,
  the generating function of the probabilists' Hermite polynomials.
* `Complex.hasFDerivAt_cexp_mul_inner_add_mul_norm_sub_sq`: the Fréchet derivative of the
  modulated Gaussian factor `x ↦ exp (κ ⟪x, z⟫ + β ‖x - y‖²)` on a real inner product space.
-/

public section

open Asymptotics Filter
open scoped Nat Topology InnerProductSpace

namespace TauCeti

/-- For `0 < a`, the function `r ↦ (1 + r) ^ m * exp (-a r²)` is bounded above by the explicit
constant `m! / (a / 2) ^ m * exp a`. -/
theorem one_add_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (m : ℕ) {r : ℝ} :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤ m ! / (a / 2) ^ m * Real.exp a := by
  set u := 1 + r
  rcases lt_or_ge |u| 1 with hu | hu
  · -- `|u| < 1`: the left-hand side is at most `1`, and so is no larger than the constant.
    have h := Real.pow_div_factorial_le_exp (x := a / 2) (by positivity) m
    rw [div_le_iff₀ (by positivity)] at h
    have hC : 1 ≤ m ! / (a / 2) ^ m * Real.exp a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      calc (a / 2) ^ m ≤ Real.exp (a / 2) * m ! := h
        _ ≤ Real.exp a * m ! := by gcongr; linarith
        _ = m ! * Real.exp a := mul_comm _ _
    refine le_trans ?_ hC
    calc u ^ m * Real.exp (-a * r ^ 2) ≤ |u| ^ m * Real.exp (-a * r ^ 2) :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow u m))
            (Real.exp_pos _).le
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg u) hu.le)
          (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])) (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  · -- `r² ≥ u² / 2 - 1`, so `exp (-a r²) ≤ exp a * exp (-(a / 2) u²)`.
    have hexp : Real.exp (-a * r ^ 2) ≤ Real.exp a * Real.exp (-(a / 2 * u ^ 2)) := by
      rw [← Real.exp_add]
      gcongr
      nlinarith [sq_nonneg (r - 1)]
    -- `u ^ m ≤ (u²) ^ m ≤ m! exp ((a / 2) u²) / (a / 2) ^ m`.
    have hpow : u ^ m ≤ m ! / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by
      have h := Real.pow_div_factorial_le_exp (x := a / 2 * u ^ 2) (by positivity) m
      rw [div_le_iff₀ (by positivity), mul_pow] at h
      calc u ^ m ≤ |u| ^ m := (le_abs_self _).trans_eq (abs_pow u m)
        _ ≤ (|u| ^ 2) ^ m := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hu (by omega)
        _ = (u ^ 2) ^ m := by rw [sq_abs]
        _ = (a / 2) ^ m * (u ^ 2) ^ m / (a / 2) ^ m := by field_simp
        _ ≤ Real.exp (a / 2 * u ^ 2) * m ! / (a / 2) ^ m := by gcongr
        _ = m ! / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) := by ring
    calc u ^ m * Real.exp (-a * r ^ 2)
        ≤ m ! / (a / 2) ^ m * Real.exp (a / 2 * u ^ 2) *
            (Real.exp a * Real.exp (-(a / 2 * u ^ 2))) := by gcongr
      _ = m ! / (a / 2) ^ m * Real.exp a := by
        rw [mul_assoc, mul_left_comm (Real.exp (a / 2 * u ^ 2)), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]

/-- For `0 < a`, a Gaussian absorbs a monomial with an explicit constant:
`|y| ^ n * exp (-a y²) ≤ √(n! / (2 a) ^ n)`. -/
theorem abs_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) (y : ℝ) :
    |y| ^ n * Real.exp (-a * y ^ 2) ≤ √(n ! / (2 * a) ^ n) := by
  rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  have h := Real.pow_div_factorial_le_exp (x := 2 * a * y ^ 2) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h
  have he : Real.exp (-a * y ^ 2) ^ 2 * Real.exp (2 * a * y ^ 2) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add,
      show ((2 : ℕ) : ℝ) * (-a * y ^ 2) + 2 * a * y ^ 2 = 0 by push_cast; ring, Real.exp_zero]
  calc (|y| ^ n * Real.exp (-a * y ^ 2)) ^ 2 * (2 * a) ^ n
      = (2 * a * y ^ 2) ^ n * Real.exp (-a * y ^ 2) ^ 2 := by
        rw [mul_pow, pow_right_comm, sq_abs]
        ring
    _ ≤ Real.exp (2 * a * y ^ 2) * n ! * Real.exp (-a * y ^ 2) ^ 2 := by gcongr
    _ = n ! := by linear_combination (n ! : ℝ) * he

/-- A Gaussian absorbs a monomial at the cost of a smaller rate: for `a < b`,
`x ^ n * exp (-b x²) = O(exp (-a x²))` along every filter on `ℝ`. -/
theorem isBigO_pow_mul_exp_neg_mul_sq {a b : ℝ} (hab : a < b) (n : ℕ) (l : Filter ℝ) :
    (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) =O[l] fun x => Real.exp (-a * x ^ 2) := by
  refine .of_bound (√(n ! / (2 * (b - a)) ^ n)) (.of_forall fun x => ?_)
  have hexp : Real.exp (-b * x ^ 2) = Real.exp (-(b - a) * x ^ 2) * Real.exp (-a * x ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _), hexp, ← mul_assoc]
  gcongr
  exact abs_pow_mul_exp_neg_mul_sq_le (sub_pos.2 hab) n x

/-- The monomial of degree `j` times the standard Gaussian is bounded in absolute value by
`j! exp(1 - |x|)`. -/
theorem abs_pow_mul_exp_neg_pi_mul_sq_le (j : ℕ) (x : ℝ) :
    |x ^ j * Real.exp (-Real.pi * x ^ 2)| ≤ (j.factorial : ℝ) * Real.exp 1 * Real.exp (-|x|) := by
  rw [abs_mul, abs_pow, Real.abs_exp, ← sq_abs x]
  calc
    _ ≤ (j.factorial : ℝ) * Real.exp |x| * Real.exp (-Real.pi * |x| ^ 2) := by
      gcongr
      simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < (j.factorial : ℝ))).mp
        (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) j)
    _ = (j.factorial : ℝ) * Real.exp (|x| - Real.pi * |x| ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, sub_eq_add_neg]
    _ ≤ (j.factorial : ℝ) * Real.exp (1 + -|x|) := by
      gcongr
      have hπ : 0 ≤ Real.pi - 1 := by linarith [Real.two_le_pi]
      nlinarith [sq_nonneg (|x| - 1), mul_nonneg hπ (sq_nonneg |x|)]
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-- The Gaussian weight `exp (c y²)` cancels `exp (-c y²)`. -/
theorem exp_mul_sq_mul_exp_neg_mul_sq (c y : ℝ) :
    Real.exp (c * y ^ 2) * Real.exp (-c * y ^ 2) = 1 := by
  rw [← Real.exp_add]; simp

/-- For `0 < b`, `exp (-b u² - c u) ≤ exp (c² / (2 b)) * exp (-(b / 2) u²)` uniformly in
`c u : ℝ`. -/
theorem exp_neg_mul_sq_sub_mul_le {b : ℝ} (hb : 0 < b) (c u : ℝ) :
    Real.exp (-b * u ^ 2 - c * u) ≤ Real.exp (c ^ 2 / (2 * b)) * Real.exp (-(b / 2) * u ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ b / 2 * (u + c / b) ^ 2 := by positivity
  have hexpand : b / 2 * (u + c / b) ^ 2 = b / 2 * u ^ 2 + c * u + c ^ 2 / (2 * b) := by
    field_simp
    ring
  linarith

/-- Moving inward from radius `r`, the Gaussian `exp (-α s²)` grows at least linearly:
`α r e^{-α r²} t ≤ exp (-α (r - t)²) - exp (-α r²)` for `α ≥ 0` and `0 ≤ t ≤ r`. -/
theorem mul_exp_neg_mul_sq_mul_le_exp_neg_mul_sub_sq_sub {α r t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (htr : t ≤ r) :
    α * r * Real.exp (-α * r ^ 2) * t ≤ Real.exp (-α * (r - t) ^ 2) - Real.exp (-α * r ^ 2) := by
  have hexp : Real.exp (-α * (r - t) ^ 2) =
      Real.exp (-α * r ^ 2) * Real.exp (α * (r ^ 2 - (r - t) ^ 2)) := by
    rw [← Real.exp_add]
    ring_nf
  have h1 := Real.add_one_le_exp (α * (r ^ 2 - (r - t) ^ 2))
  have h2 : α * r * t ≤ α * (r ^ 2 - (r - t) ^ 2) := by
    have : r * t ≤ r ^ 2 - (r - t) ^ 2 := by nlinarith
    nlinarith
  rw [hexp]
  nlinarith [Real.exp_pos (-α * r ^ 2)]

/-- For `0 < δ` and any `c : ℝ`, `t ↦ exp (c - δ * t ^ 2)` tends to `0` along `cocompact ℝ`. -/
theorem tendsto_exp_sub_mul_sq_cocompact {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (c - δ * t ^ 2)) (cocompact ℝ) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) (cocompact ℝ) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
        fun _ => by simp
    simpa [sub_eq_add_neg] using
      tendsto_atBot_add_const_left _ c ((tendsto_neg_atTop_atBot.comp hsq).const_mul_atBot hδ)

/-- Modulus of the complex Gaussian factor `exp (δ * (z - θ) ^ 2)`. -/
theorem norm_exp_ofReal_mul_sub_sq (δ θ : ℝ) (z : ℂ) :
    ‖Complex.exp (δ * (z - θ) ^ 2)‖ = Real.exp (δ * ((z.re - θ) ^ 2 - z.im ^ 2)) := by
  rw [Complex.norm_exp]; congr 1; simp [sq]

/-- Modulus of the complex Gaussian factor `exp (δ * z ^ 2)`. -/
theorem norm_exp_ofReal_mul_sq (δ : ℝ) (z : ℂ) :
    ‖Complex.exp (δ * z ^ 2)‖ = Real.exp (δ * (z.re ^ 2 - z.im ^ 2)) := by
  simpa using norm_exp_ofReal_mul_sub_sq δ 0 z

/-- Modulus of `exp (δ * (a + t * I) ^ 2)` along a vertical line. -/
theorem norm_exp_ofReal_mul_add_mul_I_sq (δ a t : ℝ) :
    ‖Complex.exp (δ * ((a : ℂ) + t * Complex.I) ^ 2)‖ = Real.exp (δ * (a ^ 2 - t ^ 2)) := by
  simpa using norm_exp_ofReal_mul_sq δ (a + t * Complex.I)

/-- Modulus of the Gaussian with a linear phase, `exp (i θ A - θ² B / 2)`. -/
theorem norm_exp_ofReal_mul_I_sub_sq_mul_div_two (A B θ : ℝ) :
    ‖Complex.exp (θ * A * Complex.I - θ ^ 2 * B / 2)‖ = Real.exp (-(θ ^ 2 * B / 2)) := by
  rw [Complex.norm_exp, show (θ * A * Complex.I - θ ^ 2 * B / 2 : ℂ) =
    ((-(θ ^ 2 * B / 2) : ℝ) : ℂ) + (θ * A : ℝ) * Complex.I by push_cast; ring]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

/-- Modulus of the Gaussian with a linear phase and a real amplitude `g ≥ 0`,
`g exp (i θ A - θ² B / 2)`. -/
theorem norm_ofReal_mul_exp_ofReal_mul_I_sub_sq_mul_div_two {g : ℝ} (hg : 0 ≤ g) (A B θ : ℝ) :
    ‖(g : ℂ) * Complex.exp (θ * A * Complex.I - θ ^ 2 * B / 2)‖ =
      g * Real.exp (-(θ ^ 2 * B / 2)) := by
  rw [norm_mul, Complex.norm_of_nonneg hg, norm_exp_ofReal_mul_I_sub_sq_mul_div_two]

open scoped Real in
/-- Outside the arc `θ² B < 1`, the factor `exp(-θ² B'/2)` makes up for the loss from
`1 / √B` to `1 / √(B + B')`. -/
theorem exp_neg_div_sqrt_le {B B' θ : ℝ} (hB' : 0 ≤ B') (hθ : 1 ≤ θ ^ 2 * B) :
    Real.exp (-(θ ^ 2 * B' / 2)) / √B ≤ 1 / √(B + B') := by
  have hB : 0 < B := pos_of_mul_pos_right (one_pos.trans_le hθ) (sq_nonneg θ)
  have hkey : B + B' ≤ Real.exp (θ ^ 2 * B' / 2) ^ 2 * B := by
    have hexp : Real.exp (θ ^ 2 * B' / 2) ^ 2 = Real.exp (θ ^ 2 * B') := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    calc B + B' ≤ B + θ ^ 2 * B * B' := by gcongr; exact le_mul_of_one_le_left hB' hθ
      _ = (θ ^ 2 * B' + 1) * B := by ring
      _ ≤ _ := by rw [hexp]; gcongr; exact Real.add_one_le_exp _
  rw [Real.exp_neg, ← one_div, div_div]
  gcongr
  rw [← Real.sqrt_sq (Real.exp_pos (θ ^ 2 * B' / 2)).le, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hkey

open scoped Real in
/-- Decay of a product at a point where one factor decays and the other one is bounded by a
Gaussian. -/
theorem norm_mul_le_of_norm_le_exp {R : Type*} [NonUnitalSeminormedRing R]
    {u v : R} {x y B B' θ : ℝ} (hB' : 0 ≤ B') (hθ : 1 ≤ θ ^ 2 * B)
    (hu : ‖u‖ ≤ x / √B) (hv : ‖v‖ ≤ y * Real.exp (-(θ ^ 2 * B' / 2))) :
    ‖u * v‖ ≤ x * y / √(B + B') := by
  have hB : 0 < B := pos_of_mul_pos_right (one_pos.trans_le hθ) (sq_nonneg θ)
  have hx : 0 ≤ x := by
    simpa using (le_div_iff₀ (Real.sqrt_pos.2 hB)).1 ((norm_nonneg u).trans hu)
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left ((norm_nonneg v).trans hv) (Real.exp_pos _)
  calc ‖u * v‖ ≤ x / √B * (y * Real.exp (-(θ ^ 2 * B' / 2))) := by
        exact (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
    _ = x * y * (Real.exp (-(θ ^ 2 * B' / 2)) / √B) := by ring
    _ ≤ x * y * (1 / √(B + B')) :=
        mul_le_mul_of_nonneg_left (exp_neg_div_sqrt_le hB' hθ) (mul_nonneg hx hy)
    _ = x * y / √(B + B') := by ring

open scoped Real in
/-- **Decay of the product off the smaller of two arcs.** Let `u` and `v` each be bounded by a
Gaussian envelope inside their arcs `|θ| ≤ t₁` and `|θ| ≤ t₂`, and decay outside them, with
`t₁² B₁, t₂² B₂ ≥ 1`. Then `u v` decays wherever `|θ| ≥ min t₁ t₂`. -/
theorem norm_mul_le_of_min_le_abs {R : Type*} [NonUnitalSeminormedRing R]
    {u v : R} {g h B₁ B₂ δ θ t₁ t₂ : ℝ} (hh : 0 ≤ h)
    (hδ : δ ≤ 1) (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (htB₁ : 1 ≤ t₁ ^ 2 * B₁) (htB₂ : 1 ≤ t₂ ^ 2 * B₂) (hθ : min t₁ t₂ ≤ |θ|)
    (hu₁ : |θ| ≤ t₁ → ‖u‖ ≤ 2 * g * Real.exp (-(θ ^ 2 * B₁ / 2)))
    (hu₂ : t₁ ≤ |θ| → ‖u‖ ≤ δ * g / √B₁)
    (hv₁ : |θ| ≤ t₂ → ‖v‖ ≤ 2 * h * Real.exp (-(θ ^ 2 * B₂ / 2)))
    (hv₂ : t₂ ≤ |θ| → ‖v‖ ≤ δ * h / √B₂) :
    ‖u * v‖ ≤ 2 * δ * (g * h) / √(B₁ + B₂) := by
  -- Beyond an angle `t` with `t² B ≥ 1`, also `θ² B ≥ 1`.
  have hsq {t B : ℝ} (ht : 0 ≤ t) (htB : 1 ≤ t ^ 2 * B) (hB : 0 ≤ B) (htθ : t ≤ |θ|) :
      1 ≤ θ ^ 2 * B := by
    have : t ^ 2 ≤ θ ^ 2 := by simpa using pow_le_pow_left₀ ht htθ 2
    nlinarith
  rcases le_or_gt t₁ |θ| with h₁ | h₁
  · rcases le_total t₂ |θ| with h₂ | h₂
    · refine (norm_mul_le_of_norm_le_div_sqrt hB₁ hB₂ (hu₂ h₁) (hv₂ h₂)).trans ?_
      have hδg : 0 ≤ δ * g := by
        simpa using (le_div_iff₀ (by positivity : 0 < √B₁)).mp ((norm_nonneg u).trans (hu₂ h₁))
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      calc δ * g * (2 * (δ * h)) ≤ δ * g * (2 * (1 * h)) := by gcongr
        _ = 2 * δ * (g * h) := by ring
    · refine (norm_mul_le_of_norm_le_exp (zero_le_one.trans hB₂)
        (hsq ht₁ htB₁ (by linarith) h₁) (hu₂ h₁) (hv₁ h₂)).trans_eq ?_
      ring
  · have h₂ := (min_le_iff.mp hθ).resolve_left h₁.not_ge
    -- In the opposite ring, op v * op u has the same norm as u * v by definition.
    rw [add_comm B₁]
    refine (norm_mul_le_of_norm_le_exp (u := MulOpposite.op v) (v := MulOpposite.op u)
      (zero_le_one.trans hB₁) (hsq ht₂ htB₂ (by linarith) h₂) (hv₂ h₂) (hu₁ h₁.le)).trans_eq ?_
    ring

/-- Completing the square for the complex Gaussian (`δ ≠ 0`). -/
theorem exp_mul_sq_add_mul {δ : ℂ} (hδ : δ ≠ 0) (ω z : ℂ) :
    Complex.exp (δ * z ^ 2 + ω * z) =
      Complex.exp (-(ω ^ 2 / (4 * δ))) * Complex.exp (δ * (z + ω / (2 * δ)) ^ 2) := by
  rw [← Complex.exp_add]; congr 1; field_simp; ring

/-- On the closed strip `0 ≤ re z ≤ 1`, the factor `exp (δ z² + ω z)` of the elementary admissible
functions of the complex method has modulus at most `exp (δ + |ω|)` for `0 ≤ δ`. -/
theorem norm_exp_ofReal_mul_sq_add_ofReal_mul_le {δ : ℝ} (hδ : 0 ≤ δ) (ω : ℝ) {z : ℂ}
    (hz : z.re ∈ Set.Icc 0 1) : ‖Complex.exp (δ * z ^ 2 + ω * z)‖ ≤ Real.exp (δ + |ω|) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  have hω : ω * z.re ≤ |ω| := by
    calc ω * z.re ≤ |ω * z.re| := le_abs_self _
      _ = |ω| * z.re := by rw [abs_mul, abs_of_nonneg hz.1]
      _ ≤ |ω| := mul_le_of_le_one_right (abs_nonneg ω) hz.2
  have h1 : z.re * z.re ≤ 1 := by nlinarith [hz.1, hz.2]
  have h2 : δ * (z.re * z.re - z.im * z.im) ≤ δ := by
    nlinarith [mul_nonneg hδ (mul_self_nonneg z.im)]
  linarith

/-- Quadratic Gaussian decay on `ℤ` dominates geometric decay (`0 ≤ a`). -/
theorem exp_neg_mul_intCast_sq_le {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    Real.exp (-a * (k : ℝ) ^ 2) ≤ Real.exp (-a) ^ k.natAbs := by
  rw [← Real.exp_natCast_mul]
  have hk : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
    simpa [Int.cast_pow] using (Int.cast_le (R := ℝ)).2 (Int.natAbs_le_self_sq k)
  exact Real.exp_le_exp.2 (by nlinarith)

/-- Vertical shift bound for the complex Gaussian (`0 ≤ δ`). -/
theorem norm_exp_ofReal_mul_add_mul_I_sq_le {δ : ℝ} (hδ : 0 ≤ δ) (z : ℂ) (y : ℝ) :
    ‖Complex.exp ((δ : ℂ) * (z + y * Complex.I) ^ 2)‖ ≤
      Real.exp (δ * (z.re ^ 2 + z.im ^ 2)) * Real.exp (-(δ * y ^ 2 / 2)) := by
  rw [norm_exp_ofReal_mul_sq, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by simp; nlinarith [mul_nonneg hδ (sq_nonneg (2 * z.im + y))])

/-- Vertical integer-lattice shift bound for the complex Gaussian (`0 ≤ δ`). -/
theorem norm_exp_ofReal_mul_add_intCast_mul_I_sq_le {δ : ℝ} (hδ : 0 ≤ δ) (T : ℝ) (k : ℤ)
    (z : ℂ) : ‖Complex.exp ((δ : ℂ) * (z + k * T * Complex.I) ^ 2)‖ ≤
      Real.exp (δ * (z.re ^ 2 + z.im ^ 2)) * Real.exp (-(δ * T ^ 2 / 2)) ^ k.natAbs := by
  have hc : z + (k : ℂ) * T * Complex.I = z + ((k * T : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  have he : -(δ * (k * T) ^ 2 / 2) = -(δ * T ^ 2 / 2) * (k : ℝ) ^ 2 := by ring
  exact hc ▸ (norm_exp_ofReal_mul_add_mul_I_sq_le hδ z (k * T)).trans
    (mul_le_mul_of_nonneg_left (he ▸ exp_neg_mul_intCast_sq_le (by positivity) k)
      (Real.exp_pos _).le)

/-- Product bound for a complex Gaussian and its vertical shift by `y * I` (`0 ≤ δ`). -/
theorem norm_exp_ofReal_mul_sq_mul_add_mul_I_sq_le {δ : ℝ} (hδ : 0 ≤ δ) (z : ℂ) (y : ℝ) :
    ‖Complex.exp ((δ : ℂ) * z ^ 2) * Complex.exp ((δ : ℂ) * (z + y * Complex.I) ^ 2)‖ ≤
      Real.exp (2 * δ * z.re ^ 2) * Real.exp (-(δ * y ^ 2 / 2)) := by
  rw [norm_mul, norm_exp_ofReal_mul_sq, norm_exp_ofReal_mul_sq, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by simp; nlinarith [mul_nonneg hδ (sq_nonneg (2 * z.im + y))])

/-- Gaussian damping along `a + t * I` converges uniformly on `ℝ` to `f` along `𝓝[≥] 0`, for any
bounded `f : ℝ → E` vanishing along `cocompact ℝ`. -/
theorem tendstoUniformly_exp_ofReal_mul_add_mul_I_sq_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (a : ℝ) {f : ℝ → E}
    (hb : Bornology.IsBounded (Set.range f)) (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    TendstoUniformly (fun (δ : ℝ) (t : ℝ) ↦
      Complex.exp ((δ : ℂ) * ((a : ℂ) + t * Complex.I) ^ 2) • f t) f (𝓝[≥] 0) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨M, hM, hfM⟩ := hb.exists_pos_norm_le
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 <|
    Metric.tendsto_nhds.1 hf (ε / (Real.exp 1 + 1)) (by positivity)
  obtain ⟨B, hB, hKB⟩ := (hK.image (by fun_prop : Continuous fun t : ℝ ↦
    ((a : ℂ) + t * Complex.I) ^ 2)).isBounded.exists_pos_norm_le
  obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.1
    (Complex.continuous_exp.continuousAt (x := 0)) (ε / M) (div_pos hε hM)
  filter_upwards [Ico_mem_nhdsGE (lt_min (by positivity : 0 < 1 / (a ^ 2 + 1))
    (div_pos hηpos hB))] with δ ⟨hδ0, hδlt⟩ t
  rw [dist_comm, dist_eq_norm]
  by_cases ht : t ∈ K
  · have hw : dist ((δ : ℂ) * ((a : ℂ) + t * Complex.I) ^ 2) 0 < η := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0]
      exact (mul_lt_mul_of_nonneg_of_pos (hδlt.trans_le (min_le_right _ _))
        (hKB _ ⟨t, ht, rfl⟩) hδ0 hB).trans_eq (div_mul_cancel₀ η hB.ne')
    nth_rw 2 [← one_smul ℂ (f t)]; rw [← sub_smul, norm_smul]
    exact (mul_lt_mul_of_nonneg_of_pos (by simpa [dist_eq_norm] using hη hw)
      (hfM _ ⟨t, rfl⟩) (norm_nonneg _) hM).trans_eq (div_mul_cancel₀ ε hM.ne')
  · have hft : ‖f t‖ < ε / (Real.exp 1 + 1) := by simpa [dist_zero_right] using hKc ht
    have hexp : ‖Complex.exp ((δ : ℂ) * ((a : ℂ) + t * Complex.I) ^ 2)‖ ≤ Real.exp 1 := by
      rw [norm_exp_ofReal_mul_add_mul_I_sq]; refine Real.exp_le_exp.2 ?_
      have := (lt_div_iff₀ (by positivity : 0 < a ^ 2 + 1)).1 (hδlt.trans_le (min_le_left _ _))
      nlinarith [sq_nonneg t, hδ0]
    refine (norm_sub_le _ _).trans_lt ?_; rw [norm_smul]
    have := (mul_lt_mul_of_pos_left hft (by positivity : 0 < Real.exp 1 + 1)).trans_eq
      (mul_div_cancel₀ ε (by positivity))
    linarith [mul_le_mul_of_nonneg_right hexp (norm_nonneg (f t))]

/-- The derivative of the standard Gaussian weight `e^{-x²/2}` is `-x e^{-x²/2}`. -/
theorem hasDerivAt_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2))) (Real.exp (-(x ^ 2 / 2)) * -x) x := by
  convert ((hasDerivAt_pow 2 x).div_const 2).fun_neg.exp using 1
  ring

/-- The derivative of the reciprocal `e^{x²/2}` of the standard Gaussian weight is
`x e^{x²/2}`. -/
theorem hasDerivAt_exp_sq_div_two (x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (u ^ 2 / 2)) (Real.exp (x ^ 2 / 2) * x) x := by
  convert ((hasDerivAt_pow 2 x).div_const 2).exp using 1
  ring

/-- The derivative of the Gaussian weight `e^{-bx²}` is `-2bx e^{-bx²}`. -/
theorem hasDerivAt_exp_neg_mul_sq (b x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-b * u ^ 2)) (-2 * b * x * Real.exp (-b * x ^ 2)) x := by
  have h := (hasFDerivAt_exp_neg_mul_norm_sub_sq b (0 : ℝ) x).hasDerivAt
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at h
  exact h.congr_deriv (by simp; ring)

/-- The second derivative of the Gaussian weight `e^{-bx²}` is `(4b²x² - 2b) e^{-bx²}`. -/
theorem iteratedDeriv_two_exp_neg_mul_sq (b x : ℝ) :
    iteratedDeriv 2 (fun u : ℝ => Real.exp (-b * u ^ 2)) x =
      (4 * b ^ 2 * x ^ 2 - 2 * b) * Real.exp (-b * x ^ 2) := by
  have h := fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply b (0 : ℝ) x 1 1
  simp only [sub_zero, Real.norm_eq_abs, sq_abs] at h
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply, h]
  simp
  ring

/-- The derivative at `τ ≠ 0` of the dilated Gaussian density `c τ^d exp (-τ² r / 2)`. -/
theorem hasDerivAt_mul_pow_mul_exp (c r : ℝ) (d : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun τ ↦ c * τ ^ d * Real.exp (-(τ ^ 2 * r) / 2))
      (τ⁻¹ * (c * τ ^ d * Real.exp (-(τ ^ 2 * r) / 2) * (d - τ ^ 2 * r))) τ := by
  have h1 := ((hasDerivAt_pow d τ).const_mul c).mul
    ((((hasDerivAt_pow 2 τ).mul_const r).neg.div_const 2).exp)
  convert h1 using 1
  have hpow : (d : ℝ) * τ ^ (d - 1) * τ = d * τ ^ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h]
  simp only [Pi.neg_apply]
  generalize Real.exp (-(τ ^ 2 * r) / 2) = X
  field_simp
  linear_combination (-(2 : ℝ)) * c * X * hpow

end TauCeti

namespace Complex

/-- The complex derivative of the translated quadratic exponential `w ↦ exp (a (w - b)²)` is
`exp (a (w - b)²) · 2a (w - b)`, for complex `a` and `b`. -/
theorem hasDerivAt_cexp_mul_sub_sq (a b w : ℂ) :
    HasDerivAt (fun w : ℂ => cexp (a * (w - b) ^ 2)) (cexp (a * (w - b) ^ 2) * (2 * a * (w - b)))
      w := by
  have h := (((hasDerivAt_id' w).sub_const b).fun_pow 2).const_mul a |>.cexp
  convert h using 1
  ring

/-- The complex derivative of `w ↦ exp (z w - w²/2)` is `exp (z w - w²/2) · (z - w)`. -/
theorem hasDerivAt_cexp_mul_sub_sq_div_two (z w : ℂ) :
    HasDerivAt (fun w : ℂ => cexp (z * w - w ^ 2 / 2)) (cexp (z * w - w ^ 2 / 2) * (z - w)) w :=
  (((hasDerivAt_id' w).const_mul z).sub ((hasDerivAt_pow 2 w).div_const 2)).cexp.congr_deriv
    (by norm_num)

/-- The Fréchet derivative of the modulated Gaussian factor `x ↦ exp (κ ⟪x, z⟫ + β ‖x - y‖²)` on a
real inner product space, for complex `κ` and `β`: in the direction `v` it multiplies the
factor by `κ ⟪z, v⟫ + 2β ⟪x - y, v⟫`. -/
theorem hasFDerivAt_cexp_mul_inner_add_mul_norm_sub_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (κ β : ℂ) (y z x : V) :
    HasFDerivAt (fun w ↦ cexp (κ * ⟪w, z⟫_ℝ + β * ‖w - y‖ ^ 2))
      (cexp (κ * ⟪x, z⟫_ℝ + β * ‖x - y‖ ^ 2) •
        (κ • ofRealCLM.comp (innerSL ℝ z) +
          (2 * β) • ofRealCLM.comp (innerSL ℝ (x - y)))) x := by
  have h1 : HasFDerivAt (fun x : V ↦ ⟪x, z⟫_ℝ) (innerSL ℝ z) x := by
    simpa [real_inner_comm] using (innerSL ℝ z).hasFDerivAt
  have h2 := ofRealCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y).norm_sq
  convert (((ofRealCLM.hasFDerivAt.comp x h1).const_mul κ).add (h2.const_mul β)).cexp using 1
  · ext w
    simp
  · ext v
    simp [real_inner_comm]
    ring

end Complex
