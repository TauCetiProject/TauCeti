/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Regularized Gauss hypergeometric function `₂F₁`

This file develops the unit-disk calculus, terminating-polynomial recurrences, parameter-shift
relations, first-order contiguous-derivative relations, differential equation, and joint
analyticity of the regularized Gauss hypergeometric function
`Complex.regularizedGaussHGFun a b c z = ∑ (a)ₙ (b)ₙ zⁿ / (n! Γ(c + n))`.

On the open unit disk `‖z‖ < 1`, `Complex.regularizedGaussHGFun a b c` evaluates to `(Gamma c)⁻¹`
at `z = 0`, is analytic in `z`, has derivative
`a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z`, satisfies the classical first-order
parameter-shift and derivative-contiguous relations and Gauss's hypergeometric equation, and is
jointly analytic in `(a, b, c, z)`. Because `1 / Γ` vanishes at the poles of `Γ`, none of these
statements needs a pole-avoidance hypothesis on the lower parameter.

## Main results

* `Complex.hasSum_regularizedGaussHGFun`, `Complex.summable_norm_regularizedGaussHGFun` —
  the power series of `regularizedGaussHGFun a b c` converges to it (and absolutely) on the open
  unit disk `‖z‖ < 1`.
* `Complex.Gamma_mul_regularizedGaussHGFun` — `Γ(c) 𝐅(a, b; c; z) = ₂F₁(a, b; c; z)` off the
  poles of `Γ`.
* `Complex.regularizedGaussHGFun_zero`, `Complex.regularizedGaussHGFun_zero_left`,
  `Complex.regularizedGaussHGFun_zero_right`, `Complex.coeff_regularizedGaussHGFunSeries_zero` —
  origin and zero-parameter values `(Gamma c)⁻¹`.
* `Complex.hasSum_regularizedGaussHGFun_neg_natCast`,
  `Complex.regularizedGaussHGFun_neg_natCast_eq_sum`, `Complex.regularizedGaussHGFun_neg_natCast`,
  `Complex.regularizedGaussHGFun_neg_natCast_succ_eq_sub`,
  `Complex.regularizedGaussHGFun_neg_natCast_succ_eq_add` — all-argument `HasSum`, finite-sum
  formulas (regularized form of DLMF 15.2.4), and parameter-lowering recurrences for
  `regularizedGaussHGFun (-n) b c z`.
* `Complex.hasFPowerSeriesOnBall_regularizedGaussHGFun`, `Complex.analyticAt_regularizedGaussHGFun`,
  `Complex.analyticOnNhd_regularizedGaussHGFun` — power-series representation and analyticity of
  `regularizedGaussHGFun` on the open unit disk.
* `Complex.deriv_regularizedGaussHGFun`, `Complex.hasDerivAt_regularizedGaussHGFun` — the derivative
  `a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z` on `‖z‖ < 1` (DLMF 15.5.1).
* `Complex.regularizedGaussHGFun_eq_sub_mul_add_mul`,
  `Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul`,
  `Complex.mul_deriv_regularizedGaussHGFun_add_mul_eq`,
  `Complex.mul_deriv_regularizedGaussHGFun_add_mul_eq_mul`,
  `Complex.mul_one_sub_mul_deriv_regularizedGaussHGFun` — parameter-shift and first-order
  contiguous-derivative identities on `‖z‖ < 1` (DLMF §15.5).
* `Complex.regularizedGaussHGFun_eq_mul_one_sub_mul_add_mul` — the three-term relation
  `𝐅(a, b; c; z) = c (1 - z) 𝐅(a + 1, b + 1; c + 1; z) + (c - a)(c - b) z 𝐅(a + 1, b + 1; c + 2; z)`
  on `‖z‖ < 1`.
* `Complex.regularizedGaussHGFun_ode` — Gauss's hypergeometric equation
  `z (1 - z) w'' + (c - (a + b + 1) z) w' - a b w = 0` for `w = 𝐅(a, b; c; ·)` on `‖z‖ < 1`.
* `Complex.choose_mul_coeff_regularizedGaussHGFunSeries` — the coefficient shift
  `C(m + i, m) 𝐅ₘ₊ᵢ = (a)ₘ (b)ₘ / m! · 𝐅(a + m, b + m; c + m)ᵢ`.
* `Complex.norm_regularizedGaussHGFun_le_tsum` — the majorant bound
  `‖𝐅(a, b; c; w)‖ ≤ ∑ ‖𝐅ⱼ‖ yʲ` for `‖w‖ ≤ y < 1`.
* `Complex.hasSum_choose_mul_coeff_regularizedGaussHGFunSeries`,
  `Complex.hasSum_norm_choose_mul_coeff_regularizedGaussHGFunSeries` — the absolutely convergent
  binomial double series of `𝐅(a, b; c; u + z)` in powers of `u` and `z` for `‖u‖ + ‖z‖ < 1`.
* `Complex.add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one` — the recurrence
  `(n + 1)(c + n) 𝐅ₙ₊₁ = (a + n)(b + n) 𝐅ₙ` for all parameters.
* `Complex.coeff_regularizedGaussHGFunSeries_eq_sub_mul_add_mul` — the shift of DLMF 15.5.15 for
  the coefficients of the series, which holds for every `z`; the Gauss case of
  `Complex.regularizedHGFunCoeff_shift_bottom`.
* `Complex.analyticAt_uncurry_regularizedGaussHGFun`, `AnalyticAt.regularizedGaussHGFun`,
  `DifferentiableAt.regularizedGaussHGFun`, `DifferentiableWithinAt.regularizedGaussHGFun`,
  `DifferentiableOn.regularizedGaussHGFun`, `Differentiable.regularizedGaussHGFun` — joint
  analyticity of `(a, b, c, z) ↦ regularizedGaussHGFun a b c z` on `‖z‖ < 1` and composition with
  analytic or holomorphic maps on complex normed spaces.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology ENNReal

namespace Complex

open scoped ComplexConjugate in
/-- Conjugating the parameters and argument conjugates the regularized Gauss series. -/
theorem regularizedGaussHGFun_conj (a b c z : ℂ) :
    regularizedGaussHGFun (conj a) (conj b) (conj c) (conj z) =
      conj (regularizedGaussHGFun a b c z) := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun,
    regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun]
  simpa using regularizedHGFun_map_conj {a, b} {c} z

private theorem regularizedHGFunCoeff_pair_singleton (a b c : ℂ) (k : ℕ) :
    regularizedHGFunCoeff {a, b} {c} k = (regularizedGaussHGFunSeries a b c).coeff k := by
  rw [regularizedGaussHGFunSeries, regularizedHGFunSeries_coeff]

/-- On the open unit disk `‖z‖ < 1`, the regularized Gauss hypergeometric power series converges
to `regularizedGaussHGFun a b c z`. -/
theorem hasSum_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      (regularizedGaussHGFun a b c z) := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun]
  simpa only [regularizedHGFunSeries_coeff] using
    hasSum_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- On the open unit disk `‖z‖ < 1`, the regularized Gauss hypergeometric power series converges
absolutely. -/
theorem summable_norm_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖(regularizedGaussHGFunSeries a b c).coeff n * z ^ n‖ := by
  rw [regularizedGaussHGFunSeries]
  simpa only [regularizedHGFunSeries_coeff] using
    summable_norm_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- The regularized Gaussian hypergeometric function is represented on the open unit ball by
`regularizedGaussHGFunSeries a b c`, for all complex parameters `a`, `b`, `c`. -/
theorem hasFPowerSeriesOnBall_regularizedGaussHGFun (a b c : ℂ) :
    HasFPowerSeriesOnBall (regularizedGaussHGFun a b c)
      (regularizedGaussHGFunSeries a b c) 0 1 :=
  ((regularizedGaussHGFunSeries a b c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (radius_regularizedGaussHGFunSeries_ge_one a b c))).mono
    zero_lt_one (radius_regularizedGaussHGFunSeries_ge_one a b c)

/-- For any complex parameters `a`, `b`, `c`, `regularizedGaussHGFun a b c` is analytic at every
point of the open unit disk. -/
theorem analyticAt_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (regularizedGaussHGFun a b c) z := by
  have hfun : regularizedGaussHGFun a b c = regularizedHGFun {a, b} {c} := by
    ext w
    rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, regularizedHGFun]
  rw [hfun]
  exact analyticAt_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
    (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- For any complex parameters `a`, `b`, `c`, `regularizedGaussHGFun a b c` is analytic on the open
unit disk. -/
theorem analyticOnNhd_regularizedGaussHGFun (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHGFun a b c) (Metric.ball 0 1) := fun _ hz =>
  analyticAt_regularizedGaussHGFun a b c (by simpa using hz)

/-- The defining `tsum` expansion of `regularizedGaussHGFun a b c z` in powers of `z`. -/
theorem regularizedGaussHGFun_eq_tsum_coeff_mul_pow (a b c z : ℂ) :
    regularizedGaussHGFun a b c z =
      ∑' n : ℕ, (regularizedGaussHGFunSeries a b c).coeff n * z ^ n := by
  simp [regularizedGaussHGFun, FormalMultilinearSeries.sum, mul_comm]

/-- The regularized Gauss function is the sum of the series with generalized hypergeometric
coefficients for upper parameters `{a, b}` and lower parameter `{c}`, for every `z`. -/
theorem regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff (a b c z : ℂ) :
    regularizedGaussHGFun a b c z =
      ∑' n : ℕ, regularizedHGFunCoeff {a, b} {c} n * z ^ n := by
  simpa only [regularizedHGFunCoeff_pair_singleton] using
    regularizedGaussHGFun_eq_tsum_coeff_mul_pow a b c z

/-- At `z = 0`, the regularized Gaussian hypergeometric function evaluates to `(Gamma c)⁻¹` for all
complex parameters `a`, `b`, `c`. -/
@[simp]
theorem regularizedGaussHGFun_zero (a b c : ℂ) :
    regularizedGaussHGFun a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun, regularizedHGFun_zero]
  simp [regularizedHGFunCoeff]

/-- Off the poles of `Γ`, the regularized and the ordinary Gauss hypergeometric functions differ
by the factor `Γ(c)`: `Γ(c) 𝐅(a, b; c; z) = ₂F₁(a, b; c; z)`. This is Mathlib's
`Complex.ordinaryHypergeometric_div_Gamma_eq` with the division cleared. -/
theorem Gamma_mul_regularizedGaussHGFun {a b c z : ℂ} (hc : ∀ j : ℕ, c ≠ -j) :
    Gamma c * regularizedGaussHGFun a b c z = ₂F₁ a b c z := by
  rw [← ordinaryHypergeometric_div_Gamma_eq hc, mul_div_cancel₀ _ (Gamma_ne_zero hc)]

/-- On the open unit disk, the power series of `regularizedGaussHGFun a b c` is summable. -/
theorem summable_coeff_regularizedGaussHGFunSeries_mul_pow (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n := by
  simpa only [← regularizedHGFunCoeff_pair_singleton] using
    (summable_norm_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz).of_norm

/-- When the first upper parameter is a nonpositive integer `-n`, the regularized Gauss
hypergeometric series terminates after `n + 1` terms. -/
theorem regularizedGaussHGFun_neg_natCast_eq_sum (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-n) b c z =
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval b /
          (k ! * Gamma (c + k)) * z ^ k := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun]
  simpa only [regularizedHGFunCoeff_pair_singleton, coeff_regularizedGaussHGFunSeries] using
    regularizedHGFun_eq_sum_range_of_neg_natCast_mem (a := {-(n : ℂ), b}) (b := {c}) (by simp) z

/-- Binomial-coefficient form of the terminating regularized Gauss hypergeometric polynomial
(regularized form of DLMF 15.2.4). -/
theorem regularizedGaussHGFun_neg_natCast (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-n) b c z =
      ∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * n.choose k * (ascPochhammer ℂ k).eval b / Gamma (c + k) * z ^ k := by
  rw [regularizedGaussHGFun_neg_natCast_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp

/-- With first upper parameter `0`, `regularizedGaussHGFun 0 b c z` reduces to `(Gamma c)⁻¹` at
every complex argument `z`. -/
@[simp]
theorem regularizedGaussHGFun_zero_left (b c z : ℂ) :
    regularizedGaussHGFun 0 b c z = (Gamma c)⁻¹ := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun,
    regularizedHGFun_of_zero_mem (by simp)]
  simp

/-- With second upper parameter `0`, `regularizedGaussHGFun a 0 c z` reduces to `(Gamma c)⁻¹` at
every complex argument `z`. -/
@[simp]
theorem regularizedGaussHGFun_zero_right (a c z : ℂ) :
    regularizedGaussHGFun a 0 c z = (Gamma c)⁻¹ := by
  rw [funext_iff.mp (regularizedGaussHGFun_symm a 0 c) z, regularizedGaussHGFun_zero_left]

/-- When the first upper parameter is a nonpositive integer `-n`, the regularized Gauss
hypergeometric series converges to `regularizedGaussHGFun (-n) b c z` at every complex `z`. -/
theorem hasSum_regularizedGaussHGFun_neg_natCast (b c z : ℂ) (n : ℕ) :
    HasSum (fun k : ℕ => (regularizedGaussHGFunSeries (-n) b c).coeff k * z ^ k)
      (regularizedGaussHGFun (-n) b c z) := by
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, ← regularizedHGFun]
  simpa only [regularizedHGFunSeries_coeff] using
    hasSum_regularizedHGFun_of_neg_natCast_mem (a := {-(n : ℂ), b}) (b := {c}) (n := n)
      (by simp) z

/-- The zeroth coefficient of `regularizedGaussHGFunSeries a b c` is `(Gamma c)⁻¹`. -/
@[simp]
theorem coeff_regularizedGaussHGFunSeries_zero (a b c : ℂ) :
    (regularizedGaussHGFunSeries a b c).coeff 0 = (Gamma c)⁻¹ := by
  simp [coeff_regularizedGaussHGFunSeries]

/-- The coefficients `𝐅ₙ` of the regularized Gauss series satisfy, for all complex parameters,
the pole-safe recurrence `(n + 1)(c + n) 𝐅ₙ₊₁ = (a + n)(b + n) 𝐅ₙ`: the Gauss case of
`Complex.add_one_mul_prod_mul_regularizedHGFunCoeff_add_one`. -/
theorem add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a b c : ℂ) (n : ℕ) :
    (n + 1) * (c + n) * (regularizedGaussHGFunSeries a b c).coeff (n + 1) =
      (a + n) * (b + n) * (regularizedGaussHGFunSeries a b c).coeff n := by
  simpa only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] using
    add_one_mul_prod_mul_regularizedHGFunCoeff_add_one {a, b} {c} n

/-- The coefficients of the regularized Gauss series satisfy the contiguous shift in `c` and `a`
of DLMF 15.5.15, for all complex parameters: the `n`-th coefficient of `𝐅(a, b; c; ·)` is
`c − a` times that of `𝐅(a, b; c + 1; ·)` plus `a` times that of `𝐅(a + 1, b; c + 1; ·)`. -/
theorem coeff_regularizedGaussHGFunSeries_eq_sub_mul_add_mul (a b c : ℂ) (n : ℕ) :
    (regularizedGaussHGFunSeries a b c).coeff n =
      (c - a) * (regularizedGaussHGFunSeries a b (c + 1)).coeff n +
        a * (regularizedGaussHGFunSeries (a + 1) b (c + 1)).coeff n := by
  simpa only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons,
    Multiset.cons_zero] using regularizedHGFunCoeff_shift_bottom a c {b} 0 n

/-- The Gauss case of `Complex.hasSum_regularizedHGFunCoeff_shift_bottom`, shifting `c` and `a`. -/
private theorem hasSum_coeff_regularizedGaussHGFunSeries_shift_bottom {a b c z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => (regularizedGaussHGFunSeries a b (c + 1)).coeff n * z ^ n) s₁)
    (h₂ : HasSum (fun n => (regularizedGaussHGFunSeries (a + 1) b (c + 1)).coeff n * z ^ n) s₂) :
    HasSum (fun n => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      ((c - a) * s₁ + a * s₂) := by
  simp only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons] at h₁ h₂ ⊢
  exact hasSum_regularizedHGFunCoeff_shift_bottom (b := 0) h₁ h₂

/-- The Gauss case of `Complex.hasSum_regularizedHGFunCoeff_shift_top`, shifting `b`. -/
private theorem hasSum_coeff_regularizedGaussHGFunSeries_shift_top {a b c z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => (regularizedGaussHGFunSeries a (b + 1) c).coeff n * z ^ n) s₁)
    (h₂ : HasSum (fun n =>
      (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n * z ^ n) s₂) :
    HasSum (fun n => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n) (s₁ - a * z * s₂) := by
  rw [regularizedGaussHGFunSeries_symm] at h₁ h₂ ⊢
  simp only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons] at h₁ h₂ ⊢
  simpa only [Multiset.prod_singleton, Multiset.cons_zero, mul_comm z a] using
    hasSum_regularizedHGFunCoeff_shift_top (a := {a}) (b := 0) h₁ h₂

/-- Recurrence relating `regularizedGaussHGFun (-(n + 1 : ℕ)) b c z` to lower-parameter values at
`c + 1`, valid at all complex parameters including nonpositive integer values of `c`. -/
theorem regularizedGaussHGFun_neg_natCast_succ_eq_sub (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) b c z =
      (c + n + 1) * regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) b (c + 1) z -
        (n + 1) * regularizedGaussHGFun (-n) b (c + 1) z := by
  have hshift : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
  have hs₂ := hasSum_regularizedGaussHGFun_neg_natCast b (c + 1) z n
  rw [← hshift] at hs₂
  have h := (hasSum_regularizedGaussHGFun_neg_natCast b c z (n + 1)).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_bottom
      (hasSum_regularizedGaussHGFun_neg_natCast b (c + 1) z (n + 1)) hs₂
  rw [hshift] at h
  push_cast at h ⊢
  linear_combination h

/-- Recurrence relating `regularizedGaussHGFun (-(n + 1 : ℕ)) b c z` to shifted-parameter values at
`b + 1`, valid at all complex parameters including nonpositive integer values of `c`. -/
theorem regularizedGaussHGFun_neg_natCast_succ_eq_add (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) b c z =
      regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) (b + 1) c z +
        (n + 1) * z * regularizedGaussHGFun (-n) (b + 1) (c + 1) z := by
  have hshift : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
  have hs₂ := hasSum_regularizedGaussHGFun_neg_natCast (b + 1) (c + 1) z n
  rw [← hshift] at hs₂
  have h := (hasSum_regularizedGaussHGFun_neg_natCast b c z (n + 1)).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_top
      (hasSum_regularizedGaussHGFun_neg_natCast (b + 1) c z (n + 1)) hs₂
  rw [hshift] at h
  push_cast at h ⊢
  linear_combination h

/-- The coefficients `C(m + i, m) 𝐅ₘ₊ᵢ` of `regularizedGaussHGFunSeries a b c` are
`(a)ₘ (b)ₘ / m!` times the coefficients of `regularizedGaussHGFunSeries (a + m) (b + m) (c + m)`,
so that the `m`-th Taylor coefficient of `𝐅(a, b; c; ·)` at a point is a multiple of
`𝐅(a + m, b + m; c + m; ·)` there. -/
theorem choose_mul_coeff_regularizedGaussHGFunSeries (a b c : ℂ) (m i : ℕ) :
    ((m + i).choose m : ℂ) * (regularizedGaussHGFunSeries a b c).coeff (m + i) =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b / m ! *
        (regularizedGaussHGFunSeries (a + m) (b + m) (c + m)).coeff i := by
  simp only [coeff_regularizedGaussHGFunSeries]
  rw [TauCeti.ascPochhammer_add_eval a m i, TauCeti.ascPochhammer_add_eval b m i,
    show c + ((m + i : ℕ) : ℂ) = c + m + i by push_cast; ring, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

/-- For `‖w‖ ≤ y < 1`, `‖𝐅(a, b; c; w)‖` is at most the majorant series
`∑ ‖𝐅ⱼ‖ yʲ` of the coefficients of `regularizedGaussHGFunSeries a b c`. -/
theorem norm_regularizedGaussHGFun_le_tsum (a b c : ℂ) {w : ℂ} {y : ℝ} (hw : ‖w‖ ≤ y)
    (hy : y < 1) :
    ‖regularizedGaussHGFun a b c w‖ ≤
      ∑' j, ‖(regularizedGaussHGFunSeries a b c).coeff j‖ * y ^ j := by
  have hy₀ : 0 ≤ y := (norm_nonneg w).trans hw
  have hs := (summable_coeff_regularizedGaussHGFunSeries_mul_pow a b c
    (z := (y : ℂ)) (by rwa [norm_real, Real.norm_of_nonneg hy₀])).norm
  simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy₀] at hs
  have hle (j : ℕ) : ‖(regularizedGaussHGFunSeries a b c).coeff j * w ^ j‖ ≤
      ‖(regularizedGaussHGFunSeries a b c).coeff j‖ * y ^ j := by
    rw [norm_mul, norm_pow]; gcongr
  have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [regularizedGaussHGFun_eq_tsum_coeff_mul_pow]
  exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hle hs' hs)

open Finset in
/-- For `‖u‖ + ‖z‖ < 1`, the norms of the terms `C(i + j, i) 𝐅ᵢ₊ⱼ uⁱ zʲ` of the binomial double
series of `𝐅(a, b; c; u + z)` sum to the majorant series `∑ ‖𝐅ₙ‖ (‖u‖ + ‖z‖)ⁿ`. -/
theorem hasSum_norm_choose_mul_coeff_regularizedGaussHGFunSeries (a b c : ℂ) {u z : ℂ}
    (h : ‖u‖ + ‖z‖ < 1) :
    HasSum (fun q : ℕ × ℕ => ‖((q.1 + q.2).choose q.1 : ℂ) *
        (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2)‖)
      (∑' n, ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * (‖u‖ + ‖z‖) ^ n) := by
  set g : ℕ × ℕ → ℝ := fun q => ‖((q.1 + q.2).choose q.1 : ℂ) *
    (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2)‖
  have hfib (n : ℕ) : ∑ q ∈ antidiagonal n, g q =
      ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * (‖u‖ + ‖z‖) ^ n := by
    rw [(Commute.all _ _).add_pow', mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    simp only [g, norm_mul, norm_pow, Complex.norm_natCast, hq, nsmul_eq_mul]
    ring
  have h₀ : 0 ≤ ‖u‖ + ‖z‖ := by positivity
  have hy : Summable fun n =>
      ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * (‖u‖ + ‖z‖) ^ n := by
    have := (summable_coeff_regularizedGaussHGFunSeries_mul_pow a b c
      (z := ((‖u‖ + ‖z‖ : ℝ) : ℂ)) (by rwa [norm_real, Real.norm_of_nonneg h₀])).norm
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg h₀] using this
  have hgs : Summable g := by
    rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff]
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun n => Summable.of_finite, hy.congr fun n => ?_⟩
    rw [tsum_fintype]
    exact ((sum_coe_sort (antidiagonal n) g).trans (hfib n)).symm
  have hgrp := hgs.hasSum.sum_antidiagonal
  rw [show (fun n => ∑ q ∈ antidiagonal n, g q) = _ from funext hfib] at hgrp
  have hg := hgs.hasSum
  rwa [← hgrp.tsum_eq] at hg

open Finset in
/-- For `‖u‖ + ‖z‖ < 1`, `𝐅(a, b; c; u + z)` is the sum of the binomial double series
`∑ C(i + j, i) 𝐅ᵢ₊ⱼ uⁱ zʲ` in powers of `u` and `z`. -/
theorem hasSum_choose_mul_coeff_regularizedGaussHGFunSeries (a b c : ℂ) {u z : ℂ}
    (h : ‖u‖ + ‖z‖ < 1) :
    HasSum (fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℂ) *
        (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2))
      (regularizedGaussHGFun a b c (u + z)) := by
  set f : ℕ × ℕ → ℂ := fun q => ((q.1 + q.2).choose q.1 : ℂ) *
    (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2)
  have hs : Summable f :=
    (hasSum_norm_choose_mul_coeff_regularizedGaussHGFunSeries a b c h).summable.of_norm
  have hgrp := hs.hasSum.sum_antidiagonal
  have hfib (n : ℕ) : ∑ q ∈ antidiagonal n, f q =
      (regularizedGaussHGFunSeries a b c).coeff n * (u + z) ^ n := by
    rw [(Commute.all _ _).add_pow', mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    simp only [f, hq, nsmul_eq_mul]
    ring
  rw [show (fun n => ∑ q ∈ antidiagonal n, f q) = _ from funext hfib] at hgrp
  have hF := hs.hasSum
  rwa [← (hasSum_regularizedGaussHGFun a b c ((norm_add_le _ _).trans_lt h)).unique hgrp] at hF

private theorem succ_mul_coeff_regularizedGaussHGFunSeries_succ (a b c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (n + 1) =
      a * b * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n := by
  have ha := (ascPochhammer_succ_eval n a).trans (ascPochhammer_eval_succ n a).symm
  have hb := (ascPochhammer_succ_eval n b).trans (ascPochhammer_eval_succ n b).symm
  have hn : (n : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero n
  have hc : c + ((n : ℂ) + 1) = c + 1 + n := by ring
  rw [coeff_regularizedGaussHGFunSeries, coeff_regularizedGaussHGFunSeries, ha, hb,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hc]
  field_simp

/-- On the open unit disk, the derivative of `regularizedGaussHGFun a b c` is
`a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1)` (DLMF 15.5.1 in regularized form). -/
theorem deriv_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (regularizedGaussHGFun a b c) z =
      a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z := by
  have hz' : ‖z‖ₑ < 1 := by rwa [← ofReal_norm, ENNReal.ofReal_lt_one]
  have hp : HasFPowerSeriesOnBall (regularizedGaussHGFun a b c)
      (FormalMultilinearSeries.ofScalars ℂ (regularizedGaussHGFunSeries a b c).coeff) 0 1 := by
    simpa using hasFPowerSeriesOnBall_regularizedGaussHGFun a b c
  have hd := hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz' 1
  rw [iteratedDeriv_one] at hd
  have hsum : Summable fun k : ℕ =>
      (k.descFactorial 1 : ℂ) * (regularizedGaussHGFunSeries a b c).coeff k * z ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_coeff_regularizedGaussHGFunSeries_mul_pow (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b)).congr fun n => ?_
    simp only [Nat.descFactorial_one, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one,
      succ_mul_coeff_regularizedGaussHGFunSeries_succ, mul_assoc]
  rw [hd, hsum.tsum_eq_zero_add]
  simp only [Nat.descFactorial_one, Nat.cast_zero, zero_mul, zero_add, add_tsub_cancel_right,
    Nat.cast_add, Nat.cast_one, succ_mul_coeff_regularizedGaussHGFunSeries_succ, mul_assoc,
    regularizedGaussHGFun_eq_tsum_coeff_mul_pow, ← tsum_mul_left]

/-- `HasDerivAt` form of `Complex.deriv_regularizedGaussHGFun` on the open unit disk. -/
theorem hasDerivAt_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (regularizedGaussHGFun a b c)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z) z := by
  rw [← deriv_regularizedGaussHGFun a b c hz]
  exact (analyticAt_regularizedGaussHGFun a b c hz).differentiableAt.hasDerivAt

/-- Regularized Gauss contiguous shift in `c` and `a` on the open unit disk (DLMF 15.5.15):
`𝐅(a, b; c; z) = (c - a) 𝐅(a, b; c + 1; z) + a 𝐅(a + 1, b; c + 1; z)`. -/
theorem regularizedGaussHGFun_eq_sub_mul_add_mul (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      (c - a) * regularizedGaussHGFun a b (c + 1) z +
        a * regularizedGaussHGFun (a + 1) b (c + 1) z :=
  (hasSum_regularizedGaussHGFun a b c hz).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_bottom
      (hasSum_regularizedGaussHGFun a b (c + 1) hz)
      (hasSum_regularizedGaussHGFun (a + 1) b (c + 1) hz)

/-- Regularized Gauss contiguous shift in `b` on the open unit disk (DLMF 15.5.16_5):
`𝐅(a, b; c; z) = 𝐅(a, b + 1; c; z) - a z 𝐅(a + 1, b + 1; c + 1; z)`. -/
theorem regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      regularizedGaussHGFun a (b + 1) c z -
        a * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z :=
  (hasSum_regularizedGaussHGFun a b c hz).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_top (hasSum_regularizedGaussHGFun a (b + 1) c hz)
      (hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz)

/-- Regularized differential-contiguous relation lowering `c` on the open unit disk (DLMF 15.5.4):
`z * deriv (𝐅(a, b; c + 1)) z + c * 𝐅(a, b; c + 1; z) = 𝐅(a, b; c; z)`. -/
theorem mul_deriv_regularizedGaussHGFun_add_mul_eq (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (regularizedGaussHGFun a b (c + 1)) z + c * regularizedGaussHGFun a b (c + 1) z =
      regularizedGaussHGFun a b c z := by
  have h₁ := regularizedGaussHGFun_eq_sub_mul_add_mul a b c hz
  have h₂ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul b a (c + 1) hz
  rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b (a + 1),
    regularizedGaussHGFun_symm (b + 1) (a + 1)] at h₂
  rw [deriv_regularizedGaussHGFun a b (c + 1) hz]
  linear_combination -h₁ + a * h₂

/-- Regularized differential-contiguous relation raising `b` on the open unit disk (DLMF 15.5.3):
`z * deriv (𝐅(a, b; c)) z + b * 𝐅(a, b; c; z) = b * 𝐅(a, b + 1; c; z)`. -/
theorem mul_deriv_regularizedGaussHGFun_add_mul_eq_mul (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (regularizedGaussHGFun a b c) z + b * regularizedGaussHGFun a b c z =
      b * regularizedGaussHGFun a (b + 1) c z := by
  rw [deriv_regularizedGaussHGFun a b c hz]
  linear_combination b * regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz

/-- Regularized differential-contiguous relation lowering `b` on the open unit disk (DLMF 15.5.19):
`z * (1 - z) * deriv (𝐅(a, b; c)) z` equals
`(c - b) * 𝐅(a, b - 1; c; z) - (c - b - a * z) * 𝐅(a, b; c; z)`. -/
theorem mul_one_sub_mul_deriv_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (regularizedGaussHGFun a b c) z =
      (c - b) * regularizedGaussHGFun a (b - 1) c z -
        (c - b - a * z) * regularizedGaussHGFun a b c z := by
  have h₁ := regularizedGaussHGFun_eq_sub_mul_add_mul b (a + 1) c hz
  rw [regularizedGaussHGFun_symm b (a + 1), regularizedGaussHGFun_symm b (a + 1),
    regularizedGaussHGFun_symm (b + 1) (a + 1)] at h₁
  have h₂ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul b a c hz
  rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b (a + 1),
    regularizedGaussHGFun_symm (b + 1) (a + 1)] at h₂
  have h₃ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a (b - 1) c hz
  rw [sub_add_cancel] at h₃
  rw [deriv_regularizedGaussHGFun a b c hz]
  linear_combination -a * z * h₁ - a * z * h₂ - (c - b) * h₃

private theorem differentiable_coeff_regularizedGaussHGFunSeries_mul_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {fa fb fc fz : E → ℂ}
    (ha : Differentiable ℂ fa) (hb : Differentiable ℂ fb)
    (hc : Differentiable ℂ fc) (hz : Differentiable ℂ fz) (n : ℕ) :
    Differentiable ℂ fun w =>
      (regularizedGaussHGFunSeries (fa w) (fb w) (fc w)).coeff n * fz w ^ n := by
  simp only [coeff_regularizedGaussHGFunSeries, div_eq_mul_inv, mul_inv]
  have _ : Differentiable ℂ fun w => (Gamma (fc w + n))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  fun_prop

private theorem norm_regularizedGaussHGFun_term_add_le {a b c z : ℂ} {M k : ℕ} {CΓ r : ℝ}
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : 1 ≤ (c + ((M + 1 : ℕ) : ℂ)).re)
    (hCΓ : ‖(Gamma (c + ((M + 1 : ℕ) : ℂ)))⁻¹‖ ≤ CΓ) (hz : ‖z‖ ≤ r) :
    ‖(regularizedGaussHGFunSeries a b c).coeff (M + 1 + k) * z ^ (M + 1 + k)‖ ≤
      CΓ * (M.ascFactorial (M + 1) : ℝ) ^ 2 * r ^ (M + 1) *
        ‖(regularizedGaussHGFunSeries ((2 * M + 1 : ℕ) : ℂ) ((2 * M + 1 : ℕ) : ℂ) 1).coeff k *
          (r : ℂ) ^ k‖ := by
  have hr₀ : 0 ≤ r := (norm_nonneg z).trans hz
  have hCΓ₀ : 0 ≤ CΓ := (norm_nonneg _).trans hCΓ
  let P : ℝ := M.ascFactorial (M + 1)
  have hΓk : ‖Gamma (c + ((M + 1 + k : ℕ) : ℂ))‖⁻¹ ≤ CΓ / k ! := by
    rw [← norm_inv, Nat.cast_add, ← add_assoc]
    exact (norm_inv_Gamma_add_natCast_le hc k).trans
      (div_le_div_of_nonneg_right hCΓ (Nat.cast_nonneg _))
  have hM2 : M + (M + 1) = 2 * M + 1 := by omega
  have hpM : (M.ascFactorial (M + 1 + k) : ℝ) = P * ((2 * M + 1).ascFactorial k : ℝ) := by
    rw [← Nat.ascFactorial_mul_ascFactorial M (M + 1) k, hM2, Nat.cast_mul]
  -- Compare with the positive majorant series `𝐅(2M + 1, 2M + 1; 1; r)`.
  have hk_coeff :
      ‖(regularizedGaussHGFunSeries ((2 * M + 1 : ℕ) : ℂ) ((2 * M + 1 : ℕ) : ℂ) 1).coeff k *
          (r : ℂ) ^ k‖ =
        ((2 * M + 1).ascFactorial k : ℝ) ^ 2 / (k ! * k !) * r ^ k := by
    rw [coeff_regularizedGaussHGFunSeries, add_comm (1 : ℂ) k, Gamma_nat_eq_factorial,
      ascPochhammer_nat_eq_natCast_ascFactorial]
    simp [abs_of_nonneg hr₀, sq]
  rw [hk_coeff, coeff_regularizedGaussHGFunSeries, pow_add z (M + 1) k, div_eq_mul_inv, mul_inv]
  simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  have ha_le := (TauCeti.norm_ascPochhammer_eval_le_ascFactorial (M + 1 + k) ha).trans_eq hpM
  have hb_le := (TauCeti.norm_ascPochhammer_eval_le_ascFactorial (M + 1 + k) hb).trans_eq hpM
  have hinv_fac : ((((M + 1 + k)! : ℕ) : ℝ))⁻¹ ≤ ((k ! : ℝ))⁻¹ :=
    inv_anti₀ (mod_cast Nat.factorial_pos k) (mod_cast Nat.factorial_le (Nat.le_add_left k (M + 1)))
  calc ‖(ascPochhammer ℂ (M + 1 + k)).eval a‖ *
          ‖(ascPochhammer ℂ (M + 1 + k)).eval b‖ *
          (((((M + 1 + k)! : ℕ) : ℝ))⁻¹ * ‖Gamma (c + ↑(M + 1 + k))‖⁻¹) *
          (‖z‖ ^ (M + 1) * ‖z‖ ^ k)
      ≤ (P * ((2 * M + 1).ascFactorial k : ℝ)) * (P * ((2 * M + 1).ascFactorial k : ℝ)) *
          (((k ! : ℝ))⁻¹ * (CΓ / k !)) * (r ^ (M + 1) * r ^ k) := by gcongr
    _ = CΓ * P ^ 2 * r ^ (M + 1) *
          (((2 * M + 1).ascFactorial k : ℝ) ^ 2 / (k ! * k !) * r ^ k) := by ring

private theorem exists_summable_bound_regularizedGaussHGFun_polydisc {v₀ : Fin 4 → ℂ}
    (hv₀ : ‖v₀ 3‖ < 1) :
    ∃ δ > 0, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ w ∈ Metric.ball v₀ δ,
      ‖(regularizedGaussHGFunSeries (w 0) (w 1) (w 2)).coeff n * w 3 ^ n‖ ≤ u n := by
  let δ : ℝ := (1 - ‖v₀ 3‖) / 2
  let r : ℝ := (1 + ‖v₀ 3‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hr₀ : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg (v₀ 3)]
  have hr_norm : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr₀]; dsimp [r]; linarith
  -- On the compact closed ball `K` around `v₀`, all parameters are bounded and `‖w 3‖ ≤ r < 1`.
  let K : Set (Fin 4 → ℂ) := Metric.closedBall v₀ δ
  have hK : IsCompact K := isCompact_closedBall v₀ δ
  obtain ⟨M, hM⟩ := exists_nat_gt (‖v₀‖ + δ + 1)
  have hΓ_cont : Continuous fun w : Fin 4 → ℂ => (Gamma (w 2 + ((M + 1 : ℕ) : ℂ)))⁻¹ :=
    (differentiable_one_div_Gamma.comp (by fun_prop)).continuous
  obtain ⟨CΓ, hCΓ⟩ := hK.exists_bound_of_continuousOn hΓ_cont.continuousOn
  have hfin (n : ℕ) : ∃ B : ℝ, ∀ w ∈ K,
      ‖(regularizedGaussHGFunSeries (w 0) (w 1) (w 2)).coeff n * w 3 ^ n‖ ≤ B :=
    hK.exists_bound_of_continuousOn
      (differentiable_coeff_regularizedGaussHGFunSeries_mul_pow
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) n).continuous.continuousOn
  choose Bf hBf using hfin
  -- Bound the first `M + 1` terms by compactness and the tail by `𝐅(2M + 1, 2M + 1; 1; r)`.
  let C : ℝ := CΓ * (M.ascFactorial (M + 1) : ℝ) ^ 2 * r ^ (M + 1)
  let u : ℕ → ℝ := fun n => if n < M + 1 then Bf n else
    C * ‖(regularizedGaussHGFunSeries ((2 * M + 1 : ℕ) : ℂ) ((2 * M + 1 : ℕ) : ℂ) 1).coeff
      (n - (M + 1)) * (r : ℂ) ^ (n - (M + 1))‖
  refine ⟨δ, hδ, u, ?_, fun n w hw => ?_⟩
  · rw [← summable_nat_add_iff (M + 1)]
    refine ((summable_coeff_regularizedGaussHGFunSeries_mul_pow
      ((2 * M + 1 : ℕ) : ℂ) ((2 * M + 1 : ℕ) : ℂ) 1 hr_norm).norm.mul_left C).congr fun k => ?_
    dsimp only [u]
    split_ifs with h
    · omega
    · rw [Nat.add_sub_cancel]
  · have hwK : w ∈ K := Metric.ball_subset_closedBall hw
    have hw_sub : ‖w - v₀‖ ≤ δ := mem_closedBall_iff_norm.mp hwK
    have hw_coord (i : Fin 4) : ‖w i‖ ≤ ‖v₀ i‖ + δ := by
      have hi : ‖w i - v₀ i‖ ≤ δ := (norm_le_pi_norm (w - v₀) i).trans hw_sub
      linarith [norm_le_norm_add_norm_sub' (w i) (v₀ i)]
    dsimp only [u]
    split_ifs with hlt
    · exact hBf n w hwK
    · obtain ⟨k, rfl⟩ : ∃ k, n = M + 1 + k :=
        ⟨n - (M + 1), (Nat.add_sub_of_le (not_lt.mp hlt)).symm⟩
      rw [Nat.add_sub_cancel_left]
      have hM_coord (i : Fin 4) : ‖w i‖ ≤ M - 1 := by
        linarith [hw_coord i, norm_le_pi_norm v₀ i]
      refine norm_regularizedGaussHGFun_term_add_le
        ((hM_coord 0).trans (by linarith)) ((hM_coord 1).trans (by linarith)) ?_
        (hCΓ w hwK) ((hw_coord 3).trans_eq (by dsimp [δ, r]; ring))
      have hre := neg_le_of_abs_le ((Complex.abs_re_le_norm (w 2)).trans (hM_coord 2))
      simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
      linarith

/-- The regularized Gaussian hypergeometric function is jointly analytic in `(a, b, c, z)` at every
point where `‖z‖ < 1`. -/
theorem analyticAt_uncurry_regularizedGaussHGFun {p : ℂ × ℂ × ℂ × ℂ} (hp : ‖p.2.2.2‖ < 1) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      regularizedGaussHGFun q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  let e : ℂ × ℂ × ℂ × ℂ → Fin 4 → ℂ := fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  have he : AnalyticAt ℂ e p := AnalyticAt.pi fun i => by
    fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_fst.comp analyticAt_snd
    · exact analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    · exact analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  obtain ⟨δ, hδ, u, hu, hbound⟩ := exists_summable_bound_regularizedGaussHGFun_polydisc
    (v₀ := e p) hp
  -- Uniform convergence of the holomorphic partial sums on `ball (e p) δ` yields holomorphy, hence
  -- analyticity.
  let F : ℕ → (Fin 4 → ℂ) → ℂ := fun n w =>
    (regularizedGaussHGFunSeries (w 0) (w 1) (w 2)).coeff n * w 3 ^ n
  let g : (Fin 4 → ℂ) → ℂ := fun w => ∑' n, F n w
  have hF_diff (n : ℕ) : Differentiable ℂ (F n) :=
    differentiable_coeff_regularizedGaussHGFunSeries_mul_pow
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) n
  have hg_anal : AnalyticAt ℂ g (e p) :=
    ((tendstoUniformlyOn_tsum hu hbound).differentiableOn
      (Eventually.of_forall fun s => DifferentiableOn.fun_sum fun n _ =>
        (hF_diff n).differentiableOn)
      Metric.isOpen_ball).analyticAt_of_finiteDimensional
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hgf : g ∘ e = fun q : ℂ × ℂ × ℂ × ℂ =>
      regularizedGaussHGFun q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    ext q
    simp [g, F, e, regularizedGaussHGFun_eq_tsum_coeff_mul_pow]
  exact hgf ▸ hg_anal.comp he

/-- `Complex.regularizedGaussHGFun` composed with four analytic functions is analytic wherever the
fourth function takes values in the open unit disk. -/
theorem _root_.AnalyticAt.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : AnalyticAt ℂ fa x) (hb : AnalyticAt ℂ fb x)
    (hc : AnalyticAt ℂ fc x) (hz : AnalyticAt ℂ fz x) (hz_lt : ‖fz x‖ < 1) :
    AnalyticAt ℂ (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticAt_uncurry_regularizedGaussHGFun hz_lt).comp (ha.prod (hb.prod (hc.prod hz)))

/-- `Complex.regularizedGaussHGFun` composed with four complex-differentiable functions at `x` is
complex-differentiable at `x` when `‖fz x‖ < 1`. -/
theorem _root_.DifferentiableAt.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : DifferentiableAt ℂ fa x) (hb : DifferentiableAt ℂ fb x)
    (hc : DifferentiableAt ℂ fc x) (hz : DifferentiableAt ℂ fz x) (hz_lt : ‖fz x‖ < 1) :
    DifferentiableAt ℂ (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticAt_uncurry_regularizedGaussHGFun hz_lt).differentiableAt.comp x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- `Complex.regularizedGaussHGFun` composed with four functions complex-differentiable within `s`
at `x` is complex-differentiable within `s` at `x` when `‖fz x‖ < 1`. -/
theorem _root_.DifferentiableWithinAt.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} {x : E}
    (ha : DifferentiableWithinAt ℂ fa s x) (hb : DifferentiableWithinAt ℂ fb s x)
    (hc : DifferentiableWithinAt ℂ fc s x) (hz : DifferentiableWithinAt ℂ fz s x)
    (hz_lt : ‖fz x‖ < 1) :
    DifferentiableWithinAt ℂ
      (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) s x :=
  (analyticAt_uncurry_regularizedGaussHGFun hz_lt).differentiableAt.comp_differentiableWithinAt x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- `Complex.regularizedGaussHGFun` composed with four functions complex-differentiable on `s` is
complex-differentiable on `s` when `‖fz x‖ < 1` on `s`. -/
theorem _root_.DifferentiableOn.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E}
    (ha : DifferentiableOn ℂ fa s) (hb : DifferentiableOn ℂ fb s)
    (hc : DifferentiableOn ℂ fc s) (hz : DifferentiableOn ℂ fz s)
    (hz_lt : ∀ x ∈ s, ‖fz x‖ < 1) :
    DifferentiableOn ℂ (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) s :=
  fun x hx => (ha x hx).regularizedGaussHGFun (hb x hx) (hc x hx) (hz x hx) (hz_lt x hx)

/-- `Complex.regularizedGaussHGFun` composed with four complex-differentiable functions is
complex-differentiable everywhere when `‖fz x‖ < 1` everywhere. -/
theorem _root_.Differentiable.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ}
    (ha : Differentiable ℂ fa) (hb : Differentiable ℂ fb)
    (hc : Differentiable ℂ fc) (hz : Differentiable ℂ fz) (hz_lt : ∀ x, ‖fz x‖ < 1) :
    Differentiable ℂ fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w) :=
  fun x => (ha x).regularizedGaussHGFun (hb x) (hc x) (hz x) (hz_lt x)

/-- Regularized three-term contiguous relation raising `a`, `b` and `c` on the open unit disk:
`𝐅(a, b; c; z) = c (1 - z) 𝐅(a + 1, b + 1; c + 1; z) + (c - a)(c - b) z 𝐅(a + 1, b + 1; c + 2; z)`,
for all complex `a`, `b`, `c`. -/
theorem regularizedGaussHGFun_eq_mul_one_sub_mul_add_mul (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      c * (1 - z) * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z +
        (c - a) * (c - b) * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) z := by
  -- Multiplied by `a`, the relation is a combination of the shifts in `a`, `b` and `c`.
  have hmul (a : ℂ) : a * regularizedGaussHGFun a b c z =
      a * (c * (1 - z) * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z +
        (c - a) * (c - b) * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) z) := by
    have h₂ := regularizedGaussHGFun_eq_sub_mul_add_mul b a c hz
    rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b a,
      regularizedGaussHGFun_symm (b + 1) a] at h₂
    have h₅ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz
    have h₇ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b (c + 1) hz
    rw [show c + 1 + 1 = c + 2 by ring] at h₇
    have h₉ := regularizedGaussHGFun_eq_sub_mul_add_mul a (b + 1) c hz
    linear_combination -(c - a) * h₂ - (c - a) * (c - b) * h₇ + c * h₅ + c * h₉
  -- Both sides are continuous in `a`, so the relation extends from `a ≠ 0` to `a = 0`.
  have hd (k : ℂ) : Differentiable ℂ fun a => regularizedGaussHGFun (a + 1) (b + 1) (c + k) z :=
    Differentiable.regularizedGaussHGFun (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      fun _ => hz
  have hL : Continuous fun a => regularizedGaussHGFun a b c z :=
    (Differentiable.regularizedGaussHGFun differentiable_id (differentiable_const _)
      (differentiable_const _) (differentiable_const _) fun _ => hz).continuous
  have hR : Continuous fun a => c * (1 - z) * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z +
      (c - a) * (c - b) * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) z :=
    (continuous_const.mul (hd 1).continuous).add
      ((((continuous_const.sub continuous_id).mul continuous_const).mul continuous_const).mul
        (hd 2).continuous)
  have hext := hL.ext_on (dense_compl_singleton 0) hR fun a' ha' =>
    mul_left_cancel₀ (Set.mem_compl_singleton_iff.mp ha') (hmul a')
  exact congrFun hext a

/-- **Gauss's hypergeometric equation** (DLMF 15.10.1): on the open unit disk, `w = 𝐅(a, b; c; ·)`
satisfies `z (1 - z) w''(z) + (c - (a + b + 1) z) w'(z) - a b w(z) = 0`, for all complex `a`, `b`,
`c`. -/
theorem regularizedGaussHGFun_ode (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv^[2] (regularizedGaussHGFun a b c) z +
      (c - (a + b + 1) * z) * deriv (regularizedGaussHGFun a b c) z -
      a * b * regularizedGaussHGFun a b c z = 0 := by
  have hev : deriv (regularizedGaussHGFun a b c) =ᶠ[𝓝 z]
      fun w => a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    exact deriv_regularizedGaussHGFun a b c (mem_ball_zero_iff.1 hw)
  have h2 : deriv^[2] (regularizedGaussHGFun a b c) z =
      a * b * deriv (regularizedGaussHGFun (a + 1) (b + 1) (c + 1)) z := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hev.deriv_eq, deriv_const_mul]
    exact (analyticAt_regularizedGaussHGFun _ _ _ hz).differentiableAt
  -- With `z 𝐅'(a + 1, b + 1; c + 1) = 𝐅(a + 1, b + 1; c) - c 𝐅(a + 1, b + 1; c + 1)`, the equation
  -- is a combination of the contiguous relations shifting `b` and `c`.
  have h₁ := mul_deriv_regularizedGaussHGFun_add_mul_eq (a + 1) (b + 1) c hz
  have h₂ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz
  have h₃ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul (b + 1) a c hz
  have h₄ := regularizedGaussHGFun_eq_sub_mul_add_mul (b + 1) (a + 1) c hz
  rw [regularizedGaussHGFun_symm (b + 1) a, regularizedGaussHGFun_symm (b + 1) (a + 1),
    regularizedGaussHGFun_symm (b + 1 + 1) (a + 1)] at h₃
  rw [regularizedGaussHGFun_symm (b + 1) (a + 1), regularizedGaussHGFun_symm (b + 1) (a + 1),
    regularizedGaussHGFun_symm (b + 1 + 1) (a + 1)] at h₄
  rw [h2, deriv_regularizedGaussHGFun a b c hz]
  linear_combination a * b * (1 - z) * h₁ - a * b * h₂ - a * b * h₃ - a * b * z * h₄


end Complex
