/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Regularized hypergeometric functions `ₚF_q` and `₀F₁`

Mathlib defines the regularized hypergeometric function `Complex.regularizedHGFun a b` as the sum
of its power series. This file records that series as a `HasSum` statement, develops general
convergence, differentiation, coefficient recurrences, and terminating-polynomial properties of
`regularizedHGFun a b`, and establishes the theory of the function
`₀F₁(; b; z) = ∑ zⁿ / (n! Γ(b + n))` (`a = 0`, `b = {b}`) underlying the Bessel and Airy
functions. (The regularized Gauss hypergeometric function `Complex.regularizedGaussHGFun` is
developed in `TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss`, and the joint
analyticity of `regularizedHGFun` in its parameters and argument, including that of `₀F₁(; b; z)`
in `(b, z)`, in `TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic`.)

For every complex `b`, Mathlib provides the contiguous relation
`₀F₁(; b; z) = b ₀F₁(; b + 1; z) + z ₀F₁(; b + 2; z)`.
For every pair of complex parameters `a`, `b`, the product `₀F₁(; a; z) ₀F₁(; b; z)` expands as
an everywhere convergent power series with coefficients
`(a + b + n - 1)_n / (n! Γ(a + n) Γ(b + n))`, valid without pole exclusions on `a` or `b`.
For real `b` and real `y` the value is real, given by the real series `∑ yⁿ / (n! Γ(b + n))`;
it has derivative `₀F₁(; b + 1; y)` in `y`.
Conjugating all the parameters and the argument conjugates the value of
`regularizedHGFun a b`, so for real `b` the function `₀F₁(; b; ·)` commutes with complex
conjugation. For `y ≥ 0` all terms after the first are nonnegative when `b > -1`, so
`₀F₁(; b; y) ≥ 1 / Γ(b)`, which is positive when `b > 0`.
For general parameter multisets, an upper parameter `-n` makes every coefficient of index greater
than `n` vanish, so the series terminates and the function is a polynomial of degree at most `n`,
with no condition on the lower parameters.

## Main results

* `Complex.add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one` — the coefficient recurrence
  `(n + 1) ∏ (bⱼ + n) cₙ₊₁ = ∏ (aᵢ + n) cₙ`, valid for all parameters.
* `Complex.mul_regularizedHGFunCoeff_cons_left` — the coefficient relation
  `(n + a₀) cₙ(a₀, 𝐚; 𝐛) = a₀ cₙ(a₀ + 1, 𝐚; 𝐛)` for an upper parameter, for all parameters.
* `Complex.regularizedHGFunCoeff_shift_bottom`, `Complex.regularizedHGFunCoeff_succ_shift_top`,
  `Complex.hasSum_regularizedHGFunCoeff_shift_bottom`,
  `Complex.hasSum_regularizedHGFunCoeff_shift_top` — the two shift relations of the regularized
  hypergeometric series, raising a lower and an upper parameter, for the coefficients (all
  parameters) and for the sums (wherever the series on the right converge).
* `Complex.hasSum_regularizedHGFun_of_mem_eball`,
  `Complex.summable_norm_regularizedHGFun_of_mem_eball` — `HasSum` and absolute convergence on the
  formal convergence ball of `regularizedHGFunSeries`.
* `Complex.hasSum_regularizedHGFun`, `Complex.tendsto_sum_range_ceil_regularizedHGFunCoeff` — the
  power series of `regularizedHGFun a b` converges to it everywhere when `a.card ≤ b.card` (and
  along ceiling-truncated partial sums), absolutely by `Complex.summable_norm_regularizedHGFun`.
* `Complex.differentiable_regularizedHGFun_of_card_le` — `regularizedHGFun a b` is entire when
  `a.card ≤ b.card`, and `Complex.hasSum_deriv_regularizedHGFun` expresses its derivative as the
  termwise differentiated series.
* `Complex.hasDerivAt_regularizedHGFun_zero_singleton` — the derivative of `₀F₁(; b; z)` is
  `₀F₁(; b + 1; z)`, the `a = 0`, `b = {b}` case of Mathlib's `Complex.hasDerivAt_regularizedHGFun`.
* `Complex.regularizedHGFun_zero_singleton_mul_sub_mul` — the product identity
  `𝐅(ν + 1; x) 𝐅(−ν; x) − x 𝐅(ν + 2; x) 𝐅(1 − ν; x) = −sin(πν)/π` for the regularized `₀F₁`.
* `Complex.hasDerivAt_regularizedHGFun_zero_singleton_mul_sq` — the derivative of
  `z ↦ ₀F₁(; b; A z²)` is `2 A z ₀F₁(; b + 1; A z²)`.
* `Complex.regularizedHGFun_zero_singleton_inv_mul_sq_ode` — the equation
  `x f'' + (2c − 1) f' − x f = 0` for `f(x) = 𝐅(c, x²/4)`, the regularized `₀F₁`.
* `Complex.regularizedHGFun_of_zero_mem` — when `0 ∈ a`, `regularizedHGFun a b` is constant and
  equals `(b.map Gamma).prod⁻¹`.
* `Complex.regularizedHGFunCoeff_cons_left` — adding an upper parameter `a₀` multiplies the
  `n`-th coefficient by `(a₀)ₙ`.
* `Complex.regularizedHGFunCoeff_cons_cons` — adding an upper parameter `a₀` and a lower
  parameter `b₀` multiplies the `n`-th coefficient by `(a₀)ₙ / Γ(b₀ + n)`.
* `Complex.Gamma_mul_regularizedHGFunCoeff_cons_right` — adding a lower parameter `y` off the
  poles of `Γ` and multiplying by `Γ(y)` divides the `n`-th coefficient by `(y)ₙ`.
* `Complex.regularizedHGFun_cons_cons_self` — an upper and a lower parameter equal to `d` cancel
  in the series up to the factor `Γ(d)⁻¹`.
* `Complex.regularizedHGFunCoeff_map_univ`,
  `Complex.differentiable_regularizedHGFunCoeff_map_univ_mul_pow` — for parameter vectors
  `α : Fin p → ℂ` and `β : Fin q → ℂ`, the coefficients as finite products, and each term of the
  series is entire in `(α, β, z)`.
* `Complex.regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add` — for `k ≤ n`, the `k`-th coefficient
  with the lower `Γ`-factors taken at `x + n`, `(𝐀)ₖ (𝐁 + k)ₙ₋ₖ/(k! Γ(𝐁 + n))`, for all parameters.
* `Complex.hasSum_regularizedHGFun_of_card_eq_add_one`,
  `Complex.summable_norm_regularizedHGFun_of_card_eq_add_one` — unit-disk `HasSum` and absolute
  convergence when `a.card = b.card + 1`; `Complex.hasSum_regularizedHGFun_of_card_le_add_one`
  combines both cases on the unit disk, `Complex.summable_norm_regularizedHGFun_of_card_le_add_one`
  gives absolute convergence on the disk for `p = q + 1` and everywhere for `p ≤ q`, and
  `Complex.radius_regularizedHGFunSeries_ge_one_of_card_le_add_one` bounds the radius below by `1`
  (`Complex.enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one` for points of the disk).
* `Complex.regularizedHGFun_singleton_zero` — the binomial series
  `₁F₀(a; ; z) = (1 - z)^{-a}` on the unit disk.
* `Complex.regularizedHGFunCoeff_one_left` — the coefficients `1 / ∏ᵢ Γ(bᵢ + n)` of
  `₁F_q(1; b; z) / ∏ᵢ Γ(bᵢ)`, with the cases `Complex.regularizedHGFunCoeff_one_singleton` (the
  Kummer function `𝐌(1, b, z) = ∑ zⁿ / Γ(b + n)`) and `Complex.regularizedHGFunCoeff_one_pair`.
* `Complex.hasSum_regularizedHGFun_one_pair` — the series
  `∑ₖ (−1)ᵏ (z/2)^{2k} / (Γ(k + b₁) Γ(k + b₂))` of `𝐅₁₂(b₁, b₂; −z²/4)`.
* `Complex.hasSum_prod_Gamma_mul_regularizedHGFun_one_left` — at regular lower parameters,
  `(∏ⱼ Γ(bⱼ)) 𝐅(1; 𝐛; z) = ∑ₙ zⁿ / ∏ⱼ (bⱼ)ₙ`.
* `Complex.regularizedHGFunCoeff_map_ofReal`, `Complex.regularizedHGFun_ofReal_im` — at real
  parameters the coefficients are real, and so is the function at real arguments.
* `Complex.sum_regularizedHGFunCoeff_zero_singleton_mul` and
  `Complex.hasSum_regularizedHGFun_zero_singleton_mul` — the Cauchy product series of
  `₀F₁(; a; z) ₀F₁(; b; z)`, absolutely convergent by
  `Complex.summable_norm_regularizedHGFun_zero_singleton_mul`.
* `Complex.hasSum_cpow_mul_regularizedHGFun_zero_singleton` — the series
  `∑ⱼ cʲ w ^ (2 j + ν) / (j! Γ(j + ν + 1))` of `w ^ ν ₀F₁(; ν + 1; c w²)`, the common power series
  of the Bessel functions `J_ν` and `I_ν`.
* `Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re` — the real series of `₀F₁` at real
  arguments, with Cauchy product `Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re_mul`.
* `Complex.regularizedHGFunCoeff_map_conj`, `Complex.regularizedHGFun_map_conj` — conjugating
  all the parameters and the argument conjugates the coefficients and the function; the case
  `Complex.regularizedHGFun_zero_singleton_conj` is `₀F₁(; conj b; conj z) = conj ₀F₁(; b; z)`,
  and `Complex.regularizedHGFun_zero_ofReal_singleton_conj` covers real `b`.
* `Complex.inv_Gamma_le_regularizedHGFun_singleton_ofReal_re` gives the lower bound `1 / Γ(b)`
  for the regularized Kummer function when `a ≥ 0`, `b ≥ -1` and `x ≥ 0`.
* `Complex.inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re`,
  `Complex.regularizedHGFun_zero_singleton_ofReal_re_pos` — for `y ≥ 0`, `₀F₁(; b; y) ≥ 1 / Γ(b)`
  when `b > -1`, and `₀F₁(; b; y) > 0` when `b > 0`.
* `Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re` — the derivative in `y`.
* `Complex.hasSum_regularizedHGFun_of_neg_natCast_mem`,
  `Complex.regularizedHGFun_eq_sum_range_of_neg_natCast_mem`,
  `Complex.exists_natDegree_le_regularizedHGFun_of_neg_natCast_mem` — if an upper parameter is a
  nonpositive integer `-n`, the series terminates, converges at every `z`, and is a polynomial of
  degree at most `n`.
* `Complex.sum_regularizedHGFunCoeff_mul_neg_pow_mul_inv_factorial` gives the coefficient of `zⁿ`
  in the Cauchy product of `exp z` and `regularizedHGFun a b (-x * z)` as
  `regularizedHGFun (-n ::ₘ a) b x / n!` for arbitrary parameter multisets.
  When `a.card ≤ b.card`, `Complex.hasSum_regularizedHGFun_neg_natCast_cons_mul_pow` shows
  that the series sums to the product for all complex `x` and `z`.
* `Complex.prod_map_Gamma_mul_regularizedHGFun_neg_natCast_cons` — off the poles of the lower
  parameters, `Γ(b₁) ⋯ Γ(b_q) · regularizedHGFun ({−m} + a) b z` is the terminating sum
  `∑_{k ≤ m} (−m)ₖ (a)ₖ/((b)ₖ k!) zᵏ`.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology ENNReal NNReal

namespace Complex

/-- The coefficients of `₀F₁(; b; z)` are `1 / (n! Γ(b + n))`. -/
@[simp]
theorem regularizedHGFunCoeff_zero_singleton (b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff 0 {b} n = (n ! * Gamma (b + n))⁻¹ := by
  simp [regularizedHGFunCoeff]

/-- At zero argument and a real parameter, the real part of `₀F₁(; b; 0)` is `1 / Γ(b)`,
including the poles of `Γ`, where its inverse vanishes. -/
theorem regularizedHGFun_zero_singleton_ofReal_zero_re (b : ℝ) :
    (regularizedHGFun 0 {(b : ℂ)} 0).re = (Real.Gamma b)⁻¹ := by
  have h : regularizedHGFun 0 {(b : ℂ)} 0 = (((Real.Gamma b)⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_inv, ← Gamma_ofReal]
    simp
  rw [h, ofReal_re]

/-- The recurrence `(n + 1) ∏ (bⱼ + n) cₙ₊₁ = ∏ (aᵢ + n) cₙ` of the coefficients
`cₙ = (a)ₙ / (n! ∏ Γ(bⱼ + n))` of `regularizedHGFun a b`, for all parameters: the
denominator-cleared form of Mathlib's recurrence `regularizedHGFunCoeff_add_one`. Away from the
poles it is that recurrence; at a pole `-n ∈ b` both sides vanish, so it reduces to `0 = 0` and
no longer determines `cₙ₊₁`. -/
theorem add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one (a b : Multiset ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (b.map (· + (n : ℂ))).prod * regularizedHGFunCoeff a b (n + 1) =
      (a.map (· + (n : ℂ))).prod * regularizedHGFunCoeff a b n := by
  by_cases! hb : ∀ k ∈ b, k ≠ -n
  · have hP : (b.map (· + (n : ℂ))).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
      obtain ⟨k, hk, h0⟩ := Multiset.mem_map.1 h
      exact hb k hk (eq_neg_of_add_eq_zero_left h0)
    rw [regularizedHGFunCoeff_add_one hb]
    field_simp [Nat.cast_add_one_ne_zero n]
  · -- At a pole `-n ∈ b`, both `∏ (bⱼ + n)` and `cₙ` vanish.
    obtain ⟨k, hk, rfl⟩ := hb
    have hP : (b.map (· + (n : ℂ))).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨-n, hk, neg_add_cancel _⟩)
    rw [hP, regularizedHGFunCoeff_eq_zero_right a b n 0 (by simpa using hk)]
    ring

/-- `regularizedHGFun a b z` is the sum `∑' n, regularizedHGFunCoeff a b n * z ^ n` of the
regularized hypergeometric series, which is `0` where the series does not converge. -/
theorem regularizedHGFun_eq_tsum (a b : Multiset ℂ) (z : ℂ) :
    regularizedHGFun a b z = ∑' n, regularizedHGFunCoeff a b n * z ^ n := by
  simp [regularizedHGFun, regularizedHGFunSeries, FormalMultilinearSeries.sum, mul_comm]

/-- If `0` is an upper parameter, all positive-degree terms of the regularized hypergeometric
series vanish, so `regularizedHGFun a b z = (b.map Gamma).prod⁻¹`. -/
theorem regularizedHGFun_of_zero_mem {a b : Multiset ℂ} (h : (0 : ℂ) ∈ a) (z : ℂ) :
    regularizedHGFun a b z = (b.map Gamma).prod⁻¹ := by
  rw [regularizedHGFun_eq_tsum, tsum_eq_single 0]
  · simp [regularizedHGFunCoeff]
  · intro n hn
    simp [regularizedHGFunCoeff_eq_zero_left a b n 0 (by simpa using h) (Nat.pos_of_ne_zero hn)]

/-- Inside the convergence ball of `regularizedHGFunSeries a b`, the regularized hypergeometric
series converges absolutely. -/
theorem summable_norm_regularizedHGFun_of_mem_eball {a b : Multiset ℂ} {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ := by
  simpa [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
    (regularizedHGFunSeries a b).summable_norm_apply hz

/-- Inside the convergence ball of `regularizedHGFunSeries a b`, the regularized hypergeometric
series converges to `regularizedHGFun a b z`. -/
theorem hasSum_regularizedHGFun_of_mem_eball {a b : Multiset ℂ} {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (regularizedHGFunSeries a b).radius) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) := by
  rw [regularizedHGFun_eq_tsum]
  exact (summable_norm_regularizedHGFun_of_mem_eball hz).of_norm.hasSum

/-- When there are at most as many upper as lower parameters, the regularized hypergeometric
series converges to `regularizedHGFun a b z` at every `z`. -/
theorem hasSum_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball (by simp [radius_regularizedHGFunSeries_eq_top h])

/-- Partial sums of `regularizedHGFunCoeff a b k * z ^ k` up to `⌈N + x⌉₊` converge to
`regularizedHGFun a b z` as `N → ∞` when `a.card ≤ b.card`. -/
theorem tendsto_sum_range_ceil_regularizedHGFunCoeff {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (z : ℂ) (x : ℝ) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range ⌈(N : ℝ) + x⌉₊,
        regularizedHGFunCoeff a b k * z ^ k)
      atTop (𝓝 (regularizedHGFun a b z)) :=
  (hasSum_regularizedHGFun h z).tendsto_sum_nat.comp
    (tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- When there is one more upper than lower parameter, the regularized hypergeometric series
converges to `regularizedHGFun a b z` on the open unit disk `‖z‖ < 1`. -/
theorem hasSum_regularizedHGFun_of_card_eq_add_one {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball <|
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one h) <| by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- When there is one more upper than lower parameter, the regularized hypergeometric series
converges absolutely on the open unit disk `‖z‖ < 1`. -/
theorem summable_norm_regularizedHGFun_of_card_eq_add_one {a b : Multiset ℂ}
    (h : a.card = b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ :=
  summable_norm_regularizedHGFun_of_mem_eball <|
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one h) <| by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- When there is at most one more upper than lower parameter, the regularized hypergeometric
series has radius of convergence at least `1`. -/
theorem radius_regularizedHGFunSeries_ge_one_of_card_le_add_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) : 1 ≤ (regularizedHGFunSeries a b).radius := by
  rcases h.lt_or_eq with h | h
  · simp [radius_regularizedHGFunSeries_eq_top (Nat.lt_succ_iff.mp h)]
  · exact radius_regularizedHGFunSeries_ge_one h

/-- When there is at most one more upper than lower parameter, every point of the open unit disk
lies inside the radius of convergence of the regularized hypergeometric series. -/
theorem enorm_lt_radius_regularizedHGFunSeries_of_card_le_add_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖z‖ₑ < (regularizedHGFunSeries a b).radius :=
  (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_one.mpr hz : ‖z‖ₑ < 1).trans_le
    (radius_regularizedHGFunSeries_ge_one_of_card_le_add_one h)

/-- When there is at most one more upper than lower parameter, the regularized hypergeometric
series converges to `regularizedHGFun a b z` on the open unit disk `‖z‖ < 1`. -/
theorem hasSum_regularizedHGFun_of_card_le_add_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) := by
  rcases h.lt_or_eq with h | h
  · exact hasSum_regularizedHGFun (Nat.lt_succ_iff.mp h) z
  · exact hasSum_regularizedHGFun_of_card_eq_add_one h hz

/-- Adding an upper parameter `a₀` multiplies the `n`-th coefficient of the regularized
hypergeometric series by `(a₀)ₙ`, for all parameters. -/
theorem regularizedHGFunCoeff_cons_left (a₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₀ ::ₘ a) b n =
      regularizedHGFunCoeff a b n * (ascPochhammer ℂ n).eval a₀ := by
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- Adding an upper parameter `a₀` and a lower parameter `b₀` multiplies the `n`-th coefficient of
the regularized hypergeometric series by `(a₀)ₙ / Γ(b₀ + n)`, for all parameters. -/
theorem regularizedHGFunCoeff_cons_cons (a₀ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) n =
      regularizedHGFunCoeff a b n * (ascPochhammer ℂ n).eval a₀ / Gamma (b₀ + n) := by
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  ring

/-- Adding a lower parameter `y` off the poles of `Γ` and multiplying by `Γ(y)` divides the
`n`-th coefficient of the regularized hypergeometric series by `(y)ₙ`:
`Γ(y) 𝐂(𝐚; y, 𝐛; n) = 𝐂(𝐚; 𝐛; n) / (y)ₙ`. -/
theorem Gamma_mul_regularizedHGFunCoeff_cons_right {y : ℂ} (hy : ∀ m : ℕ, y ≠ -m)
    (a b : Multiset ℂ) (n : ℕ) :
    Gamma y * regularizedHGFunCoeff a (y ::ₘ b) n =
      regularizedHGFunCoeff a b n / (ascPochhammer ℂ n).eval y := by
  have hΓ := Gamma_ne_zero hy
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul hy n, div_eq_mul_inv, mul_inv]
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * (n.factorial : ℂ)⁻¹ *
    ((ascPochhammer ℂ n).eval y)⁻¹ * (b.map fun x => Gamma (x + n)).prod⁻¹ *
      mul_inv_cancel₀ hΓ

/-- **Cancelling a common parameter in the series.** An upper and a lower parameter equal to `d`
cancel in the regularized hypergeometric series up to the factor `Γ(d)⁻¹`:
`𝐅(d, 𝐚; d, 𝐛; z) = Γ(d)⁻¹ 𝐅(𝐚; 𝐛; z)` for all parameters and every `z`, since
`(d)ₙ Γ(d + n)⁻¹ = Γ(d)⁻¹`. At the poles `d ∈ {0, −1, −2, …}` both sides are `0`. -/
theorem regularizedHGFun_cons_cons_self (d : ℂ) (a b : Multiset ℂ) (z : ℂ) :
    regularizedHGFun (d ::ₘ a) (d ::ₘ b) z = (Gamma d)⁻¹ * regularizedHGFun a b z := by
  rw [regularizedHGFun_eq_tsum, regularizedHGFun_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [regularizedHGFunCoeff_cons_cons, inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add d n]
  ring

/-- The coefficients of the regularized hypergeometric series with parameter vectors `α` and `β`,
as finite products: `(α₁)ₙ ⋯ (α_p)ₙ / (n! Γ(β₁ + n) ⋯ Γ(β_q + n))`. -/
theorem regularizedHGFunCoeff_map_univ {p q : ℕ} (α : Fin p → ℂ) (β : Fin q → ℂ) (n : ℕ) :
    regularizedHGFunCoeff (Finset.univ.val.map α) (Finset.univ.val.map β) n =
      (∏ i, (ascPochhammer ℂ n).eval (α i)) * ((n ! : ℂ)⁻¹ * ∏ j, (Gamma (β j + n))⁻¹) := by
  simp only [regularizedHGFunCoeff, Multiset.map_map, Function.comp_def, Finset.prod_map_val,
    div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]

/-- Each term of the regularized hypergeometric series is entire in the parameter vectors and the
argument. -/
theorem differentiable_regularizedHGFunCoeff_map_univ_mul_pow {p q : ℕ} (n : ℕ) :
    Differentiable ℂ fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      regularizedHGFunCoeff (Finset.univ.val.map x.1) (Finset.univ.val.map x.2.1) n *
        x.2.2 ^ n := by
  simp only [regularizedHGFunCoeff_map_univ]
  have hΓ (j : Fin q) : Differentiable ℂ fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
      (Gamma (x.2.1 j + n))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  fun_prop

/-- For `k ≤ n`, the `k`-th coefficient of the regularized hypergeometric series with the lower
`Γ`-factors taken at `x + n`: `(𝐀)ₖ (𝐁 + k)ₙ₋ₖ/(k! Γ(𝐁 + n))`, by
`1/Γ(x + k) = (x + k)ₙ₋ₖ/Γ(x + n)`, which holds for all `x` with Mathlib's junk value `Γ = 0` at
the poles. -/
theorem regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add (A B : Multiset ℂ) {k n : ℕ}
    (hkn : k ≤ n) :
    regularizedHGFunCoeff A B k = (A.map (ascPochhammer ℂ k).eval).prod *
      (B.map fun x : ℂ => (ascPochhammer ℂ (n - k)).eval (x + k)).prod * (k ! : ℂ)⁻¹ *
        ((B.map fun x : ℂ => Gamma (x + n)).prod)⁻¹ := by
  have h (x : ℂ) : (Gamma (x + k))⁻¹ =
      (ascPochhammer ℂ (n - k)).eval (x + k) * (Gamma (x + n))⁻¹ := by
    rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (x + k) (n - k), Nat.cast_sub hkn,
      add_add_sub_cancel]
  rw [regularizedHGFunCoeff, div_eq_mul_inv, mul_inv, ← Multiset.prod_map_inv]
  simp only [h, Multiset.prod_map_mul, Multiset.prod_map_inv]
  ring

/-- The coefficient relation for an upper parameter `a₀` of the regularized hypergeometric series:
`(n + a₀) cₙ(a₀, 𝐚; 𝐛) = a₀ cₙ(a₀ + 1, 𝐚; 𝐛)`, both sides containing the Pochhammer symbol
`(a₀)ₙ₊₁`. -/
theorem mul_regularizedHGFunCoeff_cons_left (a₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    (n + a₀) * regularizedHGFunCoeff (a₀ ::ₘ a) b n =
      a₀ * regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) b n := by
  -- `(n + a₀) (a₀)ₙ = a₀ (a₀ + 1)ₙ`, both being `(a₀)ₙ₊₁`.
  have hpoch : (n + a₀) * (ascPochhammer ℂ n).eval a₀ = a₀ * (ascPochhammer ℂ n).eval (a₀ + 1) := by
    simpa only [mul_comm, add_comm] using (ascPochhammer_eval_succ n a₀).symm
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons]
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * hpoch

/-- The shift relation raising a lower parameter, for the coefficients of the regularized
hypergeometric series and all parameters: the `n`-th coefficient of `𝐅(a₁, 𝐚; b₀, 𝐛; ·)` is
`b₀ − a₁` times that of `𝐅(a₁, 𝐚; b₀ + 1, 𝐛; ·)` plus `a₁` times that of
`𝐅(a₁ + 1, 𝐚; b₀ + 1, 𝐛; ·)`. -/
theorem regularizedHGFunCoeff_shift_bottom (a₁ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₁ ::ₘ a) (b₀ ::ₘ b) n =
      (b₀ - a₁) * regularizedHGFunCoeff (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) n +
        a₁ * regularizedHGFunCoeff ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) n := by
  have hap := ascPochhammer_eval_succ n a₁
  have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b₀ + n)
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, div_eq_mul_inv,
    mul_inv]
  rw [add_right_comm b₀ 1 (n : ℂ), hΓ]
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * (n ! : ℂ)⁻¹ *
    (Gamma (b₀ + n + 1))⁻¹ * (b.map (fun x => Gamma (x + n))).prod⁻¹ * (-hap)

/-- The shift relation raising an upper parameter, for the coefficients of the regularized
hypergeometric series and all parameters: the `(n + 1)`-st coefficient of `𝐅(a₀, 𝐚; b₀, 𝐛; ·)`
is that of `𝐅(a₀ + 1, 𝐚; b₀, 𝐛; ·)` minus `a.prod` times the `n`-th coefficient of
`𝐅(a₀ + 1, 𝐚 + 1; b₀ + 1, 𝐛 + 1; ·)`. The coefficients of index `0` agree, since they do not
depend on the upper parameters. -/
theorem regularizedHGFunCoeff_succ_shift_top (a₀ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) (n + 1) =
      regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) (n + 1) -
        a.prod * regularizedHGFunCoeff ((a₀ + 1) ::ₘ a.map (· + 1)) ((b₀ + 1) ::ₘ b.map (· + 1))
          n := by
  -- `(x)ₙ₊₁ = x (x + 1)ₙ` for every upper parameter, and the lower Gamma factors only re-index.
  have hsucc (x : ℂ) : (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
    simp [ascPochhammer_succ_left]
  have hA : (a.map (ascPochhammer ℂ (n + 1)).eval).prod =
      a.prod * (a.map fun x => (ascPochhammer ℂ n).eval (x + 1)).prod := by
    rw [Multiset.map_congr rfl fun x _ => hsucc x, Multiset.prod_map_mul, Multiset.map_id']
  have hB : (b.map fun x => Gamma (x + ((n + 1 : ℕ) : ℂ))).prod =
      ((b.map (· + 1)).map fun x => Gamma (x + n)).prod := by
    rw [Multiset.map_map]
    exact congrArg Multiset.prod <| Multiset.map_congr rfl fun x _ => by
      simp only [Function.comp_apply]; congr 1; push_cast; ring
  have hΓ : Gamma (b₀ + ((n + 1 : ℕ) : ℂ)) = Gamma (b₀ + 1 + n) := by
    congr 1; push_cast; ring
  have h₀ := hsucc a₀
  have h₁ := ascPochhammer_succ_eval n (a₀ + 1)
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map,
    Function.comp_def]
  rw [hA, hB, hΓ, h₀, h₁, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  simp only [Multiset.map_map, Function.comp_def]
  field_simp
  ring

/-- The shift relation raising a lower parameter, for sums of the regularized hypergeometric
series: wherever the two series on the right converge, so does the one on the left, to
`(b₀ − a₁) s₁ + a₁ s₂`. -/
theorem hasSum_regularizedHGFunCoeff_shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ} {z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => regularizedHGFunCoeff (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) n * z ^ n) s₁)
    (h₂ : HasSum (fun n => regularizedHGFunCoeff ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) n * z ^ n) s₂) :
    HasSum (fun n => regularizedHGFunCoeff (a₁ ::ₘ a) (b₀ ::ₘ b) n * z ^ n)
      ((b₀ - a₁) * s₁ + a₁ * s₂) := by
  convert (h₁.mul_left (b₀ - a₁)).add (h₂.mul_left a₁) using 1
  ext n
  rw [regularizedHGFunCoeff_shift_bottom]
  ring

/-- The shift relation raising an upper parameter, for sums of the regularized hypergeometric
series: wherever the two series on the right converge, so does the one on the left, to
`s₁ − z a.prod s₂`. -/
theorem hasSum_regularizedHGFunCoeff_shift_top {a₀ b₀ : ℂ} {a b : Multiset ℂ} {z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) n * z ^ n) s₁)
    (h₂ : HasSum (fun n => regularizedHGFunCoeff ((a₀ + 1) ::ₘ a.map (· + 1))
      ((b₀ + 1) ::ₘ b.map (· + 1)) n * z ^ n) s₂) :
    HasSum (fun n => regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) n * z ^ n)
      (s₁ - z * a.prod * s₂) := by
  rw [← hasSum_nat_add_iff' 1]
  have h₁' := (hasSum_nat_add_iff' 1).2 h₁
  convert h₁'.sub (h₂.mul_left (z * a.prod)) using 1
  · ext n
    rw [regularizedHGFunCoeff_succ_shift_top, pow_succ]
    ring
  · simp [regularizedHGFunCoeff, sub_right_comm]

/-- The binomial series: on the open unit disk, `₁F₀(a; ; z) = (1 - z)^{-a}`, the principal
power. -/
theorem regularizedHGFun_singleton_zero (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedHGFun {a} 0 z = (1 - z) ^ (-a) := by
  rw [cpow_neg, inv_eq_one_div]
  refine (hasSum_regularizedHGFun_of_card_eq_add_one (by simp) hz).unique ?_
  convert TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) hz using 2
  simp [regularizedHGFunCoeff, TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    div_eq_inv_mul]

/-- When there are at most as many upper as lower parameters, the regularized hypergeometric
series converges absolutely at every `z`. -/
theorem summable_norm_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ :=
  summable_norm_regularizedHGFun_of_mem_eball (by simp [radius_regularizedHGFunSeries_eq_top h])

/-- The regularized hypergeometric series converges absolutely for `p ≤ q + 1`, with the
restriction `‖z‖ < 1` required only when `p = q + 1`. -/
theorem summable_norm_regularizedHGFun_of_card_le_add_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : a.card = b.card + 1 → ‖z‖ < 1) :
    Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ := by
  rcases h.lt_or_eq with h | h
  · exact summable_norm_regularizedHGFun (Nat.lt_succ_iff.mp h) z
  · exact summable_norm_regularizedHGFun_of_card_eq_add_one h (hz h)

/-- When there are at most as many upper as lower parameters, `regularizedHGFun a b` is entire. -/
@[fun_prop]
theorem differentiable_regularizedHGFun_of_card_le {a b : Multiset ℂ} (h : a.card ≤ b.card) :
    Differentiable ℂ (regularizedHGFun a b) :=
  fun z => (analyticAt_regularizedHGFun_of_card_le h z).differentiableAt

/-- When there are at most as many upper as lower parameters, the derivative of
`regularizedHGFun a b` is the sum of its termwise differentiated power series. -/
theorem hasSum_deriv_regularizedHGFun {a b : Multiset ℂ} (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * regularizedHGFunCoeff a b (n + 1) * z ^ n)
      (deriv (regularizedHGFun a b) z) := by
  set R : ℝ := ‖z‖ + 1
  have hfun : regularizedHGFun a b = fun w => ∑' n, regularizedHGFunCoeff a b n * w ^ n :=
    funext fun w => (hasSum_regularizedHGFun h w).tsum_eq.symm
  have hd := hasSum_deriv_of_summable_norm (summable_norm_regularizedHGFun h (R : ℂ))
    (F := fun n w => regularizedHGFunCoeff a b n * w ^ n) (U := Metric.ball 0 R)
    (fun n => ((differentiable_pow n).const_mul _).differentiableOn) Metric.isOpen_ball
    (fun n w hw => ?_) (z := z) (by simp [R])
  · rw [hfun]
    convert (hasSum_nat_add_iff' 1).mpr hd using 1
    · ext n
      simp only [deriv_const_mul_field', deriv_pow_field, add_tsub_cancel_right]
      push_cast
      ring
    · simp
  · rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr

/-- The derivative of `₀F₁(; b; z)` in `z` is `₀F₁(; b + 1; z)`, for every complex `b`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton (b z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {b}) (regularizedHGFun 0 {b + 1} z) z := by
  simpa using hasDerivAt_regularizedHGFun (a := 0) (b := {b}) (z := z) (by simp)

open scoped Real in
/-- The product identity `𝐅(ν + 1; x) 𝐅(−ν; x) − x 𝐅(ν + 2; x) 𝐅(1 − ν; x) = −sin(πν)/π` for the
regularized `𝐅(b; x) = ₀F₁(; b; x)`, for all complex `ν` and `x`: the left side is constant in `x`,
with value `Γ(ν + 1)⁻¹ Γ(−ν)⁻¹` at `x = 0`.

Adapted from `besselWronskianSeries_eq` in the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/Basic/WeberAndHankel.lean`. -/
theorem regularizedHGFun_zero_singleton_mul_sub_mul (ν x : ℂ) :
    regularizedHGFun 0 {ν + 1} x * regularizedHGFun 0 {-ν} x -
      x * (regularizedHGFun 0 {ν + 2} x * regularizedHGFun 0 {1 - ν} x) = -(sin (π * ν) / π) := by
  have hd := hasDerivAt_regularizedHGFun_zero_singleton
  have hΦ (w : ℂ) : HasDerivAt (fun x => regularizedHGFun 0 {ν + 1} x *
      regularizedHGFun 0 {-ν} x - x * (regularizedHGFun 0 {ν + 2} x *
        regularizedHGFun 0 {1 - ν} x)) 0 w := by
    have h := ((hd (ν + 1) w).mul (hd (-ν) w)).sub
      ((hasDerivAt_id' w).mul ((hd (ν + 2) w).mul (hd (1 - ν) w)))
    have c₁ := regularizedHGFun_zero_singleton_eq_mul_add_mul (ν + 1) w
    have c₂ := regularizedHGFun_zero_singleton_eq_mul_add_mul (-ν) w
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 2 + 1 = ν + 1 + 2 by ring,
      show -ν + 1 = 1 - ν by ring, show 1 - ν + 1 = -ν + 2 by ring] at h
    simp only [Pi.mul_apply] at h
    rw [show ν + 1 + 1 = ν + 2 by ring] at c₁
    rw [show -ν + 1 = 1 - ν by ring] at c₂
    refine h.congr_deriv ?_
    linear_combination regularizedHGFun 0 {ν + 2} w * c₂ + regularizedHGFun 0 {1 - ν} w * c₁
  have hconst := is_const_of_deriv_eq_zero (fun w => (hΦ w).differentiableAt)
    (fun w => (hΦ w).deriv) x 0
  beta_reduce at hconst
  rw [hconst]
  simp only [zero_mul, sub_zero, regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton,
    Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
  simpa [sub_add_eq_sub_sub, mul_add, sin_add_pi, neg_div] using
    inv_Gamma_mul_inv_Gamma_one_sub (ν + 1)

/-- For all complex `c`, `ν` and `w`, the product `w ^ ν ₀F₁(; ν + 1; c w²)` is the sum of the
series `∑ⱼ cʲ w ^ (2 j + ν) / (j! Γ(j + ν + 1))`, with the principal complex power, including at
`w = 0` and at the nonpositive integer poles of `Γ(j + ν + 1)`. At `w = z / 2` this is the power
series of the Bessel function `J_ν(z)` for `c = -1` and of the modified Bessel function `I_ν(z)`
for `c = 1`. -/
theorem hasSum_cpow_mul_regularizedHGFun_zero_singleton (c ν w : ℂ) :
    HasSum (fun j : ℕ => c ^ j * w ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1)))
      (w ^ ν * regularizedHGFun 0 {ν + 1} (c * w ^ 2)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : (0 : ℂ) ^ ν * regularizedHGFun 0 {ν + 1} (c * 0 ^ 2) = if ν = 0 then 1 else 0 := by
      split_ifs with h <;> simp [h, regularizedHGFunCoeff]
    rw [h0]
    split_ifs with hν
    · subst hν
      convert hasSum_ite_eq 0 (1 : ℂ) using 1
      ext j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have hj0 : 2 * (j : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hj.ne')
        simp [hj.ne', zero_cpow hj0]
    · convert hasSum_zero with j
      by_cases h : 2 * (j : ℂ) + ν = 0
      · have hj0 : j ≠ 0 := by
          rintro rfl
          exact hν (by simpa using h)
        have hj : (j : ℂ) + ν + 1 = -((j - 1 : ℕ) : ℂ) := by
          have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
          have h2 : ((j - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by simp [Nat.cast_sub h1]
          rw [h2]
          linear_combination h
        simp [hj, Gamma_neg_nat_eq_zero]
      · simp [zero_cpow h]
  · have hcast (j : ℕ) : 2 * (j : ℂ) + ν = ν + ((2 * j : ℕ) : ℂ) := by
      push_cast
      ring
    have hadd (j : ℕ) : (j : ℂ) + ν + 1 = ν + 1 + j := by ring
    convert (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) (c * w ^ 2)).mul_left
      (w ^ ν) using 2 with j
    rw [regularizedHGFunCoeff_zero_singleton, hcast, cpow_add _ _ hw, cpow_natCast, mul_pow,
      ← pow_mul, hadd]
    ring

/-- The coefficients of `₁F_q(1; b; z) / ∏ᵢ Γ(bᵢ)` are `1 / ∏ᵢ Γ(bᵢ + n)`: the rising factorial
`(1)ₙ = n!` of the upper parameter `1` cancels the `n!` of the series. -/
theorem regularizedHGFunCoeff_one_left (b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1} b n = ((b.map (Gamma <| · + n)).prod)⁻¹ := by
  simpa [regularizedHGFunCoeff, ascPochhammer_eval_one] using
    div_mul_cancel_left₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) (b.map (Gamma <| · + n)).prod

/-- The derivative of `z ↦ ₀F₁(; b; A z²)` is `2 A z ₀F₁(; b + 1; A z²)`, for all complex `b`
and `A`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (b A z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ regularizedHGFun 0 {b} (A * w ^ 2))
      (2 * A * z * regularizedHGFun 0 {b + 1} (A * z ^ 2)) z :=
  ((hasDerivAt_regularizedHGFun_zero_singleton b (A * z ^ 2)).comp z
    (((hasDerivAt_id z).pow 2).const_mul A)).congr_deriv (by simp only [id]; ring)

/-- The equation of `₀F₁` in the variable `x²/4`: `f(x) = 𝐅(c, x²/4)` satisfies
`x f'' + (2c − 1) f' − x f = 0`. -/
theorem regularizedHGFun_zero_singleton_inv_mul_sq_ode (c x : ℂ) :
    x * deriv^[2] (fun x => regularizedHGFun 0 {c} (4⁻¹ * x ^ 2)) x +
      (2 * c - 1) * deriv (fun x => regularizedHGFun 0 {c} (4⁻¹ * x ^ 2)) x -
      x * regularizedHGFun 0 {c} (4⁻¹ * x ^ 2) = 0 := by
  have hd : deriv (fun x => regularizedHGFun 0 {c} (4⁻¹ * x ^ 2)) =
      fun x => 2⁻¹ * x * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2) :=
    funext fun x => (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq c 4⁻¹ x).deriv.trans
      (by ring)
  have h1 : HasDerivAt (fun x => 2⁻¹ * x * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2))
      (2⁻¹ * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2) +
        2⁻¹ * x * (2 * 4⁻¹ * x * regularizedHGFun 0 {c + 1 + 1} (4⁻¹ * x ^ 2))) x :=
    (((hasDerivAt_id x).const_mul 2⁻¹).mul
      (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (c + 1) 4⁻¹ x)).congr_deriv
        (by simp only [id]; ring)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd, h1.deriv]
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul c (4⁻¹ * x ^ 2)
  rw [← (one_add_one_eq_two : (1 : ℂ) + 1 = 2), ← add_assoc] at h
  linear_combination (-x) * h

/-- The coefficients of the Kummer function `𝐌(1, b, z) = ₁F₁(1; b; z) / Γ(b)` are
`1 / Γ(b + n)`. -/
@[simp]
theorem regularizedHGFunCoeff_one_singleton (b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1} {b} n = (Gamma (b + n))⁻¹ := by
  simp [regularizedHGFunCoeff_one_left]

/-- The coefficients of `𝐅₁₂(b₁, b₂; z) = ₁F₂(1; b₁, b₂; z) / (Γ(b₁) Γ(b₂))` are
`1 / (Γ(b₁ + n) Γ(b₂ + n))`. -/
@[simp]
theorem regularizedHGFunCoeff_one_pair (b₁ b₂ : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {1} (b₁ ::ₘ {b₂}) n = (Gamma (b₁ + n))⁻¹ * (Gamma (b₂ + n))⁻¹ := by
  simp [regularizedHGFunCoeff_one_left, mul_comm]

/-- The series for `₁F₂(1; a, b; z)` regularized at both lower parameters, for arbitrary `z`. -/
theorem hasSum_regularizedHGFun_one_pair_inv_Gamma (a b z : ℂ) :
    HasSum (fun k : ℕ ↦ (Gamma (a + k))⁻¹ * (Gamma (b + k))⁻¹ * z ^ k)
      (regularizedHGFun {1} {a, b} z) := by
  simpa using hasSum_regularizedHGFun (a := {1}) (b := {a, b}) (by simp) z

/-- The series of `𝐅₁₂(b₁, b₂; −z²/4) = ₁F₂(1; b₁, b₂; −z²/4) / (Γ(b₁) Γ(b₂))`:
`∑ₖ (−1)ᵏ (z/2)^{2k} / (Γ(k + b₁) Γ(k + b₂))`, for all complex `b₁`, `b₂` and `z`.

Adapted from `hasSum_regularized1F2_one` in the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Struve/AngerWeber/IntegralAndSeries.lean`. -/
theorem hasSum_regularizedHGFun_one_pair (b₁ b₂ z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k) / (Gamma (k + b₁) * Gamma (k + b₂)))
      (regularizedHGFun {1} {b₁, b₂} (-z ^ 2 / 4)) := by
  refine (hasSum_regularizedHGFun_one_pair_inv_Gamma b₁ b₂ (-z ^ 2 / 4)).congr_fun fun k => ?_
  -- Writing the argument as `(-1) * (z/2)²` turns its `k`-th power into `(-1)ᵏ (z/2)^{2k}`.
  have harg : -z ^ 2 / 4 = -1 * (z / 2) ^ 2 := by ring
  rw [harg, mul_pow, ← pow_mul, add_comm b₁, add_comm b₂]
  ring

/-- At regular lower parameters, none a pole of `Γ`, the series with upper parameter `1` in its
unregularized form: `(∏ⱼ Γ(bⱼ)) 𝐅(1; 𝐛; z) = ∑ₙ zⁿ / ∏ⱼ (bⱼ)ₙ`, for every `z`, when there is at
least one lower parameter. -/
theorem hasSum_prod_Gamma_mul_regularizedHGFun_one_left {b : Multiset ℂ} (hb : 1 ≤ b.card)
    (hreg : ∀ c ∈ b, ∀ m : ℕ, c ≠ -m) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (b.map fun c => (ascPochhammer ℂ n).eval c).prod)
      ((b.map Gamma).prod * regularizedHGFun {1} b z) := by
  have hΓ : (b.map Gamma).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h => by
      obtain ⟨c, hc, h0⟩ := Multiset.mem_map.1 h
      exact Gamma_ne_zero (hreg c hc) h0
  refine ((hasSum_regularizedHGFun (by simpa using hb) z).mul_left _).congr_fun fun n => ?_
  -- `Γ(bⱼ + n) = (bⱼ)ₙ Γ(bⱼ)` factor by factor
  have hp : (b.map (Gamma <| · + n)).prod =
      (b.map fun c => (ascPochhammer ℂ n).eval c).prod * (b.map Gamma).prod := by
    rw [← Multiset.prod_map_mul]
    exact congrArg _ (Multiset.map_congr rfl fun c hc =>
      Gamma_add_natCast_eq_ascPochhammer_eval_mul (hreg c hc) n)
  rw [regularizedHGFunCoeff_one_left, hp, mul_inv, div_eq_mul_inv]
  field_simp

/-- For lower parameters away from the poles of `Γ`, the series for
`Γ(b₁) Γ(b₂) 𝐅₁₂(b₁, b₂; x) - 1` starts at degree one. -/
theorem hasSum_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one {b₁ b₂ : ℂ}
    (h₁ : ∀ m : ℕ, b₁ ≠ -m) (h₂ : ∀ m : ℕ, b₂ ≠ -m) (x : ℂ) :
    HasSum (fun k : ℕ => x ^ (k + 1) /
      ((ascPochhammer ℂ (k + 1)).eval b₁ * (ascPochhammer ℂ (k + 1)).eval b₂))
      (Gamma b₁ * Gamma b₂ * regularizedHGFun {1} {b₁, b₂} x - 1) := by
  have hreg : ∀ c ∈ ({b₁, b₂} : Multiset ℂ), ∀ m : ℕ, c ≠ -m := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro c (rfl | rfl)
    exacts [h₁, h₂]
  simpa using (hasSum_nat_add_iff' 1).mpr
    (hasSum_prod_Gamma_mul_regularizedHGFun_one_left (by simp) hreg x)

/-- The complex-valued `₀F₁` series at real parameters and arguments sums to its regularized
hypergeometric value. -/
theorem hasSum_ofReal_regularizedHGFun_zero_singleton (b y : ℝ) :
    HasSum (fun n : ℕ => ((y ^ n / (n ! * Real.Gamma (b + n)) : ℝ) : ℂ))
      (regularizedHGFun 0 {(b : ℂ)} y) := by
  convert hasSum_regularizedHGFun (a := 0) (b := {(b : ℂ)}) (by simp) (y : ℂ) with n
  push_cast [← Gamma_ofReal, regularizedHGFunCoeff_zero_singleton]
  ring

/-- At real parameters, the coefficients of the regularized hypergeometric series are real. -/
theorem regularizedHGFunCoeff_map_ofReal (a b : Multiset ℝ) (n : ℕ) :
    regularizedHGFunCoeff (a.map ofReal) (b.map ofReal) n =
      (((a.map (ascPochhammer ℝ n).eval).prod /
        (n ! * (b.map (Real.Gamma <| · + n)).prod) : ℝ) : ℂ) := by
  simp only [regularizedHGFunCoeff, Multiset.map_map, Function.comp_def, ofReal_div, ofReal_mul,
    ofReal_natCast]
  congr 2
  · rw [← ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    exact (ascPochhammer_eval_ofReal n x).symm
  · rw [← ofRealHom_eq_coe, map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    simp [← Gamma_ofReal]

/-- At real parameters and a real argument the regularized hypergeometric function is real. The
parameters are complex numbers with vanishing imaginary parts, so that `simp` can discharge the
hypotheses for literal parameter lists. Where the series does not converge, `regularizedHGFun`
takes the junk value `0`. -/
@[simp]
theorem regularizedHGFun_ofReal_im {a b : Multiset ℂ} (ha : ∀ x ∈ a, x.im = 0)
    (hb : ∀ x ∈ b, x.im = 0) (y : ℝ) : (regularizedHGFun a b y).im = 0 := by
  -- Write each parameter list as the image of its real parts, so that the coefficients are real.
  have hmap (s : Multiset ℂ) (hs : ∀ x ∈ s, x.im = 0) : (s.map re).map ofReal = s := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun x hx => ext (by simp) (by simp [hs x hx])).trans
      (Multiset.map_id s)
  rw [← hmap a ha, ← hmap b hb, regularizedHGFun_eq_tsum]
  simp only [regularizedHGFunCoeff_map_ofReal, ← ofReal_pow, ← ofReal_mul, ← ofReal_tsum,
    ofReal_im]

/-- At real arguments, `₀F₁(; b; y)` is real. -/
theorem regularizedHGFun_zero_singleton_ofReal_im (b y : ℝ) :
    (regularizedHGFun 0 {(b : ℂ)} y).im = 0 :=
  regularizedHGFun_ofReal_im (by simp) (by simp) y

/-- At real arguments, `₀F₁(; b; y)` is the sum of the real series `∑ yⁿ / (n! Γ(b + n))`. -/
theorem hasSum_regularizedHGFun_zero_singleton_ofReal_re (b y : ℝ) :
    HasSum (fun n : ℕ => y ^ n / (n ! * Real.Gamma (b + n)))
      (regularizedHGFun 0 {(b : ℂ)} y).re := by
  simpa only [ofReal_re] using hasSum_re (hasSum_ofReal_regularizedHGFun_zero_singleton b y)

open scoped ComplexConjugate in
/-- The coefficients of the regularized hypergeometric series commute with complex conjugation
of all the parameters. -/
theorem regularizedHGFunCoeff_map_conj (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a.map conj) (b.map conj) n = conj (regularizedHGFunCoeff a b n) := by
  simp only [regularizedHGFunCoeff, map_div₀, map_mul, map_natCast, map_multiset_prod,
    Multiset.map_map, Function.comp_def]
  congr 2
  · refine Multiset.map_congr rfl fun x _ => ?_
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  · refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    rw [← Gamma_conj, map_add, map_natCast]

open scoped ComplexConjugate in
/-- The regularized hypergeometric function commutes with complex conjugation of the parameters
and the argument together, at every argument: where the series diverges both sides are the junk
value `0`. -/
theorem regularizedHGFun_map_conj (a b : Multiset ℂ) (z : ℂ) :
    regularizedHGFun (a.map conj) (b.map conj) (conj z) = conj (regularizedHGFun a b z) := by
  simp only [regularizedHGFun_eq_tsum, conj_tsum, map_mul, map_pow,
    regularizedHGFunCoeff_map_conj]

open scoped ComplexConjugate in
/-- `₀F₁(; b; z)` commutes with complex conjugation of the parameter and the argument together:
`₀F₁(; conj b; conj z) = conj ₀F₁(; b; z)`.

Adapted from `regularized0F1_conj` in the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/Basic/RegularizedSeries.lean`. -/
theorem regularizedHGFun_zero_singleton_conj (b z : ℂ) :
    regularizedHGFun 0 {conj b} (conj z) = conj (regularizedHGFun 0 {b} z) := by
  simpa using regularizedHGFun_map_conj 0 {b} z

open scoped ComplexConjugate in
/-- For a real parameter `b`, `₀F₁(; b; z)` commutes with complex conjugation:
`₀F₁(; b; conj z) = conj ₀F₁(; b; z)`. -/
theorem regularizedHGFun_zero_ofReal_singleton_conj (z : ℂ) (b : ℝ) :
    regularizedHGFun 0 {(b : ℂ)} (conj z) = conj (regularizedHGFun 0 {(b : ℂ)} z) := by
  simpa using regularizedHGFun_zero_singleton_conj b z

/-- For nonnegative upper parameters, lower parameters at least `-1` and a nonnegative argument,
all terms after the constant term are nonnegative in the entire case. -/
theorem inv_prod_Gamma_le_regularizedHGFun_ofReal_re {A B : Multiset ℝ}
    (hcard : A.card ≤ B.card) (hA : ∀ a ∈ A, 0 ≤ a) (hB : ∀ b ∈ B, -1 ≤ b)
    {x : ℝ} (hx : 0 ≤ x) :
    (B.map Real.Gamma).prod⁻¹ ≤ (regularizedHGFun (A.map ofReal) (B.map ofReal) x).re := by
  have hsum := hasSum_re (hasSum_regularizedHGFun (a := A.map ofReal) (b := B.map ofReal)
    (by simpa using hcard) x)
  simp only [regularizedHGFunCoeff_map_ofReal, ← ofReal_pow, ← ofReal_mul, ofReal_re] at hsum
  have h := le_hasSum hsum 0 fun n hn ↦ by
    refine mul_nonneg (div_nonneg (Multiset.prod_nonneg ?_)
      (mul_nonneg (by positivity) (Multiset.prod_nonneg ?_))) (pow_nonneg hx n)
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hv
      exact TauCeti.ascPochhammer_eval_nonneg (hA a ha) n
    · intro v hv
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hv
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      exact Real.Gamma_nonneg_of_nonneg (by linarith [hB b hb])
  simpa using h

/-- For `a ≥ 0`, `b ≥ -1` and `x ≥ 0` all terms of the series of `𝐌(a, b, x)` after the first are
nonnegative, so `𝐌(a, b, x)` is at least its first term `1 / Γ(b)`. -/
theorem inv_Gamma_le_regularizedHGFun_singleton_ofReal_re {a b : ℝ}
    (ha : 0 ≤ a) (hb : -1 ≤ b) {x : ℝ}
    (hx : 0 ≤ x) : (Real.Gamma b)⁻¹ ≤ (regularizedHGFun {(a : ℂ)} {(b : ℂ)} x).re := by
  simpa using inv_prod_Gamma_le_regularizedHGFun_ofReal_re (A := {a}) (B := {b})
    (by simp) (by simpa using ha) (by simpa using hb) hx

/-- For `b ≥ -1` and `y ≥ 0` every term of the real series of `₀F₁(; b; y)` after the first is
nonnegative, so `₀F₁(; b; y)` is at least its first term `1 / Γ(b)`. -/
theorem inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re {b y : ℝ} (hb : -1 ≤ b)
    (hy : 0 ≤ y) : (Real.Gamma b)⁻¹ ≤ (regularizedHGFun 0 {(b : ℂ)} y).re := by
  simpa using inv_prod_Gamma_le_regularizedHGFun_ofReal_re (A := 0) (B := {b})
    (by simp) (by simp) (by simpa using hb) hy

/-- For `b > 0` and `y ≥ 0`, `₀F₁(; b; y)` is positive. -/
theorem regularizedHGFun_zero_singleton_ofReal_re_pos {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    0 < (regularizedHGFun 0 {(b : ℂ)} y).re :=
  (inv_pos.2 (Real.Gamma_pos_of_pos hb)).trans_le
    (inv_Gamma_le_regularizedHGFun_zero_singleton_ofReal_re (by linarith) hy)

/-- The derivative of `₀F₁(; b; y)` in a real argument `y` is `₀F₁(; b + 1; y)`. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (b y : ℝ) :
    HasDerivAt (fun y : ℝ => (regularizedHGFun 0 {(b : ℂ)} y).re)
      (regularizedHGFun 0 {(b : ℂ) + 1} y).re y := by
  simpa using (hasDerivAt_regularizedHGFun_zero_singleton (b : ℂ) y).real_of_complex

/-- The finite convolution of the coefficients of `₀F₁(; a; z)` and `₀F₁(; b; z)`, valid at every
pair of complex parameters `a`, `b`, including poles of `Γ`. -/
theorem sum_regularizedHGFunCoeff_zero_singleton_mul (a b : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      regularizedHGFunCoeff 0 {a} k * regularizedHGFunCoeff 0 {b} (n - k) =
    (ascPochhammer ℂ n).eval (a + b + n - 1) / (n ! * Gamma (a + n) * Gamma (b + n)) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      regularizedHGFunCoeff 0 {a} k * regularizedHGFunCoeff 0 {b} (n - k) =
        ((n.choose k : ℂ) *
          ((descPochhammer ℤ k).smeval (b + n - 1) *
            (descPochhammer ℤ (n - k)).smeval (a + n - 1))) /
          (n ! * Gamma (a + n) * Gamma (b + n)) := by
    intro k hk_mem
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    have ha : (Gamma (a + k))⁻¹ =
        (descPochhammer ℤ (n - k)).smeval (a + n - 1) * (Gamma (a + n))⁻¹ := by
      have han : a + k + ((n - k : ℕ) : ℂ) = a + n := by rw [Nat.cast_sub hk]; ring
      have hsub : a + n - 1 - ((n - k : ℕ) : ℂ) + 1 = a + k := by rw [Nat.cast_sub hk]; ring
      rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (a + k) (n - k), han,
        Polynomial.descPochhammer_smeval_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval, hsub]
    have hb : (Gamma (b + (n - k : ℕ)))⁻¹ =
        (descPochhammer ℤ k).smeval (b + n - 1) * (Gamma (b + n))⁻¹ := by
      have hbn : b + ((n - k : ℕ) : ℂ) + k = b + n := by rw [Nat.cast_sub hk]; ring
      have hsub : b + n - 1 - k + 1 = b + ((n - k : ℕ) : ℂ) := by rw [Nat.cast_sub hk]; ring
      rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (b + (n - k : ℕ)) k, hbn,
        Polynomial.descPochhammer_smeval_eq_ascPochhammer,
        Polynomial.ascPochhammer_smeval_eq_eval, hsub]
    have hfac : (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹ = (n.choose k : ℂ) * (n ! : ℂ)⁻¹ := by
      have hchoose : (n.choose k : ℂ) * k ! * (n - k)! = n ! := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      have hk0 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      have hnk0 : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
      have hn0 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      field_simp
      linear_combination -hchoose
    rw [regularizedHGFunCoeff_zero_singleton, regularizedHGFunCoeff_zero_singleton,
      mul_inv, mul_inv, mul_mul_mul_comm, hfac, ha, hb]
    ring
  have harg : b + n - 1 + (a + n - 1) - n + 1 = a + b + n - 1 := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l =>
      (n.choose k : ℂ) *
        ((descPochhammer ℤ k).smeval (b + n - 1) * (descPochhammer ℤ l).smeval (a + n - 1)),
    ← Ring.descPochhammer_smeval_add n (Commute.all _ _),
    Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, harg]

private theorem sum_range_regularizedHGFun_zero_singleton_mul (a b z : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (regularizedHGFunCoeff 0 {a} k * z ^ k) *
        (regularizedHGFunCoeff 0 {b} (n - k) * z ^ (n - k)) =
    (ascPochhammer ℂ n).eval (a + b + n - 1) / (n ! * Gamma (a + n) * Gamma (b + n)) * z ^ n := by
  have hpow : ∀ k ∈ Finset.range (n + 1),
      (regularizedHGFunCoeff 0 {a} k * z ^ k) *
        (regularizedHGFunCoeff 0 {b} (n - k) * z ^ (n - k)) =
      (regularizedHGFunCoeff 0 {a} k * regularizedHGFunCoeff 0 {b} (n - k)) * z ^ n := by
    intro k hk_mem
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hk]
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, sum_regularizedHGFunCoeff_zero_singleton_mul]

/-- The Cauchy product series of `₀F₁(; a; z) ₀F₁(; b; z)` converges everywhere, without pole
exclusions on `a` or `b`. -/
theorem hasSum_regularizedHGFun_zero_singleton_mul (a b z : ℂ) :
    HasSum
      (fun n : ℕ =>
        (ascPochhammer ℂ n).eval (a + b + n - 1) /
          (n ! * Gamma (a + n) * Gamma (b + n)) * z ^ n)
      (regularizedHGFun 0 {a} z * regularizedHGFun 0 {b} z) := by
  have ha := hasSum_regularizedHGFun (a := 0) (b := {a}) (by simp) z
  have hb := hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) z
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_regularizedHGFun (a := 0) (b := {a}) (by simp) z)
    (summable_norm_regularizedHGFun (a := 0) (b := {b}) (by simp) z)
  rw [ha.tsum_eq, hb.tsum_eq] at h
  simpa only [sum_range_regularizedHGFun_zero_singleton_mul] using h

/-- The Cauchy product series of `₀F₁(; a; z) ₀F₁(; b; z)` converges absolutely everywhere. -/
theorem summable_norm_regularizedHGFun_zero_singleton_mul (a b z : ℂ) :
    Summable fun n : ℕ =>
      ‖(ascPochhammer ℂ n).eval (a + b + n - 1) /
        (n ! * Gamma (a + n) * Gamma (b + n)) * z ^ n‖ := by
  simpa only [sum_range_regularizedHGFun_zero_singleton_mul] using
    summable_norm_sum_mul_range_of_summable_norm
      (summable_norm_regularizedHGFun (a := 0) (b := {a}) (by simp) z)
      (summable_norm_regularizedHGFun (a := 0) (b := {b}) (by simp) z)

/-- At real parameters and a real argument, the product of two `₀F₁` functions is given by the real
Cauchy product series. -/
theorem hasSum_regularizedHGFun_zero_singleton_ofReal_re_mul (a b y : ℝ) :
    HasSum
      (fun n : ℕ =>
        (ascPochhammer ℝ n).eval (a + b + n - 1) /
          (n ! * Real.Gamma (a + n) * Real.Gamma (b + n)) * y ^ n)
      ((regularizedHGFun 0 {(a : ℂ)} y).re * (regularizedHGFun 0 {(b : ℂ)} y).re) := by
  have h := hasSum_re (hasSum_regularizedHGFun_zero_singleton_mul a b y)
  have hre : (regularizedHGFun 0 {(a : ℂ)} y * regularizedHGFun 0 {(b : ℂ)} y).re =
      (regularizedHGFun 0 {(a : ℂ)} y).re * (regularizedHGFun 0 {(b : ℂ)} y).re := by
    simp [mul_re]
  rw [hre] at h
  refine h.congr_fun fun n => ?_
  have hc : (a : ℂ) + b + n - 1 = ((a + b + n - 1 : ℝ) : ℂ) := by push_cast; ring
  have ha : (a : ℂ) + n = ((a + n : ℝ) : ℂ) := by push_cast; ring
  have hb : (b : ℂ) + n = ((b + n : ℝ) : ℂ) := by push_cast; ring
  rw [hc, ha, hb, ← ascPochhammer_eval_ofReal, Gamma_ofReal, Gamma_ofReal]
  norm_cast

/-- If `-n` is an upper parameter, the regularized hypergeometric series converges to
`regularizedHGFun a b z` at every complex `z`. -/
theorem hasSum_regularizedHGFun_of_neg_natCast_mem {a b : Multiset ℂ} {n : ℕ}
    (ha : -(n : ℂ) ∈ a) (z : ℂ) :
    HasSum (fun k => regularizedHGFunCoeff a b k * z ^ k) (regularizedHGFun a b z) :=
  hasSum_regularizedHGFun_of_mem_eball
    (by simp [radius_regularizedHGFunSeries_eq_top_of_finite ha rfl])

/-- If `-n` is an upper parameter, the regularized hypergeometric series terminates at
degree `n`: `regularizedHGFun a b z` is the sum of its first `n + 1` terms. -/
theorem regularizedHGFun_eq_sum_range_of_neg_natCast_mem {a b : Multiset ℂ} {n : ℕ}
    (ha : -(n : ℂ) ∈ a) (z : ℂ) :
    regularizedHGFun a b z =
      ∑ k ∈ Finset.range (n + 1), regularizedHGFunCoeff a b k * z ^ k := by
  rw [regularizedHGFun, (regularizedHGFunSeries a b).sum_of_finite (n := n + 1) (fun m hm =>
    regularizedHGFunSeries_eq_zero.2 (regularizedHGFunCoeff_eq_zero_left a b m n ha hm)) z]
  simp only [FormalMultilinearSeries.partialSum, regularizedHGFunSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Convolving the regularized coefficients at `-x` with the exponential coefficients
adds the terminating upper parameter `-n`, even at poles of the lower Gamma factors. -/
theorem sum_regularizedHGFunCoeff_mul_neg_pow_mul_inv_factorial (a b : Multiset ℂ)
    (x : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), regularizedHGFunCoeff a b k * (-x) ^ k * ((n - k)! : ℂ)⁻¹ =
      regularizedHGFun (-(n : ℂ) ::ₘ a) b x / n ! := by
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem (Multiset.mem_cons_self _ _) x,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [regularizedHGFunCoeff_cons_left, TauCeti.ascPochhammer_eval_neg_natCast,
    Nat.cast_choose ℂ hk, neg_pow x]
  field_simp

/-- When `a.card ≤ b.card`, for all complex `x` and `z`,
`exp z * regularizedHGFun a b (-x * z) = ∑ₙ regularizedHGFun (-n ::ₘ a) b x * zⁿ / n!`.
The upper parameter `-n` makes each hypergeometric series on the right terminate. -/
theorem hasSum_regularizedHGFun_neg_natCast_cons_mul_pow {a b : Multiset ℂ}
    (hcard : a.card ≤ b.card) (x z : ℂ) :
    HasSum (fun n : ℕ ↦ regularizedHGFun (-(n : ℂ) ::ₘ a) b x / n ! * z ^ n)
      (exp z * regularizedHGFun a b (-x * z)) := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_regularizedHGFun hcard (-x * z)) (NormedSpace.norm_expSeries_div_summable z)
  rw [(hasSum_regularizedHGFun hcard (-x * z)).tsum_eq,
    (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq, ← exp_eq_exp_ℂ,
    mul_comm (regularizedHGFun _ _ _)] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← sum_regularizedHGFunCoeff_mul_neg_pow_mul_inv_factorial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mul_pow, ← pow_mul_pow_sub z (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  ring

/-- A terminating sum with Pochhammer coefficients is `Γ(b₁) ⋯ Γ(b_q)` times a regularized
hypergeometric function: if no lower parameter is a nonpositive integer, then
`Γ(b₁) ⋯ Γ(b_q) · regularizedHGFun ({−m} + a) b z = ∑_{k ≤ m} (−m)ₖ (a)ₖ/((b)ₖ k!) zᵏ`, the
left side of the reversal `List.terminatingSum_reverse_16_2_3` (DLMF 16.2.3). -/
theorem prod_map_Gamma_mul_regularizedHGFun_neg_natCast_cons {a b : List ℂ}
    (hb : ∀ x ∈ b, ∀ n : ℕ, x ≠ -n) (m : ℕ) (z : ℂ) :
    (b.map Gamma).prod * regularizedHGFun (-(m : ℂ) ::ₘ (a : Multiset ℂ)) b z =
      ∑ k ∈ Finset.range (m + 1), (ascPochhammer ℂ k).eval (-(m : ℂ)) *
          (a.map fun x => (ascPochhammer ℂ k).eval x).prod /
        ((b.map fun x => (ascPochhammer ℂ k).eval x).prod * (k ! : ℂ)) * z ^ k := by
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem (Multiset.mem_cons_self _ _) z,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Off the poles, `Γ(bᵢ + k) = (bᵢ)ₖ Γ(bᵢ)` with both factors nonzero.
  have hΓ : (b.map fun x => Gamma (x + k)) =
      b.map fun x => (ascPochhammer ℂ k).eval x * Gamma x :=
    List.map_congr_left fun x hx => Gamma_add_natCast_eq_ascPochhammer_eval_mul (hb x hx) k
  have hG : (b.map Gamma).prod ≠ 0 := List.prod_ne_zero fun h => by
    obtain ⟨x, hx, h0⟩ := List.mem_map.1 h
    exact Gamma_ne_zero (hb x hx) h0
  have hP : (b.map fun x => (ascPochhammer ℂ k).eval x).prod ≠ 0 := List.prod_ne_zero fun h => by
    obtain ⟨x, hx, h0⟩ := List.mem_map.1 h
    exact TauCeti.ascPochhammer_eval_ne_zero (hb x hx) k h0
  have hc : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, Multiset.map_coe,
    Multiset.prod_coe, hΓ, List.prod_map_mul]
  field_simp

open Polynomial in
/-- If `-n` is an upper parameter, `regularizedHGFun a b` is a polynomial of degree at most `n`,
whatever the other upper and the lower parameters are. -/
theorem exists_natDegree_le_regularizedHGFun_of_neg_natCast_mem {a b : Multiset ℂ} {n : ℕ}
    (ha : -(n : ℂ) ∈ a) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, regularizedHGFun a b z = p.eval z := by
  refine ⟨ofFn (n + 1) fun k => regularizedHGFunCoeff a b k,
    Nat.lt_succ_iff.mp (ofFn_natDegree_lt n.succ_pos _), fun z => ?_⟩
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem ha z,
    eval_eq_sum_range' (ofFn_natDegree_lt n.succ_pos _)]
  exact Finset.sum_congr rfl fun k hk => by
    rw [ofFn_coeff_eq_val_of_lt _ (Finset.mem_range.mp hk)]

/-- When there are at least two more upper than lower parameters and no upper parameter is a
nonpositive integer, the regularized hypergeometric series has radius of convergence `0`. -/
@[grind =] theorem radius_regularizedHGFunSeries_of_card_add_one_lt {a b : Multiset ℂ}
    (h : b.card + 1 < a.card) (ha : ∀ j ∈ a, ∀ k : ℕ, j ≠ -k) :
    (regularizedHGFunSeries a b).radius = 0 := by
  by_contra h₀
  obtain ⟨C, r, hC₀, hr₀, hC⟩ :=
    (regularizedHGFunSeries a b).le_mul_pow_of_radius_pos (pos_iff_ne_zero.2 h₀)
  -- With `k ≥ 1` further lower parameters `1` there is one more upper than lower parameter, and
  -- the coefficients are divided by `(n!)ᵏ`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  let b' := b + Multiset.replicate (k + 1) 1
  have hcoeff (n : ℕ) : regularizedHGFunCoeff a b' n =
      regularizedHGFunCoeff a b n / (n ! : ℂ) ^ (k + 1) := by
    simp only [regularizedHGFunCoeff, b', Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, add_comm (1 : ℂ), Gamma_nat_eq_factorial,
      div_div, mul_assoc]
  have h₁ : (regularizedHGFunSeries a b').radius = 1 :=
    radius_regularizedHGFunSeries_eq_one (by simp [b', hk]; ring) ha
  have h₂ : ((2 : ℝ≥0) : ENNReal) ≤ (regularizedHGFunSeries a b').radius := by
    refine (regularizedHGFunSeries a b').le_radius_of_tendsto (l := 0) ?_
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (by simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * r : ℝ)).const_mul C)
    have hn : (1 : ℝ) ≤ n ! := mod_cast n.factorial_pos
    have hCn := hC n
    simp only [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_norm] at hCn ⊢
    rw [hcoeff, norm_div, norm_pow, norm_natCast]
    push_cast
    calc _ ≤ C * r ^ n / n ! * 2 ^ n := by
          gcongr
          exact le_self_pow₀ hn k.succ_ne_zero
      _ = C * ((2 * r) ^ n / n !) := by rw [mul_pow]; ring
  rw [h₁] at h₂
  norm_num at h₂

/-- When there are at least two more upper than lower parameters and no upper parameter is a
nonpositive integer, the regularized hypergeometric series diverges at every `z ≠ 0`, and
`regularizedHGFun a b z` is the junk value `0` there. -/
theorem regularizedHGFun_of_card_add_one_lt {a b : Multiset ℂ}
    (h : b.card + 1 < a.card) (ha : ∀ j ∈ a, ∀ k : ℕ, j ≠ -k) {z : ℂ} (hz : z ≠ 0) :
    regularizedHGFun a b z = 0 := by
  rw [regularizedHGFun_eq_tsum]
  refine tsum_eq_zero_of_not_summable fun hs => ?_
  refine (regularizedHGFunSeries a b).not_summable_norm_of_radius_lt_nnNorm (x := z) ?_ ?_
  · simpa [radius_regularizedHGFunSeries_of_card_add_one_lt h ha] using hz
  · simpa [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_norm] using hs.norm

end Complex

namespace Real

/-- The real part of a complex power times a regularized `₀F₁` with real parameters
and argument factors through the real power. -/
theorem re_cpow_mul_regularizedHGFun_zero_singleton (ν b x y : ℝ) :
    ((x : ℂ) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(b : ℂ)} y).re =
      x ^ ν * (Complex.regularizedHGFun 0 {(b : ℂ)} y).re := by
  rw [rpow_def, Complex.mul_re, Complex.regularizedHGFun_zero_singleton_ofReal_im,
    mul_zero, sub_zero]

/-- Differentiate the real Bessel series with argument `c * (x / 2) ^ 2` in the
regularized `₀F₁`. The cases `c = 1` and `c = -1` give the derivatives of `I_ν` and `J_ν`. -/
theorem hasDerivAt_of_eq_rpow_mul_regularizedHGFun_zero_singleton (f : ℝ → ℝ → ℝ) (c : ℝ)
    (hf : ∀ ν x, f ν x = (x / 2) ^ ν *
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (c * (x / 2) ^ 2 : ℝ)).re)
    (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (f ν) (ν / x * f ν x + c * f (ν + 1) x) x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hpow := ((hasDerivAt_id' x).div_const 2).rpow_const (p := ν) (Or.inl hx2)
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
    (c * (x / 2) ^ 2)).comp x ((((hasDerivAt_id' x).div_const 2).fun_pow 2).const_mul c)
  refine ((hpow.mul hF).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Function.comp_apply, hf]
  rw [hf, hf, rpow_sub_one hx2, rpow_add_one hx2]
  simp only [Function.comp_apply]
  push_cast
  field_simp

end Real
