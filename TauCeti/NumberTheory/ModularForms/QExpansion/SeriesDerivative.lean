/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Term-by-term normalized derivatives of `q`-series

Let `N > 0` and let `f : ℍ → ℂ` be given everywhere by a series
`f(τ) = ∑_{n ≥ 0} a(n) exp(2πi n τ / N)`. Convergence at every point of `ℍ` already makes the
coefficients absolutely summable against `exp(-2π n t / N)` for every `t > 0`. Hence `f` is
holomorphic, and its normalized derivative `D f = (2πi)⁻¹ f'` is the term-by-term derivative
`∑ (n / N) a(n) exp(2πi n τ / N)`.

This is the passage from a complete `q`-expansion of a function to the `q`-expansion of its
normalized derivative, at an arbitrary positive width.

## Main results

* `TauCeti.UpperHalfPlane.summable_norm_mul_exp_of_summable_cexp` and
  `TauCeti.UpperHalfPlane.summable_norm_mul_qParam_pow_of_summable`: absolute convergence of a
  `q`-series that converges on `ℍ`.
* `TauCeti.UpperHalfPlane.norm_le_mul_exp_of_hasSum_cexp`: the explicit bound
  `‖f(τ)‖ ≤ C exp(-2π m Im τ / N)` on half-planes when the coefficients below `m` vanish.
* `TauCeti.UpperHalfPlane.hasDerivAt_comp_ofComplex_of_hasSum_cexp`: the term-by-term derivative.
* `TauCeti.UpperHalfPlane.mdifferentiable_of_hasSum_cexp`: such a series is holomorphic.
* `TauCeti.UpperHalfPlane.hasSum_normalizedDerivOfComplex_of_hasSum_cexp`: the normalized
  derivative is the term-by-term derivative.
-/

public section

open UpperHalfPlane Complex Filter Derivative
open scoped Real Topology Manifold

namespace TauCeti.UpperHalfPlane

variable {a : ℕ → ℂ} {N : ℝ}

/-- If a series `∑ a(n) exp(2πi n τ / N)` converges at every point of `ℍ`, then
`∑ ‖a(n)‖ exp(-2π n t / N)` converges for every `t > 0`: the terms at height `t / 2` are bounded,
and the remaining factor `exp(-π t / N) ^ n` is geometric. -/
theorem summable_norm_mul_exp_of_summable_cexp (hN : 0 < N)
    (hf : ∀ τ : ℍ, Summable fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ ‖a n‖ * Real.exp (-(2 * π * n * t / N)) := by
  have hb : Tendsto (fun n : ℕ ↦ ‖a n‖ * Real.exp (-(2 * π * n * (t / 2) / N))) atTop (𝓝 0) := by
    have h := (hf ⟨I * (t / 2 : ℝ), by simpa using half_pos ht⟩).tendsto_atTop_zero.norm
    simpa [norm_mul, Periodic.norm_exp_two_pi_mul_I_mul_natCast_mul_div] using h
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  have hr : Real.exp (-(π * t / N)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < π * t / N := by positivity
    linarith)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left C)
  have h1 : ‖a n‖ * Real.exp (-(2 * π * n * t / N)) =
      ‖a n‖ * Real.exp (-(2 * π * n * (t / 2) / N)) * Real.exp (-(π * t / N)) ^ n := by
    rw [← Real.exp_natCast_mul, mul_assoc ‖a n‖, ← Real.exp_add]
    congr 2
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (by positivity)

/-- **Explicit exponential bound at `i∞`.** Let `f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ` with
`N > 0` and `a(n) = 0` for `n < m`. Then `‖f(τ)‖ ≤ C exp(-2π m Im τ / N)` on every half-plane
`Im τ ≥ t₀ > 0`, with `C = exp(2π m t₀ / N) ∑ ‖a(n)‖ exp(-2π n t₀ / N)`. For `m = 0` this is
boundedness, and for `m = 1` it is exponential decay when the constant coefficient vanishes. -/
theorem norm_le_mul_exp_of_hasSum_cexp {f : ℍ → ℂ} (hN : 0 < N) {m : ℕ}
    (ha : ∀ n < m, a n = 0)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ))
    {t₀ : ℝ} (ht₀ : 0 < t₀) {τ : ℍ} (hτ : t₀ ≤ τ.im) :
    ‖f τ‖ ≤ Real.exp (2 * π * m * t₀ / N) *
      (∑' n : ℕ, ‖a n‖ * Real.exp (-(2 * π * n * t₀ / N))) *
        Real.exp (-(2 * π * m * τ.im / N)) := by
  have hs := summable_norm_mul_exp_of_summable_cexp hN (fun τ ↦ (hf τ).summable) ht₀
  rw [mul_right_comm, ← tsum_mul_left]
  refine (hf τ).norm_le_of_bounded (hs.mul_left _).hasSum fun n ↦ ?_
  rw [norm_mul, Periodic.norm_exp_two_pi_mul_I_mul_natCast_mul_div, coe_im, mul_left_comm]
  rcases lt_or_ge n m with hn | hn
  · simp [ha n hn]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast hn
  have key : 0 ≤ 2 * π / N * (((n : ℝ) - m) * (τ.im - t₀)) :=
    mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  linear_combination key

/-- A `q`-series of width `N` that converges at every point of `ℍ` converges absolutely there. -/
theorem summable_norm_mul_qParam_pow_of_summable (hN : 0 < N)
    (hf : ∀ τ : ℍ, Summable fun n : ℕ ↦ a n * Function.Periodic.qParam N τ ^ n) (τ : ℍ) :
    Summable fun n : ℕ ↦ ‖a n * Function.Periodic.qParam N τ ^ n‖ := by
  have hq (τ : ℍ) (n : ℕ) :
      Function.Periodic.qParam N τ ^ n = cexp (2 * π * I * n * τ / N) := by
    rw [← zpow_natCast, Periodic.qParam_zpow, Int.cast_natCast]
  refine (summable_norm_mul_exp_of_summable_cexp hN
    (fun τ ↦ (hf τ).congr fun n ↦ by rw [hq]) τ.im_pos).congr fun n ↦ ?_
  rw [norm_mul, hq, Periodic.norm_exp_two_pi_mul_I_mul_natCast_mul_div, UpperHalfPlane.coe_im]

/-- On the half-plane `Im z > ε`, the differentiated terms `a(n) (2πi n / N) exp(2πi n z / N)` are
dominated by `(2 / ε) ‖a(n)‖ exp(-π n ε / N)`, a series that converges by hypothesis. -/
private lemma norm_deriv_term_le (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (n : ℕ) {z : ℂ}
    (hz : ε < z.im) :
    ‖a n * (cexp (2 * π * I * n * z / N) * (2 * π * I * n / N))‖ ≤
      2 / ε * (‖a n‖ * Real.exp (-(2 * π * n * (ε / 2) / N))) := by
  -- With `x = π n ε / N`, the bound `x ≤ exp x` gives `x exp(-2x) ≤ exp(-x)`.
  have hx : (π * n * ε / N) * Real.exp (-(2 * (π * n * ε / N))) ≤ Real.exp (-(π * n * ε / N)) := by
    set x := π * n * ε / N
    have h1 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc x * Real.exp (-(2 * x)) = x * Real.exp (-x) * Real.exp (-x) := by
          rw [show -(2 * x) = -x + -x by ring, Real.exp_add, mul_assoc]
      _ ≤ Real.exp x * Real.exp (-x) * Real.exp (-x) := by
          gcongr
          linarith [Real.add_one_le_exp x]
      _ = Real.exp (-x) := by rw [h1, one_mul]
  have hcoef : 2 * π * n / N = 2 / ε * (π * n * ε / N) := by
    field_simp
  have hexp : Real.exp (-(2 * π * n * z.im / N)) ≤ Real.exp (-(2 * π * n * ε / N)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    gcongr
  have hnorm : ‖a n * (cexp (2 * π * I * n * z / N) * (2 * π * I * n / N))‖ =
      ‖a n‖ * (Real.exp (-(2 * π * n * z.im / N)) * (2 * π * n / N)) := by
    simp only [norm_mul, Periodic.norm_exp_two_pi_mul_I_mul_natCast_mul_div, norm_div,
      Complex.norm_real, Complex.norm_I, Complex.norm_natCast, Real.norm_of_nonneg hN.le,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    ring
  rw [hnorm]
  calc ‖a n‖ * (Real.exp (-(2 * π * n * z.im / N)) * (2 * π * n / N))
      ≤ ‖a n‖ * (Real.exp (-(2 * π * n * ε / N)) * (2 * π * n / N)) := by gcongr
    _ = 2 / ε * (‖a n‖ * ((π * n * ε / N) * Real.exp (-(2 * (π * n * ε / N))))) := by
        rw [show 2 * π * n * ε / N = 2 * (π * n * ε / N) by ring, hcoef]
        ring
    _ ≤ 2 / ε * (‖a n‖ * Real.exp (-(π * n * ε / N))) := by gcongr
    _ = _ := by rw [show 2 * π * n * (ε / 2) / N = π * n * ε / N by ring]

/-- The differentiated series `∑ a(n) (2πi n / N) exp(2πi n z / N)` converges at every `z` with
`Im z > 0`. -/
private lemma summable_deriv_term (hN : 0 < N)
    (habs : ∀ t, 0 < t → Summable fun n : ℕ ↦ ‖a n‖ * Real.exp (-(2 * π * n * t / N)))
    {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦ a n * (cexp (2 * π * I * n * z / N) * (2 * π * I * n / N)) :=
  .of_norm_bounded ((habs _ (half_pos (half_pos hz))).mul_left _)
    fun n ↦ norm_deriv_term_le hN (half_pos hz) n (half_lt_self hz)

/-- **Term-by-term derivative of a `q`-series.** If `f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ`, then
at every `z` with `Im z > 0` the function `f ∘ ofComplex` has derivative
`∑ a(n) (2πi n / N) exp(2πi n z / N)`. -/
theorem hasDerivAt_comp_ofComplex_of_hasSum_cexp {f : ℍ → ℂ} (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ))
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (f ∘ ofComplex)
      (∑' n : ℕ, a n * (cexp (2 * π * I * n * z / N) * (2 * π * I * n / N))) z := by
  have habs := fun t (ht : 0 < t) ↦
    summable_norm_mul_exp_of_summable_cexp hN (fun τ ↦ (hf τ).summable) ht
  have hε : 0 < z.im / 2 := by positivity
  have hopen : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const continuous_im
  have hmem : z ∈ {w : ℂ | z.im / 2 < w.im} := by
    simp only [Set.mem_ofPred_eq]
    linarith
  have hg : ∀ n (y : ℂ), HasDerivAt (fun w ↦ a n * cexp (2 * π * I * n * w / N))
      (a n * (cexp (2 * π * I * n * y / N) * (2 * π * I * n / N))) y := by
    intro n y
    simpa using ((((hasDerivAt_id y).const_mul (2 * π * I * n)).div_const (N : ℂ)).cexp).const_mul
      (a n)
  have hsum := hasDerivAt_tsum_of_isPreconnected ((habs _ (half_pos hε)).mul_left _) hopen
    ((convex_halfSpace_gt Complex.imLm.isLinear _).isPreconnected) (fun n y _ ↦ hg n y)
    (fun n _ hy ↦ norm_deriv_term_le hN hε n hy) hmem (hf ⟨z, hz⟩).summable hmem
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (hf ⟨w, hw⟩).tsum_eq.symm

/-- A function on `ℍ` given everywhere by a `q`-series `∑ a(n) exp(2πi n τ / N)` is
holomorphic. -/
theorem mdifferentiable_of_hasSum_cexp {f : ℍ → ℂ} (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) : MDiff f :=
  UpperHalfPlane.mdifferentiable_iff.mpr fun _ hz ↦
    (hasDerivAt_comp_ofComplex_of_hasSum_cexp hN hf hz).differentiableAt
      |>.differentiableWithinAt

/-- **Normalized derivative of a `q`-series.** If `f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ`, then
the normalized derivative `D f = (2πi)⁻¹ f'` is `∑ (n / N) a(n) exp(2πi n τ / N)`. -/
theorem hasSum_normalizedDerivOfComplex_of_hasSum_cexp {f : ℍ → ℂ} (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ n / N * a n * cexp (2 * π * I * n * τ / N)) (D f τ) := by
  rw [normalizedDerivOfComplex, (hasDerivAt_comp_ofComplex_of_hasSum_cexp hN hf τ.im_pos).deriv]
  convert (summable_deriv_term hN
    (fun _ ht ↦ summable_norm_mul_exp_of_summable_cexp hN (fun τ ↦ (hf τ).summable) ht)
    τ.im_pos).hasSum.mul_left (2 * π * I)⁻¹ using 1
  funext n
  field_simp

end TauCeti.UpperHalfPlane
