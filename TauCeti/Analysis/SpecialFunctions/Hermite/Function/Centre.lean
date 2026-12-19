/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
public import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.ODE.PerturbedOscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Hermite functions near the centre

This file studies the Hermite functions `ψₙ` (`TauCeti.hermiteFunction`) near the origin, the
centre of the bulk of the oscillation region `|x| < √(2n + 1)`.

* **Values at the origin.** The odd Hermite functions vanish at `0`, the derivative at `0` is
  `ψₙ'(0) = √(2n) ψ_{n-1}(0)`, and the values satisfy the two-step recurrence
  `√(2(n + 1)) ψ_{n+1}(0) = -√(2n) ψ_{n-1}(0)`. Comparing with Wallis' product gives the exact
  identity `π Wₖ (2k + 1) ψ_{2k}(0)⁴ = 1`, where `Wₖ = Real.Wallis.W k` is the `k`th partial Wallis
  product; since `Wₖ → π / 2`, `√(2(n+1)) (ψ_{n+1}(0)² + ψₙ(0)²) → 2 / π`.
* **Christoffel–Darboux.**
  `(x - y) ∑_{k<n} ψₖ(x) ψₖ(y) = √(n/2) (ψₙ(x) ψ_{n-1}(y) - ψ_{n-1}(x) ψₙ(y))`, from the
  three-term recurrence `x ψₙ = √((n+1)/2) ψ_{n+1} + √(n/2) ψ_{n-1}`.
* **Comparison with trigonometric functions.** Rescaled by `s ≠ 0`, `t ↦ ψₖ(t / s)` solves
  `u'' = -(1 + ε) u` with `ε(t) = (2k + 1) / s² - 1 - t² / s⁴`. The comparison with the harmonic
  oscillator (`TauCeti.abs_sub_cos_sin_le_of_hasDerivAt`) bounds the distance of `ψₖ(t / s)` from
  `ψₖ(0) cos t + (√(2k) / s) ψ_{k-1}(0) sin t`, and of its derivative from the derivative of that
  function, uniformly for `|t| ≤ T`. For `s² = 2n` and `k = n` or `k = n - 1` the coefficient `ε`
  is `O(1/n)` on `[-T, T]`: this is the bulk (Plancherel–Rotach) asymptotics at the centre, the
  input of the sine-kernel limit of the GUE.

## Main results

* `TauCeti.hermiteFunction_apply_zero_of_odd`, `TauCeti.deriv_hermiteFunction_apply_zero`,
  `TauCeti.sqrt_mul_hermiteFunction_succ_apply_zero`: values at the origin.
* `TauCeti.pi_mul_W_mul_hermiteFunction_apply_zero_pow_four`: the Wallis identity.
* `TauCeti.tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq`: the normalization limit.
* `TauCeti.sub_mul_sum_hermiteFunction_mul`: the Christoffel–Darboux formula.
* `TauCeti.hasDerivAt_hermiteFunction_div`: the derivative of a rescaled Hermite function.
* `TauCeti.abs_hermiteFunction_div_sub_le`, `TauCeti.abs_deriv_hermiteFunction_div_sub_le`:
  the comparison bounds near the centre.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.2 (Christoffel–Darboux, Lemma 3.2.7) and §3.5.
* G. Szegő, *Orthogonal Polynomials*, AMS (1975), Theorem 8.22.6 (Plancherel–Rotach).
-/

public section

open Real Filter Topology Set Finset

namespace TauCeti

/-! ### Values at the origin -/

/-- The odd Hermite functions vanish at the origin. -/
theorem hermiteFunction_apply_zero_of_odd {n : ℕ} (hn : Odd n) : hermiteFunction n 0 = 0 := by
  have h := hermiteFunction_neg n 0
  rw [neg_zero, hn.neg_one_pow] at h
  linarith

/-- The derivative of a Hermite function at the origin: `ψₙ'(0) = √(2n) ψ_{n-1}(0)`. -/
theorem deriv_hermiteFunction_apply_zero (n : ℕ) :
    deriv (hermiteFunction n) 0 = √(2 * n) * hermiteFunction (n - 1) 0 := by
  simpa using mul_add_deriv_hermiteFunction n 0

/-- The **two-step recurrence at the origin**: `√(2(n + 1)) ψ_{n+1}(0) = -√(2n) ψ_{n-1}(0)`. -/
theorem sqrt_mul_hermiteFunction_succ_apply_zero (n : ℕ) :
    √(2 * ((n : ℝ) + 1)) * hermiteFunction (n + 1) 0 = -(√(2 * n) * hermiteFunction (n - 1) 0) := by
  rw [← mul_sub_deriv_hermiteFunction, deriv_hermiteFunction_apply_zero, zero_mul, zero_sub]

/-- The squared two-step recurrence at the even points:
`ψ_{2k+2}(0)² = (2k + 1) / (2k + 2) · ψ_{2k}(0)²`. -/
private theorem hermiteFunction_two_mul_add_two_apply_zero_sq (k : ℕ) :
    hermiteFunction (2 * k + 2) 0 ^ 2 =
      (2 * k + 1) / (2 * k + 2) * hermiteFunction (2 * k) 0 ^ 2 := by
  have h := congrArg (· ^ 2) (sqrt_mul_hermiteFunction_succ_apply_zero (2 * k + 1))
  simp only [mul_pow, neg_sq, Nat.add_sub_cancel] at h
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)] at h
  push_cast at h
  field_simp
  linarith

/-- **The Wallis identity for the Hermite functions at the origin**:
`π Wₖ (2k + 1) ψ_{2k}(0)⁴ = 1`, where `Wₖ` is the partial Wallis product `Real.Wallis.W k`. -/
theorem pi_mul_W_mul_hermiteFunction_apply_zero_pow_four (k : ℕ) :
    π * Wallis.W k * (2 * k + 1) * hermiteFunction (2 * k) 0 ^ 4 = 1 := by
  induction k with
  | zero =>
    have hπ : (√(√π)) ^ 4 = π := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt pi_pos.le]
    simp only [Wallis.W, range_zero, Finset.prod_empty, CharP.cast_eq_zero, mul_zero, zero_add,
      mul_one, hermiteFunction_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, exp_zero, one_div, inv_pow, hπ]
    exact mul_inv_cancel₀ pi_ne_zero
  | succ k ih =>
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul] at ih ⊢
    calc _ = π * Wallis.W k * (2 * k + 1) * (hermiteFunction (2 * k) 0 ^ 2) ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, hermiteFunction_two_mul_add_two_apply_zero_sq,
            Wallis.W_succ]
          push_cast
          field_simp
          ring
      _ = 1 := ih

/-- `ψ_{2k}(0)²` in terms of the partial Wallis product: `(2k + 1) ψ_{2k}(0)⁴ = (π Wₖ)⁻¹`. -/
private theorem mul_hermiteFunction_apply_zero_pow_four (k : ℕ) :
    (2 * k + 1) * hermiteFunction (2 * k) 0 ^ 4 = (π * Wallis.W k)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  linear_combination pi_mul_W_mul_hermiteFunction_apply_zero_pow_four k

/-- The squared normalization: `2(n + 1) (ψ_{n+1}(0)² + ψₙ(0)²)² → 4 / π²`, treated separately
along even and odd `n`. -/
private theorem tendsto_two_mul_hermiteFunction_apply_zero_sq_add_sq_sq :
    Tendsto (fun n : ℕ ↦ 2 * ((n + 1 : ℕ) : ℝ) *
      (hermiteFunction (n + 1) 0 ^ 2 + hermiteFunction n 0 ^ 2) ^ 2) atTop (𝓝 (4 / π ^ 2)) := by
  -- the squares of the terms are `2 / (π Wₖ)` at `n = 2k` and `2 / (π Wₖ₊₁) · (2k+2)/(2k+3)` at
  -- `n = 2k + 1`; both tend to `4 / π²`
  have hW : Tendsto (fun k : ℕ ↦ 2 * (π * Wallis.W k)⁻¹) atTop (𝓝 (4 / π ^ 2)) := by
    have := ((Wallis.tendsto_W_nhds_pi_div_two.const_mul π).inv₀ (by positivity)).const_mul 2
    convert this using 2
    field_simp
    ring
  have hr : Tendsto (fun k : ℕ ↦ ((2 * k + 2 : ℝ)) / (2 * k + 3)) atTop (𝓝 1) := by
    have h := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) (1 / 2 : ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have heven : Tendsto (fun k : ℕ ↦ 2 * ((2 * k + 1 : ℕ) : ℝ) *
      (hermiteFunction (2 * k + 1) 0 ^ 2 + hermiteFunction (2 * k) 0 ^ 2) ^ 2) atTop
      (𝓝 (4 / π ^ 2)) := by
    refine hW.congr fun k ↦ ?_
    rw [hermiteFunction_apply_zero_of_odd (odd_two_mul_add_one k),
      ← mul_hermiteFunction_apply_zero_pow_four]
    push_cast
    ring
  have hodd : Tendsto (fun k : ℕ ↦ 2 * ((2 * k + 1 + 1 : ℕ) : ℝ) *
      (hermiteFunction (2 * k + 1 + 1) 0 ^ 2 + hermiteFunction (2 * k + 1) 0 ^ 2) ^ 2) atTop
      (𝓝 (4 / π ^ 2)) := by
    have := (hW.comp (tendsto_add_atTop_nat 1)).mul hr
    rw [mul_one] at this
    refine this.congr fun k ↦ ?_
    have h := mul_hermiteFunction_apply_zero_pow_four (k + 1)
    rw [hermiteFunction_apply_zero_of_odd (odd_two_mul_add_one k),
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring] at *
    simp only [Function.comp_apply, ← h]
    push_cast
    field_simp
    ring
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨2 * (N₁ + N₂) + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-- **Normalization of the Hermite functions at the origin**:
`√(2(n + 1)) (ψ_{n+1}(0)² + ψₙ(0)²) → 2 / π`. -/
theorem tendsto_sqrt_mul_hermiteFunction_apply_zero_sq_add_sq :
    Tendsto (fun n : ℕ ↦ √(2 * ((n : ℝ) + 1)) *
      (hermiteFunction (n + 1) 0 ^ 2 + hermiteFunction n 0 ^ 2)) atTop (𝓝 (2 / π)) := by
  have h4 : √(4 / π ^ 2) = 2 / π := by
    rw [sqrt_div' _ (by positivity), sqrt_sq pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq zero_le_two]
  rw [← h4]
  refine (continuous_sqrt.tendsto _).comp tendsto_two_mul_hermiteFunction_apply_zero_sq_add_sq_sq
    |>.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [sqrt_mul' _ (by positivity), sqrt_sq (by positivity)]
  push_cast
  ring_nf

/-! ### The Christoffel–Darboux formula -/

/-- **The Christoffel–Darboux formula for the Hermite functions**:
`(x - y) ∑_{k<n} ψₖ(x) ψₖ(y) = √(n / 2) (ψₙ(x) ψ_{n-1}(y) - ψ_{n-1}(x) ψₙ(y))`. -/
theorem sub_mul_sum_hermiteFunction_mul (n : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ range n, hermiteFunction k x * hermiteFunction k y =
      √((n : ℝ) / 2) * (hermiteFunction n x * hermiteFunction (n - 1) y -
        hermiteFunction (n - 1) x * hermiteFunction n y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hx := mul_hermiteFunction n x
    have hy := mul_hermiteFunction n y
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination hermiteFunction n y * hx - hermiteFunction n x * hy

/-! ### Comparison with trigonometric functions near the centre -/

variable {k : ℕ} {s T t : ℝ}

/-- The **derivative of a rescaled Hermite function**: `t ↦ ψₖ(t / s)` has derivative
`ψₖ'(t / s) / s`. -/
theorem hasDerivAt_hermiteFunction_div (k : ℕ) (s t : ℝ) :
    HasDerivAt (fun t ↦ hermiteFunction k (t / s)) (deriv (hermiteFunction k) (t / s) / s) t := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / s) (1 / s) t := by
    simpa using (hasDerivAt_id t).div_const s
  have h1 := ((contDiff_hermiteFunction k).differentiable (by simp)).differentiableAt
    (x := t / s) |>.hasDerivAt
  have hc1 : HasDerivAt (fun t ↦ hermiteFunction k (t / s))
      (deriv (hermiteFunction k) (t / s) * (1 / s)) t := h1.comp t hd
  convert hc1 using 1
  ring

/-- The derivative `t ↦ ψₖ'(t / s) / s` of the rescaled Hermite function has derivative
`-(1 + ε(t)) ψₖ(t / s)` with `ε(t) = (2k + 1) / s² - 1 - t² / s⁴`. -/
private theorem hasDerivAt_deriv_hermiteFunction_div (k : ℕ) (s t : ℝ) :
    HasDerivAt (fun t ↦ deriv (hermiteFunction k) (t / s) / s)
      (-(1 + ((2 * k + 1) / s ^ 2 - 1 - t ^ 2 / s ^ 4)) * hermiteFunction k (t / s)) t := by
  -- for `s = 0` both sides vanish: the function is `0` and the coefficient is `-(1 - 1)`
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hasDerivAt_const t (0 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ t / s) (1 / s) t := by
    simpa using (hasDerivAt_id t).div_const s
  have hc2 := ((hasDerivAt_deriv_hermiteFunction k (t / s)).comp t hd).div_const s
  convert hc2 using 1 <;> first | rfl | (field_simp; ring)

/-- The coefficient `ε` of the rescaled Hermite equation is at most
`|(2k + 1) / s² - 1| + T² / s⁴` on `[-T, T]`. -/
private theorem abs_coeff_le (ht : t ∈ Icc (-T) T) :
    |(2 * k + 1) / s ^ 2 - 1 - t ^ 2 / s ^ 4| ≤ |(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4 := by
  have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' ht.1 ht.2
  calc |(2 * k + 1) / s ^ 2 - 1 - t ^ 2 / s ^ 4| ≤ |(2 * k + 1) / s ^ 2 - 1| + |t ^ 2 / s ^ 4| :=
        abs_sub _ _
    _ ≤ |(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4 := by
        rw [abs_of_nonneg (a := t ^ 2 / s ^ 4) (by positivity)]
        gcongr

/-- **Hermite functions near the centre.** For `|t| ≤ T`, the rescaled Hermite
function `ψₖ(t / s)` differs from `ψₖ(0) cos t + (√(2k) / s) ψ_{k-1}(0) sin t` by at most
`δ (|ψₖ(0)| + |√(2k) / s · ψ_{k-1}(0)|) exp ((1 + δ) |t|)`, where
`δ = |(2k + 1) / s² - 1| + T² / s⁴`. -/
theorem abs_hermiteFunction_div_sub_le (ht : t ∈ Icc (-T) T) :
    |hermiteFunction k (t / s) - (hermiteFunction k 0 * cos t +
        √(2 * k) * hermiteFunction (k - 1) 0 / s * sin t)| ≤
      (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4) *
        (|hermiteFunction k 0| + |√(2 * k) * hermiteFunction (k - 1) 0 / s|) *
          exp ((1 + (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4)) * |t|) := by
  have h := abs_sub_cos_sin_le_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_hermiteFunction_div k s t)
    (fun t _ ↦ hasDerivAt_deriv_hermiteFunction_div k s t) (fun _ ht ↦ abs_coeff_le ht) ht
  simpa only [zero_div, deriv_hermiteFunction_apply_zero] using h

/-- **Derivatives of Hermite functions near the centre.** For `|t| ≤ T`, the
derivative `ψₖ'(t / s) / s` of `t ↦ ψₖ(t / s)` differs from
`(√(2k) / s) ψ_{k-1}(0) cos t - ψₖ(0) sin t` by at most
`δ (|ψₖ(0)| + |√(2k) / s · ψ_{k-1}(0)|) exp ((1 + δ) |t|)`, where
`δ = |(2k + 1) / s² - 1| + T² / s⁴`. -/
theorem abs_deriv_hermiteFunction_div_sub_le (ht : t ∈ Icc (-T) T) :
    |deriv (hermiteFunction k) (t / s) / s - (√(2 * k) * hermiteFunction (k - 1) 0 / s * cos t -
        hermiteFunction k 0 * sin t)| ≤
      (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4) *
        (|hermiteFunction k 0| + |√(2 * k) * hermiteFunction (k - 1) 0 / s|) *
          exp ((1 + (|(2 * k + 1) / s ^ 2 - 1| + T ^ 2 / s ^ 4)) * |t|) := by
  have h := abs_deriv_sub_cos_sin_le_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_hermiteFunction_div k s t)
    (fun t _ ↦ hasDerivAt_deriv_hermiteFunction_div k s t) (fun _ ht ↦ abs_coeff_le ht) ht
  simpa only [zero_div, deriv_hermiteFunction_apply_zero] using h

end TauCeti
