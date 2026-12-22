/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The normalising factor of a resonance

For `p > 0` put `γ(p) = √2 / √(sinh 2p)` (`TauCeti.resonanceFactor`). Near a point `s` where a
Hermite–Biehler function `E(t, ·)` of a Dirac system has a zero `z₀ = x₀ - i p / t` at distance
comparable to `1 / t`, the function is approximated by a unimodular multiple of
`γ(p) sin (t (z - z₀))`, up to a constant depending only on `s`; for real `z` the argument of the
sine is `a + i p` with `a` real. The factor `γ(p)` normalises these functions: the modulus of
`γ(p) sin (a + i p)` tends to `1` as `p → ∞`, uniformly in `a`.

## Main results

* `TauCeti.resonanceFactor_sq_mul_sinh`: `γ(p)² sinh 2p = 2`.
* `TauCeti.isEquivalent_resonanceFactor`: `γ(p) ~ 2 e^{-p}` as `p → ∞`.
* `TauCeti.norm_resonanceFactor_mul_sin_sq`:
  `|γ(p) sin (a + ip)|² = 2 (sin² a + sinh² p) / sinh 2p`.
* `TauCeti.tanh_le_norm_resonanceFactor_mul_sin_sq`,
  `TauCeti.norm_resonanceFactor_mul_sin_sq_le`: this lies in `[tanh p, coth p]`.
* `TauCeti.tendstoUniformly_norm_resonanceFactor_mul_sin_sq`: it tends to `1` as `p → ∞`,
  uniformly in `a`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, (7.4).
-/

public section

open Filter Topology Asymptotics

namespace TauCeti

/-- The normalising factor `γ(p) = √2 / √(sinh 2p)` of a resonance, for `p > 0`. For `p ≤ 0` it
takes the junk value `0`. -/
noncomputable def resonanceFactor (p : ℝ) : ℝ := √2 / √(Real.sinh (2 * p))

variable {p : ℝ}

/-- The defining formula `γ(p) = √2 / √(sinh 2p)`. -/
theorem resonanceFactor_def (p : ℝ) : resonanceFactor p = √2 / √(Real.sinh (2 * p)) := (rfl)

/-- `γ(p) > 0` for `p > 0`. -/
theorem resonanceFactor_pos (hp : 0 < p) : 0 < resonanceFactor p := by
  have : 0 < Real.sinh (2 * p) := Real.sinh_pos_iff.2 (by positivity)
  rw [resonanceFactor_def]
  positivity

/-- `γ(p) ≥ 0`. -/
theorem resonanceFactor_nonneg (p : ℝ) : 0 ≤ resonanceFactor p := by
  rw [resonanceFactor_def]
  positivity

/-- `γ(p)² = 2 / sinh 2p` for `p ≥ 0`. -/
theorem resonanceFactor_sq (hp : 0 ≤ p) : resonanceFactor p ^ 2 = 2 / Real.sinh (2 * p) := by
  rw [resonanceFactor_def, div_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (Real.sinh_nonneg_iff.2 (by positivity))]

/-- `γ(p)² sinh 2p = 2` for `p > 0`. -/
theorem resonanceFactor_sq_mul_sinh (hp : 0 < p) :
    resonanceFactor p ^ 2 * Real.sinh (2 * p) = 2 := by
  rw [resonanceFactor_sq hp.le, div_mul_cancel₀ _ (Real.sinh_pos_iff.2 (by positivity)).ne']

/-- `γ(p) ~ 2 e^{-p}` as `p → ∞`. -/
theorem isEquivalent_resonanceFactor :
    resonanceFactor ~[atTop] fun p ↦ 2 * Real.exp (-p) := by
  refine (isEquivalent_iff_tendsto_one (.of_forall fun p ↦ by positivity)).2 ?_
  -- The quotient is `1 / √(1 - e^{-4p})`.
  have hexp : Tendsto (fun p : ℝ ↦ Real.exp (-(4 * p))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop four_pos)
  have hlim : Tendsto (fun p : ℝ ↦ 1 / √(1 - Real.exp (-(4 * p)))) atTop (𝓝 1) := by
    have hden : Tendsto (fun p : ℝ ↦ √(1 - Real.exp (-(4 * p)))) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).sqrt
    simpa using hden.inv₀ one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have h1 : 0 < 1 - Real.exp (-(4 * p)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have hsinh : Real.sinh (2 * p) = Real.exp p ^ 2 * (1 - Real.exp (-(4 * p))) / 2 := by
    rw [Real.sinh_eq, ← Real.exp_natCast_mul, mul_sub, ← Real.exp_add]
    push_cast
    ring_nf
  change 1 / √(1 - Real.exp (-(4 * p))) = resonanceFactor p / (2 * Real.exp (-p))
  rw [resonanceFactor_def, hsinh, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos p).le, Real.exp_neg p]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h3 := (Real.sqrt_pos.2 h1).ne'
  have h4 := (Real.exp_pos p).ne'
  generalize √(1 - Real.exp (-(4 * p))) = w at h3 ⊢
  generalize Real.exp p = e at h4 ⊢
  field_simp
  linear_combination -h2

/-- `|sin (a + ip)|² = sin² a + sinh² p` for real `a` and `p`. -/
theorem norm_sin_ofReal_add_ofReal_mul_I_sq (a p : ℝ) :
    ‖Complex.sin (a + p * Complex.I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh p ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination Real.sin a ^ 2 * Real.cosh_sq p + Real.sinh p ^ 2 * Real.sin_sq_add_cos_sq a

/-- For real `a` and `p ≥ 0`, `|γ(p) sin (a + ip)|² = 2 (sin² a + sinh² p) / sinh 2p`. -/
theorem norm_resonanceFactor_mul_sin_sq (hp : 0 ≤ p) (a : ℝ) :
    ‖(resonanceFactor p : ℂ) * Complex.sin (a + p * Complex.I)‖ ^ 2 =
      2 * (Real.sin a ^ 2 + Real.sinh p ^ 2) / Real.sinh (2 * p) := by
  rw [norm_mul, mul_pow, norm_sin_ofReal_add_ofReal_mul_I_sq, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, resonanceFactor_sq hp, div_mul_eq_mul_div]

/-- For real `a` and `p`, `tanh p ≤ |γ(p) sin (a + ip)|²`. For `p ≤ 0` the left side is
nonpositive. -/
theorem tanh_le_norm_resonanceFactor_mul_sin_sq (p a : ℝ) :
    Real.tanh p ≤ ‖(resonanceFactor p : ℂ) * Complex.sin (a + p * Complex.I)‖ ^ 2 := by
  rcases le_or_gt p 0 with hp | hp
  · refine le_trans ?_ (sq_nonneg _)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 hp) (Real.cosh_pos p).le
  have := Real.sinh_pos_iff.2 hp
  have hc := Real.cosh_pos p
  rw [norm_resonanceFactor_mul_sin_sq hp.le, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul,
    div_le_div_iff₀ hc (by positivity)]
  nlinarith [mul_nonneg hc.le (sq_nonneg (Real.sin a))]

/-- For real `a` and `p ≥ 0`, `|γ(p) sin (a + ip)|² ≤ coth p`, with `coth p` written as
`(tanh p)⁻¹`. -/
theorem norm_resonanceFactor_mul_sin_sq_le (hp : 0 ≤ p) (a : ℝ) :
    ‖(resonanceFactor p : ℂ) * Complex.sin (a + p * Complex.I)‖ ^ 2 ≤ (Real.tanh p)⁻¹ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [resonanceFactor_def]
  have hs := Real.sinh_pos_iff.2 hp
  have := Real.cosh_pos p
  rw [norm_resonanceFactor_mul_sin_sq hp.le, Real.tanh_eq_sinh_div_cosh, inv_div,
    Real.sinh_two_mul, div_le_div_iff₀ (by positivity) hs]
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 (Real.sin_sq_le_one a)), Real.cosh_sq p]

/-- As `p → ∞`, `|γ(p) sin (a + ip)|²` tends to `1`, uniformly in the real number `a`. -/
theorem tendstoUniformly_norm_resonanceFactor_mul_sin_sq :
    TendstoUniformly
      (fun p a : ℝ ↦ ‖(resonanceFactor p : ℂ) * Complex.sin (a + p * Complex.I)‖ ^ 2)
      (fun _ ↦ 1) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hinv : Tendsto (fun p ↦ (Real.tanh p)⁻¹) atTop (𝓝 1) := by
    simpa using Real.tendsto_tanh_atTop.inv₀ one_ne_zero
  filter_upwards [Real.tendsto_tanh_atTop.eventually_const_lt (sub_lt_self 1 hε),
    hinv.eventually_lt_const (lt_add_of_pos_right 1 hε), eventually_ge_atTop 0] with p h1 h2 hp a
  rw [dist_comm, Real.dist_eq, abs_lt]
  constructor <;>
    linarith [tanh_le_norm_resonanceFactor_mul_sin_sq p a, norm_resonanceFactor_mul_sin_sq_le hp a]

end TauCeti
