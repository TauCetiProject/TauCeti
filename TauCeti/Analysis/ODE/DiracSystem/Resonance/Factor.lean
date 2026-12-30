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
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The normalising factor of a resonance

For `p > 0` put `γ(p) = √2 / √(sinh 2p)` (`TauCeti.resonanceFactor`). This is the factor that
normalises the functions `a ↦ sin (a + i p)` of a real variable: the modulus of
`γ(p) sin (a + i p)` tends to `1` as `p → ∞`, uniformly in `a`.

## Main results

* `TauCeti.resonanceFactor_sq_mul_sinh`: `γ(p)² sinh 2p = 2`.
* `TauCeti.resonanceFactor_mul_resonanceFactor`: `γ(p) γ(p') = 2 / √(sinh 2p sinh 2p')`.
* `TauCeti.pos_and_resonanceFactor_eq_iff`: for `g ≥ 0`, `g² sinh 2p = 2` exactly when `p > 0` and
  `γ(p) = g`.
* `TauCeti.isEquivalent_resonanceFactor`: `γ(p) ~ 2 e^{-p}` as `p → ∞`.
* `TauCeti.two_mul_exp_neg_le_resonanceFactor`: `2 e^{-p} ≤ γ(p)` for `p > 0`.
* `TauCeti.sq_norm_resonanceFactor_mul_sin`:
  `|γ(p) sin (a + ip)|² = 2 (sin² a + sinh² p) / sinh 2p`.
* `TauCeti.tanh_le_sq_norm_resonanceFactor_mul_sin`,
  `TauCeti.sq_norm_resonanceFactor_mul_sin_le`: this lies in `[tanh p, coth p]`.
* `TauCeti.tendstoUniformly_sq_norm_resonanceFactor_mul_sin`: it tends to `1` as `p → ∞`,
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

/-- `γ(p) = 0` for `p ≤ 0`. -/
theorem resonanceFactor_of_nonpos (hp : p ≤ 0) : resonanceFactor p = 0 := by
  rw [resonanceFactor_def, Real.sqrt_eq_zero'.2 (Real.sinh_nonpos_iff.2 (by linarith)), div_zero]

/-- `γ(0) = 0`. -/
@[simp] theorem resonanceFactor_zero : resonanceFactor 0 = 0 := resonanceFactor_of_nonpos le_rfl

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

/-- `γ(p) γ(p') = 2 / √(sinh 2p sinh 2p')` for `p ≥ 0`. -/
theorem resonanceFactor_mul_resonanceFactor (hp : 0 ≤ p) (p' : ℝ) :
    resonanceFactor p * resonanceFactor p' =
      2 / √(Real.sinh (2 * p) * Real.sinh (2 * p')) := by
  rw [resonanceFactor_def, resonanceFactor_def, div_mul_div_comm,
    Real.mul_self_sqrt zero_le_two, Real.sqrt_mul (Real.sinh_nonneg_iff.2 (by positivity))]

/-- The relation `g² sinh 2p = 2` characterises `γ(p)` for `p > 0`: for `g ≥ 0` it holds exactly
when `p > 0` and `γ(p) = g`. -/
theorem pos_and_resonanceFactor_eq_iff {g : ℝ} (hg : 0 ≤ g) :
    0 < p ∧ resonanceFactor p = g ↔ g ^ 2 * Real.sinh (2 * p) = 2 := by
  refine ⟨fun ⟨hp, h⟩ ↦ h ▸ resonanceFactor_sq_mul_sinh hp, fun h ↦ ?_⟩
  have hsinh : 0 < Real.sinh (2 * p) := pos_of_mul_pos_right (two_pos.trans_eq h.symm) (sq_nonneg g)
  have hp : 0 < p := by linarith [Real.sinh_pos_iff.1 hsinh]
  refine ⟨hp, (sq_eq_sq₀ (resonanceFactor_nonneg p) hg).1 ?_⟩
  rw [resonanceFactor_sq hp.le, div_eq_iff hsinh.ne', h]

/-- The closed form `γ(p) = 2 e^{-p} / √(1 - e^{-4p})` for `p > 0`. -/
private theorem resonanceFactor_eq_exp_div (hp : 0 < p) :
    resonanceFactor p = 2 * Real.exp (-p) / √(1 - Real.exp (-(4 * p))) := by
  have h1 : 0 < 1 - Real.exp (-(4 * p)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  -- Both sides are nonnegative, so it suffices to compare their squares, which are rational
  -- functions of `e^p`.
  rw [← sq_eq_sq₀ (resonanceFactor_nonneg p) (by positivity), resonanceFactor_sq hp.le, div_pow,
    Real.sq_sqrt h1.le, Real.sinh_eq]
  have h2 : Real.exp (2 * p) = Real.exp p ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h3 : Real.exp (-(2 * p)) = (Real.exp p ^ 2)⁻¹ := by rw [Real.exp_neg, h2]
  have h4 : Real.exp (-(4 * p)) = (Real.exp p ^ 4)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_natCast_mul]; norm_num
  rw [h2, h3, h4, Real.exp_neg]
  field_simp

/-- `2 e^{-p} ≤ γ(p)` for `p > 0`. -/
theorem two_mul_exp_neg_le_resonanceFactor (hp : 0 < p) :
    2 * Real.exp (-p) ≤ resonanceFactor p := by
  have h : 0 < 1 - Real.exp (-(4 * p)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  rw [resonanceFactor_eq_exp_div hp, le_div_iff₀ (Real.sqrt_pos.2 h)]
  refine mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 ?_)
  linarith [Real.exp_pos (-(4 * p))]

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
  rw [Pi.div_apply, resonanceFactor_eq_exp_div hp]
  field_simp

/-- For real `a` and `p ≥ 0`, `|γ(p) sin (a + ip)|² = 2 (sin² a + sinh² p) / sinh 2p`. -/
theorem sq_norm_resonanceFactor_mul_sin (hp : 0 ≤ p) (a : ℝ) :
    ‖(resonanceFactor p : ℂ) * Complex.sin (a + p * Complex.I)‖ ^ 2 =
      2 * (Real.sin a ^ 2 + Real.sinh p ^ 2) / Real.sinh (2 * p) := by
  rw [norm_mul, mul_pow, Complex.sq_norm_sin, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    resonanceFactor_sq hp, div_mul_eq_mul_div]
  simp

/-- For real `a` and `p`, `tanh p ≤ |γ(p) sin (a + ip)|²`. For `p ≤ 0` the left side is
nonpositive. -/
theorem tanh_le_sq_norm_resonanceFactor_mul_sin (p a : ℝ) :
    Real.tanh p ≤ ‖(resonanceFactor p : ℂ) * Complex.sin (a + p * Complex.I)‖ ^ 2 := by
  rcases le_or_gt p 0 with hp | hp
  · refine le_trans ?_ (sq_nonneg _)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.2 hp) (Real.cosh_pos p).le
  have := Real.sinh_pos_iff.2 hp
  have hc := Real.cosh_pos p
  rw [sq_norm_resonanceFactor_mul_sin hp.le, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul,
    div_le_div_iff₀ hc (by positivity)]
  nlinarith [mul_nonneg hc.le (sq_nonneg (Real.sin a))]

/-- For real `a` and `p ≥ 0`, `|γ(p) sin (a + ip)|² ≤ coth p`, with `coth p` written as
`(tanh p)⁻¹`. -/
theorem sq_norm_resonanceFactor_mul_sin_le (hp : 0 ≤ p) (a : ℝ) :
    ‖(resonanceFactor p : ℂ) * Complex.sin (a + p * Complex.I)‖ ^ 2 ≤ (Real.tanh p)⁻¹ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hs := Real.sinh_pos_iff.2 hp
  have := Real.cosh_pos p
  rw [sq_norm_resonanceFactor_mul_sin hp.le, Real.tanh_eq_sinh_div_cosh, inv_div,
    Real.sinh_two_mul, div_le_div_iff₀ (by positivity) hs]
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 (Real.sin_sq_le_one a)), Real.cosh_sq p]

/-- As `p → ∞`, `|γ(p) sin (a + ip)|²` tends to `1`, uniformly in the real number `a`. -/
theorem tendstoUniformly_sq_norm_resonanceFactor_mul_sin :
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
    linarith [tanh_le_sq_norm_resonanceFactor_mul_sin p a, sq_norm_resonanceFactor_mul_sin_le hp a]

end TauCeti
