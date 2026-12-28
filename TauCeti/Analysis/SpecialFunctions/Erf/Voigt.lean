/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import TauCeti.Algebra.Order.Field.DivOneAddSq
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.SpecialFunctions.Erf.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Complex.OfRealSub

/-!
# The Voigt functions

The Voigt functions are the Gaussian averages of the two parts of `1/(1 − iy)`,

* `U(x, t) = (4πt)^{−1/2} ∫ e^{−(x−y)²/(4t)}/(1 + y²) dy` (DLMF 7.19.1),
* `V(x, t) = (4πt)^{−1/2} ∫ y e^{−(x−y)²/(4t)}/(1 + y²) dy` (DLMF 7.19.2),

for `t > 0`, and the line broadening function is
`H(a, u) = (a/π) ∫ e^{−t²}/((u − t)² + a²) dt` for `a > 0` (DLMF 7.19.4). They describe a spectral
line with both Gaussian (Doppler) and Lorentzian broadening.

Two descriptions carry the theory. On the one hand `U(·, t)` and `V(·, t)` are the convolutions of
`1/(1 + y²)` and `y/(1 + y²)` with the heat kernel at time `t`, which gives the bounds, the limits
as `t → 0⁺` and the total integral. On the other hand the Cauchy integral of the Faddeeva function
`w` gives

`U(x, t) + i V(x, t) = √(π/(4t)) w((x + i)/(2√t))`,

from which the relation with `erfc`, the continuity, the differential relations and the
trigonometric integrals follow.

For `t ≤ 0` the formulas defining `U` and `V` give zero, by the convention `1/0 = 0`. Statements
that remain true with these values carry no hypothesis on `t`.

## Main definitions

* `TauCeti.Real.voigtU`, `TauCeti.Real.voigtV`: the Voigt functions `U` and `V`.
* `TauCeti.Real.voigtH`: the line broadening function `H`.

## Main results

* `TauCeti.voigt_eq_faddeeva`, `TauCeti.voigt_eq_erfc`: `U + iV` through `w` and through `erfc`
  (DLMF 7.19.3).
* `TauCeti.Real.voigtH_eq_voigtU_div`, `TauCeti.Real.voigtH_eq_faddeeva_re`:
  `H(a, u) = U(u/a, 1/(4a²))/(a√π)` (DLMF 7.19.4) and `H(a, u) = Re w(u + ia)`.
* `TauCeti.Real.tendsto_voigtU_nhdsGT_zero`, `TauCeti.Real.tendsto_voigtV_nhdsGT_zero`: the limits
  as `t → 0⁺` (DLMF 7.19.5).
* `TauCeti.Real.voigtU_neg`, `TauCeti.Real.voigtV_neg`: the symmetries (DLMF 7.19.6).
* `TauCeti.Real.voigtU_pos`, `TauCeti.Real.voigtU_le_one`, `TauCeti.Real.abs_voigtV_le`: the
  bounds (DLMF 7.19.7), with the constant `1/2` for `V`.
* `TauCeti.Real.voigtV_eq_add_deriv_voigtU`, `TauCeti.Real.voigtU_eq_sub_deriv_voigtV`: the
  differential relations (DLMF 7.19.8, 7.19.9).
* `TauCeti.Real.voigtU_eq_integral_cos`, `TauCeti.Real.voigtV_eq_integral_sin`: the trigonometric
  integrals (DLMF 7.19.10, 7.19.11).
* `TauCeti.Real.integral_voigtU`, `TauCeti.Real.integral_voigtH`: `∫ U(x, t) dx = π` and
  `∫ H(a, u) du = √π`.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.19](https://dlmf.nist.gov/7.19).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology Convolution

namespace TauCeti

namespace Real

/-! ### Definitions and convergence -/

/-- The Voigt function `U(x, t) = (4πt)^{−1/2} ∫ e^{−(x−y)²/(4t)}/(1 + y²) dy` for `t > 0`
(DLMF 7.19.1). For `t ≤ 0` its value is zero. -/
def voigtU (x t : ℝ) : ℝ :=
  1 / √(4 * π * t) * ∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)

/-- The Voigt function `V(x, t) = (4πt)^{−1/2} ∫ y e^{−(x−y)²/(4t)}/(1 + y²) dy` for `t > 0`
(DLMF 7.19.2). For `t ≤ 0` its value is zero. -/
def voigtV (x t : ℝ) : ℝ :=
  1 / √(4 * π * t) * ∫ y : ℝ, y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)

/-- The line broadening function `H(a, u) = (a/π) ∫ e^{−t²}/((u − t)² + a²) dt` for `a > 0`
(DLMF 7.19.4). -/
def voigtH (a u : ℝ) : ℝ :=
  a / π * ∫ t : ℝ, Real.exp (-t ^ 2) / ((u - t) ^ 2 + a ^ 2)

/-- The defining formula of `U`. -/
theorem voigtU_def (x t : ℝ) : voigtU x t =
    1 / √(4 * π * t) * ∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) := (rfl)

/-- The defining formula of `V`. -/
theorem voigtV_def (x t : ℝ) : voigtV x t =
    1 / √(4 * π * t) * ∫ y : ℝ, y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) := (rfl)

/-- The defining formula of `H`. -/
theorem voigtH_def (a u : ℝ) : voigtH a u =
    a / π * ∫ t : ℝ, Real.exp (-t ^ 2) / ((u - t) ^ 2 + a ^ 2) := (rfl)

/-- `U(x, t) = 0` for `t ≤ 0`, by convention. -/
@[simp]
theorem voigtU_of_nonpos (x : ℝ) {t : ℝ} (ht : t ≤ 0) : voigtU x t = 0 := by
  rw [voigtU_def, Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht),
    div_zero, zero_mul]

/-- `V(x, t) = 0` for `t ≤ 0`, by convention. -/
@[simp]
theorem voigtV_of_nonpos (x : ℝ) {t : ℝ} (ht : t ≤ 0) : voigtV x t = 0 := by
  rw [voigtV_def, Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht),
    div_zero, zero_mul]

/-- `H(0, u) = 0`, by convention. -/
@[simp]
theorem voigtH_zero_left (u : ℝ) : voigtH 0 u = 0 := by simp [voigtH_def]

/-- The translated Gaussian `y ↦ e^{−(x−y)²/(4t)}` is integrable for `t > 0`. -/
private theorem integrable_exp_neg_sub_sq_div (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable fun y : ℝ ↦ Real.exp (-(x - y) ^ 2 / (4 * t)) := by
  refine ((integrable_exp_neg_mul_sq (b := (4 * t)⁻¹) (by positivity)).comp_sub_left x).congr
    (.of_forall fun y ↦ ?_)
  dsimp only
  ring_nf

/-- The integral defining `U(x, t)` converges absolutely for `t > 0`. -/
theorem integrable_voigtU_integrand (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable fun y : ℝ ↦ Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) := by
  refine (integrable_exp_neg_sub_sq_div x ht).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self (Real.exp_pos _).le (by nlinarith [sq_nonneg y])

/-- The integral defining `V(x, t)` converges absolutely for `t > 0`. -/
theorem integrable_voigtV_integrand (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable fun y : ℝ ↦ y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) := by
  refine ((integrable_exp_neg_sub_sq_div x ht).mul_const (1 / 2)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  rw [mul_div_right_comm, mul_comm, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs]
  gcongr
  exact abs_div_one_add_sq_le y

/-- The integral defining `H(a, u)` converges absolutely for `a ≠ 0`. -/
theorem integrable_voigtH_integrand {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    Integrable fun t : ℝ ↦ Real.exp (-t ^ 2) / ((u - t) ^ 2 + a ^ 2) := by
  have hg : Integrable fun t : ℝ ↦ Real.exp (-t ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  refine (hg.div_const (a ^ 2)).mono' (by fun_prop : Measurable _).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)

/-! ### The heat kernel: symmetry, bounds, small-time limits and total integral -/

/-- `U(·, t)` is the heat kernel at time `t` convolved with `1/(1 + y²)`. -/
private theorem voigtU_eq_convolution (x t : ℝ) :
    voigtU x t = (heatKernel t ⋆ fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x := by
  rw [convolution_lsmul_swap, voigtU_def, one_div, ← integral_const_mul]
  congr 1 with y
  rw [heatKernel_real_apply, ← Real.inv_sqrt_eq_rpow, smul_eq_mul]
  ring

/-- `V(·, t)` is the heat kernel at time `t` convolved with `y/(1 + y²)`. -/
private theorem voigtV_eq_convolution (x t : ℝ) :
    voigtV x t = (heatKernel t ⋆ fun y : ℝ ↦ y / (1 + y ^ 2)) x := by
  rw [convolution_lsmul_swap, voigtV_def, one_div, ← integral_const_mul]
  congr 1 with y
  rw [heatKernel_real_apply, ← Real.inv_sqrt_eq_rpow, smul_eq_mul]
  ring

/-- `U(·, t)` is even (DLMF 7.19.6). -/
@[simp]
theorem voigtU_neg (x t : ℝ) : voigtU (-x) t = voigtU x t := by
  rw [voigtU_def, voigtU_def, ← integral_neg_eq_self]
  simp only [neg_sq, sub_neg_eq_add, neg_add_eq_sub, sub_sq_comm]

/-- `V(·, t)` is odd (DLMF 7.19.6). -/
@[simp]
theorem voigtV_neg (x t : ℝ) : voigtV (-x) t = -voigtV x t := by
  rw [voigtV_def, voigtV_def, ← integral_neg_eq_self, ← mul_neg, ← integral_neg]
  simp only [neg_sq, sub_neg_eq_add, neg_add_eq_sub, sub_sq_comm, neg_mul, neg_div]

/-- `V(0, t) = 0`. -/
@[simp]
theorem voigtV_zero_left (t : ℝ) : voigtV 0 t = 0 := by
  have h := voigtV_neg 0 t
  rw [neg_zero] at h
  linarith

/-- `H(a, ·)` is even. -/
@[simp]
theorem voigtH_neg_right (a u : ℝ) : voigtH a (-u) = voigtH a u := by
  rw [voigtH_def, voigtH_def, ← integral_neg_eq_self]
  simp only [neg_sq, sub_neg_eq_add, neg_add_eq_sub, sub_sq_comm]

/-- `U(x, t) > 0` for `t > 0` (DLMF 7.19.7). -/
theorem voigtU_pos (x : ℝ) {t : ℝ} (ht : 0 < t) : 0 < voigtU x t := by
  rw [voigtU_def]
  refine mul_pos (by positivity) ?_
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by positivity)
    (integrable_voigtU_integrand x ht) (fun y ↦ by positivity) (by positivity)

/-- `U(x, t) ≤ 1` (DLMF 7.19.7). -/
theorem voigtU_le_one (x t : ℝ) : voigtU x t ≤ 1 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · rw [voigtU_eq_convolution]
    refine (Real.le_norm_self _).trans
      (norm_heatKernel_convolution_le ht (.of_forall fun y ↦ ?_) x)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])

/-- `|V(x, t)| ≤ 1/2`. This sharpens the bound `|V(x, t)| ≤ 1` of DLMF 7.19.7. -/
theorem abs_voigtV_le (x t : ℝ) : |voigtV x t| ≤ 1 / 2 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · rw [voigtV_eq_convolution, ← Real.norm_eq_abs]
    exact norm_heatKernel_convolution_le ht (.of_forall fun y ↦ abs_div_one_add_sq_le y) x

/-- `U(x, t) → 1/(1 + x²)` as `t → 0⁺` (DLMF 7.19.5). -/
theorem tendsto_voigtU_nhdsGT_zero (x : ℝ) :
    Tendsto (voigtU x) (𝓝[>] 0) (𝓝 (1 / (1 + x ^ 2))) := by
  have hc : Continuous fun y : ℝ ↦ (1 + y ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun y ↦ by positivity
  have h := (tendsto_heatKernel_convolution hc.aestronglyMeasurable (M := 1)
    (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])) hc.continuousAt).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  rw [one_div]
  exact h.congr fun t ↦ (voigtU_eq_convolution x t).symm

/-- `V(x, t) → x/(1 + x²)` as `t → 0⁺` (DLMF 7.19.5). -/
theorem tendsto_voigtV_nhdsGT_zero (x : ℝ) :
    Tendsto (voigtV x) (𝓝[>] 0) (𝓝 (x / (1 + x ^ 2))) := by
  have hc : Continuous fun y : ℝ ↦ y / (1 + y ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by positivity
  have h := (tendsto_heatKernel_convolution hc.aestronglyMeasurable
    (.of_forall fun y ↦ abs_div_one_add_sq_le y) hc.continuousAt).comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  exact h.congr fun t ↦ (voigtV_eq_convolution x t).symm

/-- `U(·, t)` is integrable. -/
theorem integrable_voigtU (t : ℝ) : Integrable fun x ↦ voigtU x t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · simp only [voigtU_eq_convolution]
    exact (integrable_heatKernel ht).integrable_convolution _ integrable_inv_one_add_sq

/-- `∫ U(x, t) dx = π` for `t > 0`. -/
theorem integral_voigtU {t : ℝ} (ht : 0 < t) : ∫ x : ℝ, voigtU x t = π := by
  simp only [voigtU_eq_convolution]
  rw [integral_convolution _ (integrable_heatKernel ht) integrable_inv_one_add_sq,
    integral_heatKernel ht, integral_univ_inv_one_add_sq, ContinuousLinearMap.lsmul_apply,
    one_smul]

/-- **The line broadening function through `U`** (DLMF 7.19.4):
`H(a, u) = U(u/a, 1/(4a²))/(a√π)`. -/
theorem voigtH_eq_voigtU_div (a u : ℝ) :
    voigtH a u = voigtU (u / a) (1 / (4 * a ^ 2)) / (a * √π) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hsqrt : √(4 * π * (1 / (4 * a ^ 2))) = √π / |a| := by
    rw [show 4 * π * (1 / (4 * a ^ 2)) = π / a ^ 2 by field_simp, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_sq_eq_abs]
  -- the substitution `y = s/a`, followed by the reflection `s = u - t`
  have hint : |a| * ∫ y : ℝ, Real.exp (-(u / a - y) ^ 2 / (4 * (1 / (4 * a ^ 2)))) / (1 + y ^ 2) =
      a ^ 2 * ∫ t : ℝ, Real.exp (-t ^ 2) / ((u - t) ^ 2 + a ^ 2) := by
    rw [← smul_eq_mul, ← Measure.integral_comp_div, ← integral_sub_left_eq_self _ _ u,
      ← integral_const_mul]
    congr 1 with t
    have h1 : -(u / a - (u - t) / a) ^ 2 / (4 * (1 / (4 * a ^ 2))) = -t ^ 2 := by
      field_simp
      ring
    rw [h1]
    field_simp
    ring
  have hπ : √π ≠ 0 := by positivity
  rw [voigtH_def, voigtU_def, hsqrt, one_div_div, div_mul_eq_mul_div |a|, hint]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le, mul_comm]

/-- `H(a, ·)` is integrable. -/
theorem integrable_voigtH (a : ℝ) : Integrable (voigtH a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [funext voigtH_zero_left]
  · rw [funext (voigtH_eq_voigtU_div a)]
    exact ((integrable_voigtU _).comp_div ha).div_const _

/-- `∫ H(a, u) du = √π` for `a > 0`. -/
theorem integral_voigtH {a : ℝ} (ha : 0 < a) : ∫ u : ℝ, voigtH a u = √π := by
  simp only [voigtH_eq_voigtU_div, integral_div]
  rw [Measure.integral_comp_div (fun x ↦ voigtU x (1 / (4 * a ^ 2))),
    integral_voigtU (by positivity), abs_of_pos ha, smul_eq_mul, mul_div_mul_left _ _ ha.ne',
    Real.div_sqrt]

end Real

/-! ### The Faddeeva function: closed form, continuity and differential relations -/

/-- The factor `√(π/(4t))` of the closed form vanishes for `t ≤ 0`, as the Voigt functions do. -/
private theorem sqrt_pi_div_four_mul_of_nonpos {t : ℝ} (ht : t ≤ 0) : √(π / (4 * t)) = 0 :=
  Real.sqrt_eq_zero_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (mul_nonpos_of_nonneg_of_nonpos zero_le_four ht))

/-- For `t > 0` the integrals defining `U` and `V` are the parts of one complex integral, with
kernel `(1 + iy)/(1 + y²) = i/(y + i)`. -/
private theorem voigt_eq_integral (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.voigtU x t : ℂ) + I * Real.voigtV x t =
      (1 / √(4 * π * t) : ℝ) * ∫ y : ℝ, cexp (-(x - y) ^ 2 / (4 * t)) * (I / (y + I)) := by
  have hU : Integrable fun y : ℝ ↦
      ((Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) : ℝ) : ℂ) :=
    (Real.integrable_voigtU_integrand x ht).ofReal
  have hV : Integrable fun y : ℝ ↦
      ((y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) : ℝ) : ℂ) :=
    (Real.integrable_voigtV_integrand x ht).ofReal
  rw [Real.voigtU_def, Real.voigtV_def, ofReal_mul, ofReal_mul, ← integral_complex_ofReal,
    ← integral_complex_ofReal, mul_left_comm I, ← mul_add, ← integral_const_mul,
    ← integral_add hU (hV.const_mul I)]
  congr 2 with y
  have hyI : (y : ℂ) + I ≠ 0 := fun h ↦ by simpa using congrArg im h
  have hy1 : (1 : ℂ) + y ^ 2 ≠ 0 := _root_.Complex.one_add_ofReal_sq_ne_zero y
  push_cast
  field_simp
  linear_combination (y : ℂ) * I_sq

/-- The substitution `y = x − 2√t s` turns the integral of `voigt_eq_integral` into the Cauchy
integral DLMF 7.7.2 of the Faddeeva function at `(x + i)/(2√t)`. -/
private theorem integral_cexp_mul_I_div_add_I (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ y : ℝ, cexp (-(x - y) ^ 2 / (4 * t)) * (I / (y + I)) =
      π * faddeeva ((x + I) / (2 * √t)) := by
  have hr : 0 < 2 * √t := by positivity
  have hrc : (2 * √t : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrsq : (√t : ℂ) ^ 2 = t := Complex.sq_ofReal_sqrt ht.le
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  set ζ : ℂ := (x + I) / (2 * √t) with hζ
  have hζr : 2 * √t * ζ = x + I := mul_div_cancel₀ _ hrc
  have hζim : 0 < ζ.im := by
    rw [hζ, ← ofReal_ofNat, ← ofReal_mul, div_ofReal_im]
    simpa using hr
  set G : ℝ → ℂ := fun y ↦ cexp (-(x - y) ^ 2 / (4 * t)) * (I / (y + I)) with hG
  have hpt (s : ℝ) : G (x - 2 * √t * s) = -I / (2 * √t) * (cexp (-(s : ℂ) ^ 2) / (s - ζ)) := by
    have h1 := ofReal_sub_ne_zero_of_im_ne_zero hζim.ne' s
    have h2 : (x : ℂ) - 2 * √t * s + I = -(2 * √t) * (s - ζ) := by linear_combination -hζr
    have h3 : -((x : ℂ) - (x - 2 * √t * s)) ^ 2 / (4 * t) = -(s : ℂ) ^ 2 := by
      rw [sub_sub_cancel, mul_pow, mul_pow, hrsq]
      field_simp
      ring
    simp only [hG]
    push_cast
    rw [h2, h3]
    field_simp
  have hscale := Measure.integral_comp_mul_left (fun s ↦ G (x - s)) (2 * √t)
  rw [integral_sub_left_eq_self G volume x, abs_of_pos (inv_pos.2 hr), real_smul,
    ofReal_inv, eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hrc)] at hscale
  rw [← hscale, faddeeva_eq_integral hζim]
  simp only [hpt, integral_const_mul]
  push_cast
  have := I_ne_zero
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  linear_combination (-∫ s : ℝ, cexp (-(s : ℂ) ^ 2) / (s - ζ)) * I_sq

/-- **The Voigt functions through the Faddeeva function**:
`U(x, t) + i V(x, t) = √(π/(4t)) w((x + i)/(2√t))`. -/
theorem voigt_eq_faddeeva (x t : ℝ) :
    (Real.voigtU x t : ℂ) + I * Real.voigtV x t =
      (√(π / (4 * t)) : ℂ) * faddeeva ((x + I) / (2 * √t)) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht, sqrt_pi_div_four_mul_of_nonpos ht]
  have hconst : 1 / √(4 * π * t) * π = √(π / (4 * t)) := by
    rw [Real.sqrt_div Real.pi_pos.le, show 4 * π * t = π * (4 * t) by ring,
      Real.sqrt_mul Real.pi_pos.le, one_div_mul_eq_div, div_mul_eq_div_div, Real.div_sqrt]
  rw [voigt_eq_integral x ht, integral_cexp_mul_I_div_add_I x ht, ← mul_assoc, ← ofReal_mul,
    hconst]

/-- **The Voigt functions through the complementary error function** (DLMF 7.19.3):
`U(x, t) + i V(x, t) = √(π/(4t)) e^{z²} erfc z` with `z = (1 − ix)/(2√t)`. -/
theorem voigt_eq_erfc (x t : ℝ) :
    (Real.voigtU x t : ℂ) + I * Real.voigtV x t =
      (√(π / (4 * t)) : ℂ) * cexp (((1 - I * x) / (2 * √t)) ^ 2) *
        Complex.erfc ((1 - I * x) / (2 * √t)) := by
  have h : ((x : ℂ) + I) / (2 * √t) = I * ((1 - I * x) / (2 * √t)) := by
    linear_combination ((x : ℂ) / (2 * √t)) * I_sq
  rw [voigt_eq_faddeeva, h, faddeeva_I_mul, mul_assoc]

namespace Real

/-- `U` as the real part of the closed form. -/
private theorem voigtU_eq_re (x t : ℝ) :
    voigtU x t = ((√(π / (4 * t)) : ℂ) * faddeeva ((x + I) / (2 * √t))).re := by
  simp [← voigt_eq_faddeeva]

/-- `V` as the imaginary part of the closed form. -/
private theorem voigtV_eq_im (x t : ℝ) :
    voigtV x t = ((√(π / (4 * t)) : ℂ) * faddeeva ((x + I) / (2 * √t))).im := by
  simp [← voigt_eq_faddeeva]

/-- `U(0, t) = √(π/(4t)) e^{1/(4t)} erfc(1/(2√t))`. -/
theorem voigtU_zero_left (t : ℝ) :
    voigtU 0 t = √(π / (4 * t)) * Real.exp (1 / (4 * t)) * erfc (1 / (2 * √t)) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht, sqrt_pi_div_four_mul_of_nonpos ht]
  have h : ((0 : ℝ) + I) / (2 * √t) = I * (1 / (2 * √t) : ℝ) := by
    push_cast
    ring
  have hsq : (1 / (2 * √t)) ^ 2 = 1 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    norm_num
  rw [voigtU_eq_re, h, faddeeva_I_mul_ofReal, hsq, ← ofReal_mul, ← ofReal_mul, ofReal_re,
    mul_assoc]

/-- The closed form of the Voigt functions is continuous in `(x, t)` for `t > 0`. -/
private theorem continuousOn_voigt_closedForm :
    ContinuousOn (fun p : ℝ × ℝ ↦
      (√(π / (4 * p.2)) : ℂ) * faddeeva ((p.1 + I) / (2 * √p.2))) (univ ×ˢ Ioi 0) := by
  have hw := differentiable_faddeeva.continuous
  intro p hp
  have hp2 : 0 < p.2 := hp.2
  have h1 : 4 * p.2 ≠ 0 := by positivity
  have h2 : (2 * √p.2 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * √p.2 ≠ 0)
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

/-- `U` is continuous in `(x, t)` on `ℝ × (0, ∞)`. -/
theorem continuousOn_voigtU :
    ContinuousOn (fun p : ℝ × ℝ ↦ voigtU p.1 p.2) (univ ×ˢ Ioi 0) := by
  simp only [voigtU_eq_re]
  exact continuous_re.comp_continuousOn continuousOn_voigt_closedForm

/-- `V` is continuous in `(x, t)` on `ℝ × (0, ∞)`. -/
theorem continuousOn_voigtV :
    ContinuousOn (fun p : ℝ × ℝ ↦ voigtV p.1 p.2) (univ ×ˢ Ioi 0) := by
  simp only [voigtV_eq_im]
  exact continuous_im.comp_continuousOn continuousOn_voigt_closedForm

/-- The derivative in `x` of `U + iV` is `(i − (x + i)(U + iV))/(2t)`, for `t > 0`. -/
private theorem hasDerivAt_voigt_closedForm (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (√(π / (4 * t)) : ℂ) * faddeeva ((x + I) / (2 * √t)))
      ((I - (x + I) * (voigtU x t + I * voigtV x t)) / (2 * t)) x := by
  have hr : (√t : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero ht
  have hπ : (√π : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero Real.pi_pos
  have hrsq : (√t : ℂ) ^ 2 = t := Complex.sq_ofReal_sqrt ht.le
  have hc : (√(π / (4 * t)) : ℂ) = √π / (2 * √t) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_four,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    push_cast
    rfl
  have h := ((hasDerivAt_faddeeva ((x + I) / (2 * √t))).comp (x : ℂ)
    (((hasDerivAt_id (x : ℂ)).add_const I).div_const (2 * (√t : ℂ)))).const_mul
    (√(π / (4 * t)) : ℂ)
  refine h.comp_ofReal.congr_deriv ?_
  rw [voigt_eq_faddeeva, hc, ← hrsq]
  field_simp
  ring

/-- `∂U/∂x = (V − xU)/(2t)`. -/
theorem hasDerivAt_voigtU (x t : ℝ) :
    HasDerivAt (fun x ↦ voigtU x t) ((voigtV x t - x * voigtU x t) / (2 * t)) x := by
  rcases le_or_gt t 0 with ht | ht
  · simpa [ht] using hasDerivAt_const x (0 : ℝ)
  simp only [voigtU_eq_re _ t]
  refine (reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_voigt_closedForm x ht)).congr_deriv ?_
  rw [← voigtU_eq_re, reCLM_apply, ← ofReal_ofNat, ← ofReal_mul, div_ofReal_re]
  simp

/-- `∂V/∂x = (1 − U − xV)/(2t)` for `t ≥ 0`. -/
theorem hasDerivAt_voigtV (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x ↦ voigtV x t) ((1 - voigtU x t - x * voigtV x t) / (2 * t)) x := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hasDerivAt_const x (0 : ℝ)
  simp only [voigtV_eq_im _ t]
  refine (imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_voigt_closedForm x ht)).congr_deriv ?_
  rw [← voigtV_eq_im, imCLM_apply, ← ofReal_ofNat, ← ofReal_mul, div_ofReal_im]
  simp
  ring

/-- `V = xU + 2t ∂U/∂x` (DLMF 7.19.8). -/
theorem voigtV_eq_add_deriv_voigtU (x t : ℝ) :
    voigtV x t = x * voigtU x t + 2 * t * deriv (fun x ↦ voigtU x t) x := by
  rw [(hasDerivAt_voigtU x t).deriv]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · field_simp
    ring

/-- `U = 1 − xV − 2t ∂V/∂x` for `t > 0` (DLMF 7.19.9). -/
theorem voigtU_eq_sub_deriv_voigtV (x : ℝ) {t : ℝ} (ht : 0 < t) :
    voigtU x t = 1 - x * voigtV x t - 2 * t * deriv (fun x ↦ voigtV x t) x := by
  rw [(hasDerivAt_voigtV x ht.le).deriv]
  field_simp
  ring

/-! ### The line broadening function and the trigonometric integrals -/

/-- The closed form at the arguments of DLMF 7.19.4 and 7.19.10–7.19.11. -/
private theorem voigt_div_eq_faddeeva {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    (voigtU (u / a) (1 / (4 * a ^ 2)) : ℂ) + I * voigtV (u / a) (1 / (4 * a ^ 2)) =
      a * √π * faddeeva (u + I * a) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have h1 : √(π / (4 * (1 / (4 * a ^ 2)))) = a * √π := by
    rw [show π / (4 * (1 / (4 * a ^ 2))) = a ^ 2 * π by field_simp, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have h2 : 2 * √(1 / (4 * a ^ 2)) = a⁻¹ := by
    rw [show 1 / (4 * a ^ 2) = ((2 * a)⁻¹) ^ 2 by field_simp; norm_num,
      Real.sqrt_sq (by positivity), mul_inv, mul_inv_cancel_left₀ two_ne_zero]
  have h3 : (2 * √(1 / (4 * a ^ 2)) : ℂ) = (a : ℂ)⁻¹ := by exact_mod_cast congrArg ofReal h2
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [voigt_eq_faddeeva, h1, h3, ofReal_mul]
  congr 2
  push_cast
  field_simp

/-- `H(a, u) = Re w(u + ia)` for `a > 0`. -/
theorem voigtH_eq_faddeeva_re {a : ℝ} (ha : 0 < a) (u : ℝ) :
    voigtH a u = (faddeeva (u + I * a)).re := by
  have h := congrArg re (voigt_div_eq_faddeeva ha.le u)
  rw [← ofReal_mul, re_ofReal_mul] at h
  rw [voigtH_eq_voigtU_div, div_eq_iff (by positivity), mul_comm (re _), ← h]
  simp

/-- `H` is continuous in `(a, u)` on `(0, ∞) × ℝ`. -/
theorem continuousOn_voigtH :
    ContinuousOn (fun p : ℝ × ℝ ↦ voigtH p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hw := differentiable_faddeeva.continuous
  exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (faddeeva (p.2 + I * p.1)).re).continuousOn.congr
    fun p hp ↦ voigtH_eq_faddeeva_re hp.1 p.2

/-- `H(a, 0) = e^{a²} erfc a` for `a > 0`. -/
theorem voigtH_zero_right {a : ℝ} (ha : 0 < a) :
    voigtH a 0 = Real.exp (a ^ 2) * erfc a := by
  rw [voigtH_eq_faddeeva_re ha, ofReal_zero, zero_add, faddeeva_I_mul_ofReal, ← ofReal_mul,
    ofReal_re]

/-- `H(a, u) → e^{−u²}` as `a → 0⁺`: without Lorentzian broadening the line is Gaussian. -/
theorem tendsto_voigtH_nhdsGT_zero (u : ℝ) :
    Tendsto (fun a ↦ voigtH a u) (𝓝[>] 0) (𝓝 (Real.exp (-u ^ 2))) := by
  have hw := differentiable_faddeeva.continuous
  have h := (by fun_prop : Continuous fun a : ℝ ↦ (faddeeva (u + I * a)).re).tendsto 0
  simp only [ofReal_zero, mul_zero, add_zero, faddeeva_ofReal_re] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (voigtH_eq_faddeeva_re ha u).symm

/-- The integrand `e^{−at − t²/4} e^{iut}` common to DLMF 7.19.10 and 7.19.11 is integrable. -/
private theorem integrable_cexp_neg_sq_div_four_add_mul (z : ℂ) :
    Integrable fun s : ℝ ↦ cexp (-(s : ℂ) ^ 2 / 4 + I * z * s) := by
  refine (integrable_cexp_quadratic' (b := -(1 / 4)) (by norm_num) (I * z) 0).congr
    (.of_forall fun s ↦ ?_)
  dsimp only
  ring_nf

/-- The real and imaginary parts of the integrand common to DLMF 7.19.10 and 7.19.11. -/
private theorem cexp_neg_sq_div_four_add_mul_eq (a u s : ℝ) :
    cexp (-(s : ℂ) ^ 2 / 4 + I * (u + I * a) * s) =
      (Real.exp (-a * s - s ^ 2 / 4) * Real.cos (u * s) : ℝ) +
        (Real.exp (-a * s - s ^ 2 / 4) * Real.sin (u * s) : ℝ) * I := by
  have h : -(s : ℂ) ^ 2 / 4 + I * (u + I * a) * s =
      ((-a * s - s ^ 2 / 4 : ℝ) : ℂ) + ((u * s : ℝ) : ℂ) * I := by
    push_cast
    linear_combination ((a : ℂ) * s) * I_sq
  rw [h, Complex.exp_add, exp_mul_I]
  push_cast
  ring

/-- `U + iV` at the arguments of DLMF 7.19.10–7.19.11 as one half-line integral. -/
private theorem voigt_div_eq_integral {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    (voigtU (u / a) (1 / (4 * a ^ 2)) : ℂ) + I * voigtV (u / a) (1 / (4 * a ^ 2)) =
      a * ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) ^ 2 / 4 + I * (u + I * a) * s) := by
  rw [voigt_div_eq_faddeeva ha, integral_Ioi_cexp_neg_sq_div_four_add_mul_eq_faddeeva, mul_assoc]

/-- `U(u/a, 1/(4a²)) = a ∫₀^∞ e^{−at − t²/4} cos(ut) dt` (DLMF 7.19.10). -/
theorem voigtU_eq_integral_cos {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    voigtU (u / a) (1 / (4 * a ^ 2)) =
      a * ∫ t in Ioi (0 : ℝ), Real.exp (-a * t - t ^ 2 / 4) * Real.cos (u * t) := by
  have h := congrArg re (voigt_div_eq_integral ha u)
  rw [re_ofReal_mul, ← reCLM_apply (∫ s in Ioi (0 : ℝ), _), ← reCLM.integral_comp_comm
    (integrable_cexp_neg_sq_div_four_add_mul _).integrableOn] at h
  simp only [cexp_neg_sq_div_four_add_mul_eq, reCLM_apply, add_re, re_ofReal_mul, ofReal_re,
    I_re] at h
  simpa using h

/-- `V(u/a, 1/(4a²)) = a ∫₀^∞ e^{−at − t²/4} sin(ut) dt` (DLMF 7.19.11). -/
theorem voigtV_eq_integral_sin {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    voigtV (u / a) (1 / (4 * a ^ 2)) =
      a * ∫ t in Ioi (0 : ℝ), Real.exp (-a * t - t ^ 2 / 4) * Real.sin (u * t) := by
  have h := congrArg im (voigt_div_eq_integral ha u)
  rw [im_ofReal_mul, ← imCLM_apply (∫ s in Ioi (0 : ℝ), _), ← imCLM.integral_comp_comm
    (integrable_cexp_neg_sq_div_four_add_mul _).integrableOn] at h
  simp only [cexp_neg_sq_div_four_add_mul_eq, imCLM_apply, add_im, im_ofReal_mul, ofReal_im,
    I_im] at h
  simpa using h

end Real

end TauCeti
