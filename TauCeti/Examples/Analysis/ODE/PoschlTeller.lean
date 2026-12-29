/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.ODE.Jost.Solution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# The Jost solutions of the Pöschl–Teller potential

For the potential `q(x) = -2 / cosh² x` and `Im k ≥ 0` the Jost solutions of `-f'' + q f = k² f` are

  `f₊(x, k) = e^{ikx} (k + i tanh x) / (k + i)` and
  `f₋(x, k) = e^{-ikx} (k - i tanh x) / (k + i)`.

At `k = i` both equal `1 / (2 cosh x)`, a square-integrable solution: `-1` is an eigenvalue of the
Schrödinger operator. The computation checks the signs and the normalization of
`TauCeti.jostPlus` and `TauCeti.jostMinus`.

## Main results

* `TauCeti.Examples.PoschlTeller.isJostVolterra`,
  `TauCeti.Examples.PoschlTeller.isJostVolterraLeft`: the Volterra equations at `+∞` and at `-∞` for
  `(k + i tanh x) / (k + i)` and `(k - i tanh x) / (k + i)`.
* `TauCeti.Examples.PoschlTeller.modifiedJostPlus_eq`,
  `TauCeti.Examples.PoschlTeller.modifiedJostMinus_eq`: these functions are `m₊` and `m₋`.
* `TauCeti.Examples.PoschlTeller.jostPlus_eq`, `TauCeti.Examples.PoschlTeller.jostMinus_eq`: the
  formulas for the Jost solutions.
* `TauCeti.Examples.PoschlTeller.jostPlus_I`, `TauCeti.Examples.PoschlTeller.jostMinus_I`: at
  `k = i` both Jost solutions are `1 / (2 cosh x)`.

## References

* G. Pöschl and E. Teller, *Bemerkungen zur Quantenmechanik des anharmonischen Oszillators*,
  Z. Phys. 83 (1933), 143–151.
* P. Deift and E. Trubowitz, *Inverse scattering on the line*, Comm. Pure Appl. Math. 32 (1979),
  121–251, §2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Examples.PoschlTeller

variable {k : ℂ}

/-- The Pöschl–Teller potential `-2 / cosh² x`. -/
noncomputable def potential (x : ℝ) : ℂ := ((-2 / Real.cosh x ^ 2 : ℝ) : ℂ)

/-- Unfolding lemma for `potential`. -/
theorem potential_def (x : ℝ) : potential x = ((-2 / Real.cosh x ^ 2 : ℝ) : ℂ) := (rfl)

/-- The potential is even. -/
@[simp]
theorem potential_neg (x : ℝ) : potential (-x) = potential x := by simp [potential_def]

/-- Exponential decay of `1 / cosh²`, with room for a linear weight. -/
private theorem one_add_abs_mul_inv_cosh_sq_le (x : ℝ) :
    (1 + |x|) * (1 / Real.cosh x ^ 2) ≤ 4 * Real.exp (-|x|) := by
  calc (1 + |x|) * (1 / Real.cosh x ^ 2) ≤ Real.exp |x| * (4 * Real.exp (-(2 * |x|))) := by
        gcongr
        · exact add_comm |x| 1 ▸ Real.add_one_le_exp |x|
        · exact Real.one_sub_tanh_sq x ▸ Real.one_sub_tanh_sq_le x
    _ = 4 * Real.exp (-|x|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- The norm of the potential. -/
private theorem norm_potential (x : ℝ) : ‖potential x‖ = 2 * (1 / Real.cosh x ^ 2) := by
  rw [potential_def, Complex.norm_real, norm_div, norm_neg, Real.norm_ofNat,
    Real.norm_of_nonneg (by positivity)]
  ring

private theorem continuous_potential : Continuous potential :=
  Complex.continuous_ofReal.comp <| continuous_const.div (by fun_prop) fun x ↦ by positivity

/-- The Pöschl–Teller potential has finite first moment. -/
theorem integrable_moment_potential : Integrable fun x ↦ (1 + |x|) • potential x := by
  have he : Integrable fun x : ℝ ↦ 8 * Real.exp (-|x|) := by
    simpa using (integrable_exp_neg_mul_abs one_pos).const_mul 8
  refine he.mono' ((by fun_prop : Continuous fun x : ℝ ↦ 1 + |x|).smul
    continuous_potential).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, norm_potential, Real.norm_of_nonneg (by positivity)]
  linarith [one_add_abs_mul_inv_cosh_sq_le x]

/-- The function `(k + i tanh x) / (k + i)` is bounded. -/
private theorem norm_add_I_mul_tanh_div_le (k : ℂ) (x : ℝ) :
    ‖(k + Complex.I * Real.tanh x) / (k + Complex.I)‖ ≤ (‖k‖ + 1) / ‖k + Complex.I‖ := by
  rw [norm_div]
  gcongr
  refine (norm_add_le _ _).trans ?_
  gcongr
  rw [norm_mul, Complex.norm_I, one_mul]
  exact (Complex.norm_ofReal_tanh_lt_one x).le

/-- The integral in the Volterra equation converges. -/
private theorem integrableOn_kernel (hk : 0 ≤ k.im) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ jostKernel k (y - x) * potential y *
      ((k + Complex.I * Real.tanh y) / (k + Complex.I))) (Ioi x) := by
  have hD : Continuous fun y ↦ jostKernel k (y - x) := by fun_prop
  have hm : Continuous fun y : ℝ ↦ (k + Complex.I * Real.tanh y) / (k + Complex.I) := by fun_prop
  refine ((integrable_moment_potential.norm.const_mul (1 + |x|)).mul_const
    ((‖k‖ + 1) / ‖k + Complex.I‖)).integrableOn.mono'
      ((hD.mul continuous_potential).mul hm).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : x < y) ↦ ?_)
  rw [norm_mul, norm_mul, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  gcongr
  · exact norm_jostKernel_sub_le hk le_rfl hy.le
  · exact norm_add_I_mul_tanh_div_le k y

/-- For `Im k ≥ 0` the function `(k + i tanh x) / (k + i)` solves the Volterra equation of the Jost
solution at `+∞` for the Pöschl–Teller potential. -/
theorem isJostVolterra (hk : 0 ≤ k.im) :
    IsJostVolterra potential k fun x ↦ (k + Complex.I * Real.tanh x) / (k + Complex.I) := by
  have hkI := add_I_ne_zero_of_im_nonneg hk
  refine isJostVolterra_of_hasDerivAt
    (m' := fun x ↦ Complex.I * ((1 / Real.cosh x ^ 2 : ℝ) : ℂ) / (k + Complex.I))
    (fun x ↦ (((Real.hasDerivAt_tanh x).ofReal_comp.const_mul Complex.I).const_add k).div_const _)
    (fun x ↦ ?_) (integrableOn_kernel hk) ?_ fun x ↦ ?_
  · have h : HasDerivAt (fun x : ℝ ↦ ((1 / Real.cosh x ^ 2 : ℝ) : ℂ))
        (-2 * ((Real.cosh x : ℂ) ^ 2)⁻¹ * Real.tanh x) x := by
      simpa using Complex.hasDerivAt_inv_ofReal_cosh_sq x
    refine ((h.const_mul Complex.I).div_const _).congr_deriv ?_
    rw [potential_def]
    have hc := Complex.cosh_ofReal_ne_zero x
    push_cast
    field_simp
    linear_combination k * Complex.I_sq
  · have h := (((Complex.continuous_ofReal.tendsto 1).comp Real.tendsto_tanh_atTop).const_mul
      Complex.I).const_add k |>.div_const (k + Complex.I)
    simpa [hkI] using h
  · have h : Tendsto (fun y : ℝ ↦ (1 + |x|) * (4 * Real.exp (-y)) * ‖k + Complex.I‖⁻¹) atTop
        (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 4).const_mul
        (1 + |x|)).mul_const ‖k + Complex.I‖⁻¹
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop (max x 0)] with y hy
    have hy₀ : 0 ≤ y := (le_max_right _ _).trans hy
    have hb := one_add_abs_mul_inv_cosh_sq_le y
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_eq_mul_inv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_of_nonneg hy₀] at hb
    calc ‖jostKernel k (y - x)‖ * (1 / Real.cosh y ^ 2)
        ≤ (1 + |x|) * (1 + |y|) * (1 / Real.cosh y ^ 2) := by
          gcongr
          exact norm_jostKernel_sub_le hk le_rfl ((le_max_left _ _).trans hy)
      _ ≤ (1 + |x|) * (4 * Real.exp (-y)) := by
          rw [mul_assoc, abs_of_nonneg hy₀]
          gcongr

/-- For `Im k ≥ 0` the function `(k - i tanh x) / (k + i)` solves the Volterra equation of the Jost
solution at `-∞` for the Pöschl–Teller potential. -/
theorem isJostVolterraLeft (hk : 0 ≤ k.im) :
    IsJostVolterraLeft potential k fun x ↦ (k - Complex.I * Real.tanh x) / (k + Complex.I) := by
  simpa [isJostVolterraLeft_iff_comp_neg] using isJostVolterra hk

/-- For `Im k ≥ 0` the function `m₊` of the Pöschl–Teller potential is
`(k + i tanh x) / (k + i)`. -/
theorem modifiedJostPlus_eq (hk : 0 ≤ k.im) (x : ℝ) :
    modifiedJostPlus potential k x = (k + Complex.I * Real.tanh x) / (k + Complex.I) :=
  (congrFun ((isJostVolterra hk).eq_modifiedJostPlus hk
    (fun _ ↦ integrable_moment_potential.integrableOn) fun _ ↦
      ⟨_, by rintro _ ⟨y, -, rfl⟩; exact norm_add_I_mul_tanh_div_le k y⟩) x).symm

/-- For `Im k ≥ 0` the function `m₋` of the Pöschl–Teller potential is
`(k - i tanh x) / (k + i)`. -/
theorem modifiedJostMinus_eq (hk : 0 ≤ k.im) (x : ℝ) :
    modifiedJostMinus potential k x = (k - Complex.I * Real.tanh x) / (k + Complex.I) := by
  simp [modifiedJostMinus_apply, modifiedJostPlus_eq hk, sub_eq_add_neg]

/-- For `Im k ≥ 0` the Jost solution is `f₊(x, k) = e^{ikx} (k + i tanh x) / (k + i)`. -/
theorem jostPlus_eq (hk : 0 ≤ k.im) (x : ℝ) :
    jostPlus potential k x =
      Complex.exp (Complex.I * k * x) * ((k + Complex.I * Real.tanh x) / (k + Complex.I)) := by
  rw [jostPlus_apply, modifiedJostPlus_eq hk]

/-- For `Im k ≥ 0` the Jost solution is `f₋(x, k) = e^{-ikx} (k - i tanh x) / (k + i)`. -/
theorem jostMinus_eq (hk : 0 ≤ k.im) (x : ℝ) :
    jostMinus potential k x =
      Complex.exp (-(Complex.I * k * x)) * ((k - Complex.I * Real.tanh x) / (k + Complex.I)) := by
  rw [jostMinus_apply, modifiedJostMinus_eq hk]

/-- At `k = i` the Jost solution `f₊` is `1 / (2 cosh x)`. -/
theorem jostPlus_I (x : ℝ) :
    jostPlus potential Complex.I x = ((1 / (2 * Real.cosh x) : ℝ) : ℂ) := by
  have hr : Real.exp (-x) * ((1 + Real.tanh x) / 2) = 1 / (2 * Real.cosh x) := by
    rw [Real.one_add_tanh, div_div, ← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_comm (Real.cosh x)]
  rw [jostPlus_eq (by simp), ← hr]
  have he : Complex.I * Complex.I * x = ((-x : ℝ) : ℂ) := by simp
  rw [he]
  push_cast
  field_simp
  ring

/-- At `k = i` the Jost solution `f₋` is `1 / (2 cosh x)`, the same function as `f₊`. -/
theorem jostMinus_I (x : ℝ) :
    jostMinus potential Complex.I x = ((1 / (2 * Real.cosh x) : ℝ) : ℂ) := by
  simp only [jostMinus_eq_jostPlus_neg, potential_neg, jostPlus_I, Real.cosh_neg]

end TauCeti.Examples.PoschlTeller
