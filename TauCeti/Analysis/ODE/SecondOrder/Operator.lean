/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The second-order boundary value operator

The real scalar operator `TauCeti.bvpOperator ε a b u` is `ε u'' + a u' + b u`.
This file gives its linearity, constant and exponential evaluation rules, its invariance under
local equality of the solution (`Filter.EventuallyEq.bvpOperator_eq`), exponential
change of variable, and the derivative of `u''` for a solution of `ε u'' + a u' + b u = f`
(`TauCeti.hasDerivAt_iteratedDeriv_two_of_bvpOperator_eventuallyEq`), used in comparison
principles and boundary-layer estimates.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

/-- The second-order differential operator `ε u'' + a u' + b u`, evaluated at `x`. -/
noncomputable def bvpOperator (ε : ℝ) (a b : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ε * iteratedDeriv 2 u x + a x * deriv u x + b x * u x

variable {ε : ℝ} {a b u v : ℝ → ℝ} {x : ℝ}

/-- The defining formula of `bvpOperator`. -/
theorem bvpOperator_def (ε : ℝ) (a b u : ℝ → ℝ) (x : ℝ) :
    bvpOperator ε a b u x = ε * iteratedDeriv 2 u x + a x * deriv u x + b x * u x := (rfl)

/-- The value of `bvpOperator` on a function with derivative `u'` near `x`, where `u'` has
derivative `u''` at `x`. -/
theorem bvpOperator_eq_of_hasDerivAt {u' : ℝ → ℝ} {u'' : ℝ}
    (hu : ∀ᶠ y in 𝓝 x, HasDerivAt u (u' y) y) (hu' : HasDerivAt u' u'' x) :
    bvpOperator ε a b u x = ε * u'' + a x * u' x + b x * u x := by
  have h : deriv u =ᶠ[𝓝 x] u' := hu.mono fun y hy ↦ hy.deriv
  rw [bvpOperator_def, iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq, hu'.deriv, h.self_of_nhds]

/-- `bvpOperator` at `x` only depends on the solution near `x`. -/
theorem _root_.Filter.EventuallyEq.bvpOperator_eq (h : u =ᶠ[𝓝 x] v) :
    bvpOperator ε a b u x = bvpOperator ε a b v x := by
  rw [bvpOperator_def, bvpOperator_def, h.iteratedDeriv_eq, h.deriv_eq, h.eq_of_nhds]

/-- **The differentiated equation.** If `ε u'' + a u' + b u = f` near `x` with `ε ≠ 0`, and `a`,
`b`, `f`, `u` and `u'` are differentiable at `x`, then so is `u''`, and its derivative is
`(f' - a' u' - a u'' - b' u - b u') / ε`. -/
theorem hasDerivAt_iteratedDeriv_two_of_bvpOperator_eventuallyEq {f : ℝ → ℝ} (hε : ε ≠ 0)
    (h : bvpOperator ε a b u =ᶠ[𝓝 x] f) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x)
    (hu' : DifferentiableAt ℝ (deriv u) x) :
    HasDerivAt (iteratedDeriv 2 u) ((deriv f x - deriv a x * deriv u x -
      a x * iteratedDeriv 2 u x - deriv b x * u x - b x * deriv u x) / ε) x := by
  have hu₂ : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hu'.hasDerivAt
  have hd := ((hf.hasDerivAt.sub (ha.hasDerivAt.mul hu₂)).sub
    (hb.hasDerivAt.mul hu.hasDerivAt)).div_const ε
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [h] with y hy
  simp only [Pi.sub_apply, Pi.mul_apply, ← hy, bvpOperator_def]
  field_simp
  ring

/-- `bvpOperator` is additive on functions that are `C²` at `x`. -/
theorem bvpOperator_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    bvpOperator ε a b (u + v) x = bvpOperator ε a b u x + bvpOperator ε a b v x := by
  rw [bvpOperator_def, bvpOperator_def, bvpOperator_def, iteratedDeriv_add hu hv,
    deriv_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    Pi.add_apply]
  ring

/-- `bvpOperator` commutes with multiplication by a constant. -/
@[simp]
theorem bvpOperator_const_smul (c : ℝ) (u : ℝ → ℝ) :
    bvpOperator ε a b (c • u) x = c * bvpOperator ε a b u x := by
  rw [bvpOperator_def, bvpOperator_def, iteratedDeriv_const_smul_field, deriv_const_smul_field,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- `bvpOperator` commutes with negation. -/
@[simp]
theorem bvpOperator_neg (u : ℝ → ℝ) :
    bvpOperator ε a b (-u) x = -bvpOperator ε a b u x := by
  rw [← neg_one_smul ℝ u, bvpOperator_const_smul, neg_one_mul]

/-- `bvpOperator` of a difference of functions that are `C²` at `x`. -/
theorem bvpOperator_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    bvpOperator ε a b (u - v) x = bvpOperator ε a b u x - bvpOperator ε a b v x := by
  rw [sub_eq_add_neg, bvpOperator_add (v := -v) hu hv.neg,
    bvpOperator_neg, sub_eq_add_neg]

/-- Constant functions have only the zeroth-order contribution. -/
@[simp]
theorem bvpOperator_const (c : ℝ) :
    bvpOperator ε a b (fun _ ↦ c) x = b x * c := by
  simp [bvpOperator_def, iteratedDeriv_succ]

/-- The operator vanishes on the zero function. -/
@[simp]
theorem bvpOperator_zero : bvpOperator ε a b 0 x = 0 := by
  rw [Pi.zero_def, bvpOperator_const, mul_zero]

/-- The operator sends the constant unit function to its zeroth-order coefficient. -/
@[simp]
theorem bvpOperator_one : bvpOperator ε a b 1 x = b x := by
  rw [Pi.one_def, bvpOperator_const, mul_one]

/-- The operator on an exponential profile, including a constant shift in its exponent. -/
theorem bvpOperator_exp (k d : ℝ) :
    bvpOperator ε a b (fun y ↦ Real.exp (k * y + d)) x =
      (ε * k ^ 2 + a x * k + b x) * Real.exp (k * x + d) := by
  have hd (y : ℝ) : HasDerivAt (fun y ↦ Real.exp (k * y + d))
      (Real.exp (k * y + d) * k) y := by
    simpa using (((hasDerivAt_id y).const_mul k).add_const d).exp
  rw [bvpOperator_eq_of_hasDerivAt (.of_forall hd) ((hd x).mul_const k)]
  ring

/-- **The exponential change of variable.** For `v = e^{k x + d} w`,
`ε v'' + (a - 2 ε k) v' + (ε k² - a k + b) v = e^{k x + d} (ε w'' + a w' + b w)`. -/
theorem bvpOperator_exp_mul (k d : ℝ) {w : ℝ → ℝ} (x : ℝ) (hw : ContDiffAt ℝ 2 w x) :
    bvpOperator ε (fun y ↦ a y - 2 * ε * k) (fun y ↦ ε * k ^ 2 - a y * k + b y)
        (fun y ↦ Real.exp (k * y + d) * w y) x = Real.exp (k * x + d) * bvpOperator ε a b w x := by
  have he : ContDiffAt ℝ 2 (fun y : ℝ ↦ Real.exp (k * y + d)) x := by fun_prop
  have hid (n : ℕ) : iteratedDeriv n (fun y : ℝ ↦ Real.exp (k * y + d)) x =
      k ^ n * Real.exp (k * x + d) := by
    simp only [Real.exp_add, iteratedDeriv_mul_const_field, iteratedDeriv_exp_const_mul]
    ring
  have he' : deriv (fun y : ℝ ↦ Real.exp (k * y + d)) x =
      k * Real.exp (k * x + d) := by
    simpa only [iteratedDeriv_one, pow_one] using hid 1
  rw [bvpOperator_def, bvpOperator_def, iteratedDeriv_two_fun_mul he hw,
    hid 2, deriv_fun_mul (he.differentiableAt (by norm_num))
      (hw.differentiableAt (by norm_num)), he']
  ring

end TauCeti
