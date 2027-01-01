/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Polynomial bounds for the Bernoulli generating function

For every real `z ≠ 0`, the generating function `z / (exp z - 1)` of the Bernoulli numbers lies
strictly between `1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720` and that polynomial plus `z ^ 6 / 30240`.
The upper bound also holds at `z = 0`, where the quotient is Lean's `0 / 0 = 0` rather than the
generating function's value `1`.
The proof multiplies out the denominator and determines the signs of the resulting functions
through successive derivatives for `z > 0`; the negative case follows by reflection.

## Main results

* `TauCeti.div_exp_sub_one_eq_neg_div_exp_neg_sub_one_sub`: the reflection identity.
* `TauCeti.one_sub_div_add_sq_sub_lt_div_exp_sub_one`: the lower bound for `z ≠ 0`.
* `TauCeti.div_exp_sub_one_lt_one_sub_div_add_sq_sub_add`: the upper bound for every real `z`.
-/

public section

namespace TauCeti

-- auxExp2_(k+1) is the derivative of auxExp2_k, and likewise for auxExp3.
-- All functions except the last of each chain vanish at zero. On (0, ∞), auxExp2_5 is
-- negative and auxExp3_7 is positive; propagating these signs backwards gives both bounds.

private noncomputable def auxExp2_0 (z : ℝ) : ℝ :=
  Real.exp z * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720) - (1 + z / 2 + z ^ 2 / 12 - z ^ 4 / 720)

private noncomputable def auxExp2_1 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 2 - z / 3 + z ^ 2 / 12 - z ^ 3 / 180 - z ^ 4 / 720) - (1 / 2 + z / 6
      - z ^ 3 / 180)

private noncomputable def auxExp2_2 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 6 - z / 6 + z ^ 2 / 15 - z ^ 3 / 90 - z ^ 4 / 720) - (1 / 6 - z ^ 2 / 60)

private noncomputable def auxExp2_3 (z : ℝ) : ℝ :=
  Real.exp z * (-z / 30 + z ^ 2 / 30 - z ^ 3 / 60 - z ^ 4 / 720) - (-z / 30)

private noncomputable def auxExp2_4 (z : ℝ) : ℝ :=
  Real.exp z * (-1 / 30 + z / 30 - z ^ 2 / 60 - z ^ 3 / 45 - z ^ 4 / 720) - (-1 / 30)

private noncomputable def auxExp2_5 (z : ℝ) : ℝ :=
  Real.exp z * (-z ^ 2 / 12 - z ^ 3 / 36 - z ^ 4 / 720) - (0)

private theorem hasDerivAt_auxExp2_0 (z : ℝ) :
    HasDerivAt auxExp2_0 (auxExp2_1 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_0 z := by unfold auxExp2_0; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_0 auxExp2_1
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_1 (z : ℝ) :
    HasDerivAt auxExp2_1 (auxExp2_2 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_1 z := by unfold auxExp2_1; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_1 auxExp2_2
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_2 (z : ℝ) :
    HasDerivAt auxExp2_2 (auxExp2_3 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_2 z := by unfold auxExp2_2; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_2 auxExp2_3
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_3 (z : ℝ) :
    HasDerivAt auxExp2_3 (auxExp2_4 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_3 z := by unfold auxExp2_3; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_3 auxExp2_4
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp2_4 (z : ℝ) :
    HasDerivAt auxExp2_4 (auxExp2_5 z) z := by
  have hd : DifferentiableAt ℝ auxExp2_4 z := by unfold auxExp2_4; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp2_4 auxExp2_5
  simp (disch := fun_prop)
  ring

private noncomputable def auxExp3_0 (z : ℝ) : ℝ :=
  Real.exp z * (1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240) - (1 + z / 2 + z ^ 2 / 12
      - z ^ 4 / 720 + z ^ 6 / 30240)

private noncomputable def auxExp3_1 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 2 - z / 3 + z ^ 2 / 12 - z ^ 3 / 180 - z ^ 4 / 720 + z ^ 5 / 5040
      + z ^ 6 / 30240) - (1 / 2 + z / 6 - z ^ 3 / 180 + z ^ 5 / 5040)

private noncomputable def auxExp3_2 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 6 - z / 6 + z ^ 2 / 15 - z ^ 3 / 90 - z ^ 4 / 2520 + z ^ 5 / 2520
      + z ^ 6 / 30240) - (1 / 6 - z ^ 2 / 60 + z ^ 4 / 1008)

private noncomputable def auxExp3_3 (z : ℝ) : ℝ :=
  Real.exp z * (-z / 30 + z ^ 2 / 30 - (4 * z ^ 3) / 315 + z ^ 4 / 630 + z ^ 5 / 1680
      + z ^ 6 / 30240) - (-z / 30 + z ^ 3 / 252)

private noncomputable def auxExp3_4 (z : ℝ) : ℝ :=
  Real.exp z * (-1 / 30 + z / 30 - z ^ 2 / 210 - (2 * z ^ 3) / 315 + (23 * z ^ 4) / 5040
      + z ^ 5 / 1260 + z ^ 6 / 30240) - (-1 / 30 + z ^ 2 / 84)

private noncomputable def auxExp3_5 (z : ℝ) : ℝ :=
  Real.exp z * (z / 42 - z ^ 2 / 42 + z ^ 3 / 84 + (43 * z ^ 4) / 5040 + z ^ 5 / 1008
      + z ^ 6 / 30240) - (z / 42)

private noncomputable def auxExp3_6 (z : ℝ) : ℝ :=
  Real.exp z * (1 / 42 - z / 42 + z ^ 2 / 84 + (29 * z ^ 3) / 630 + (17 * z ^ 4) / 1260
      + z ^ 5 / 840 + z ^ 6 / 30240) - (1 / 42)

private noncomputable def auxExp3_7 (z : ℝ) : ℝ :=
  Real.exp z * ((3 * z ^ 2) / 20 + z ^ 3 / 10 + (7 * z ^ 4) / 360 + z ^ 5 / 720 + z ^ 6 / 30240)
      - (0)

private theorem hasDerivAt_auxExp3_0 (z : ℝ) :
    HasDerivAt auxExp3_0 (auxExp3_1 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_0 z := by unfold auxExp3_0; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_0 auxExp3_1
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_1 (z : ℝ) :
    HasDerivAt auxExp3_1 (auxExp3_2 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_1 z := by unfold auxExp3_1; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_1 auxExp3_2
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_2 (z : ℝ) :
    HasDerivAt auxExp3_2 (auxExp3_3 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_2 z := by unfold auxExp3_2; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_2 auxExp3_3
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_3 (z : ℝ) :
    HasDerivAt auxExp3_3 (auxExp3_4 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_3 z := by unfold auxExp3_3; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_3 auxExp3_4
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_4 (z : ℝ) :
    HasDerivAt auxExp3_4 (auxExp3_5 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_4 z := by unfold auxExp3_4; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_4 auxExp3_5
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_5 (z : ℝ) :
    HasDerivAt auxExp3_5 (auxExp3_6 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_5 z := by unfold auxExp3_5; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_5 auxExp3_6
  simp (disch := fun_prop)
  ring

private theorem hasDerivAt_auxExp3_6 (z : ℝ) :
    HasDerivAt auxExp3_6 (auxExp3_7 z) z := by
  have hd : DifferentiableAt ℝ auxExp3_6 z := by unfold auxExp3_6; fun_prop
  refine hd.hasDerivAt.congr_deriv ?_
  unfold auxExp3_6 auxExp3_7
  simp (disch := fun_prop)
  ring

private theorem pos_of_zero_of_deriv_pos {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (h0 : f 0 = 0) (hf' : ∀ y, 0 < y → 0 < f' y) : ∀ x, 0 < x → 0 < f x := by
  intro x hx
  have h := lt_of_hasDerivAt_pos hx (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => hf y) (fun y hy => hf' y hy.1)
  rwa [h0] at h

private theorem neg_of_zero_of_deriv_neg {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (h0 : f 0 = 0) (hf' : ∀ y, 0 < y → f' y < 0) : ∀ x, 0 < x → f x < 0 := by
  intro x hx
  have h := lt_of_hasDerivAt_neg hx (fun y _ => (hf y).continuousAt.continuousWithinAt)
    (fun y _ => hf y) (fun y hy => hf' y hy.1)
  rwa [h0] at h

/-- Reflection of the Bernoulli generating function. This holds for every real `z`; at `z = 0`
both quotients are `0` by Lean's convention `0 / 0 = 0`. -/
theorem div_exp_sub_one_eq_neg_div_exp_neg_sub_one_sub (z : ℝ) :
    z / (Real.exp z - 1) = (-z) / (Real.exp (-z) - 1) - z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have he1 : Real.exp z - 1 ≠ 0 := sub_ne_zero.2 fun he => hz ((Real.exp_eq_one_iff z).1 he)
  have he2 : Real.exp (-z) - 1 ≠ 0 :=
    sub_ne_zero.2 fun he => hz (neg_eq_zero.1 ((Real.exp_eq_one_iff (-z)).1 he))
  apply (div_eq_iff he1).2
  have hrel : Real.exp z - 1 = -Real.exp z * (Real.exp (-z) - 1) := by
    rw [neg_mul, mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ring
  have hmul : (-z) / (Real.exp (-z) - 1) * (Real.exp z - 1) = z * Real.exp z := by
    rw [hrel]
    field_simp [he2]
  rw [sub_mul, hmul]
  ring

private theorem one_sub_div_add_sq_sub_lt_of_pos {z : ℝ} (hz : 0 < z) :
    1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 < z / (Real.exp z - 1) := by
  have h5 : ∀ t : ℝ, 0 < t → auxExp2_5 t < 0 := by
    intro t ht
    have hp : 0 < Real.exp t * (t ^ 4 / 720 + t ^ 3 / 36 + t ^ 2 / 12) := by positivity
    unfold auxExp2_5
    nlinarith
  have h4 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_4 (by norm_num [auxExp2_4]) h5
  have h3 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_3 (by norm_num [auxExp2_3]) h4
  have h2 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_2 (by norm_num [auxExp2_2]) h3
  have h1 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_1 (by norm_num [auxExp2_1]) h2
  have h0 := neg_of_zero_of_deriv_neg hasDerivAt_auxExp2_0 (by norm_num [auxExp2_0]) h1
  have h := h0 z hz
  unfold auxExp2_0 at h
  rw [lt_div_iff₀ (sub_pos.2 (Real.one_lt_exp_iff.2 hz))]
  nlinarith

private theorem div_exp_sub_one_lt_of_pos {z : ℝ} (hz : 0 < z) :
    z / (Real.exp z - 1) < 1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240 := by
  have k7 : ∀ t : ℝ, 0 < t → 0 < auxExp3_7 t := by
    intro t ht
    unfold auxExp3_7
    rw [sub_zero]
    positivity
  have k6 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_6 (by norm_num [auxExp3_6]) k7
  have k5 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_5 (by norm_num [auxExp3_5]) k6
  have k4 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_4 (by norm_num [auxExp3_4]) k5
  have k3 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_3 (by norm_num [auxExp3_3]) k4
  have k2 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_2 (by norm_num [auxExp3_2]) k3
  have k1 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_1 (by norm_num [auxExp3_1]) k2
  have k0 := pos_of_zero_of_deriv_pos hasDerivAt_auxExp3_0 (by norm_num [auxExp3_0]) k1
  have k := k0 z hz
  unfold auxExp3_0 at k
  rw [div_lt_iff₀ (sub_pos.2 (Real.one_lt_exp_iff.2 hz))]
  nlinarith

/-- For every real `z ≠ 0`, the Bernoulli generating function satisfies
`1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 < z / (exp z - 1)`. -/
theorem one_sub_div_add_sq_sub_lt_div_exp_sub_one {z : ℝ} (hz : z ≠ 0) :
    1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 < z / (Real.exp z - 1) := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have h := one_sub_div_add_sq_sub_lt_of_pos (neg_pos.2 hneg)
    rw [div_exp_sub_one_eq_neg_div_exp_neg_sub_one_sub z]
    nlinarith
  · exact one_sub_div_add_sq_sub_lt_of_pos hpos

/-- For every real `z`, the quotient `z / (exp z - 1)` satisfies
`z / (exp z - 1) < 1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240`. For `z ≠ 0` the quotient
is the Bernoulli generating function. At `z = 0` the quotient is Lean's `0 / 0 = 0` rather than
the generating function's value `1`, which equals the polynomial. -/
theorem div_exp_sub_one_lt_one_sub_div_add_sq_sub_add (z : ℝ) :
    z / (Real.exp z - 1) < 1 - z / 2 + z ^ 2 / 12 - z ^ 4 / 720 + z ^ 6 / 30240 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h := div_exp_sub_one_lt_of_pos (neg_pos.2 hz)
    rw [div_exp_sub_one_eq_neg_div_exp_neg_sub_one_sub z]
    nlinarith
  · norm_num
  · exact div_exp_sub_one_lt_of_pos hz

end TauCeti
