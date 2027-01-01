/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Normed.Group.Seminorm

/-!
# One-sided directional derivatives of a seminorm

A seminorm `p` on a real vector space is convex, so along every line `s ↦ x + s • y` it has a
derivative from the right at `0`, whether or not `p` is differentiable at `x`. This file records the
elementary properties of this derivative, written `derivWithin (fun s ↦ p (x + s • y)) (Ioi 0) 0`:
it is at most `p y` in absolute value, and the derivative in the direction `-y` is at least minus
the one in the direction `y`. No topology on the vector space is involved.

The rotation `h ↦ cos h • x + sin h • y` has the same right derivative at `0` as the line, since it
is `cos h • (x + tan h • y)`. If `x` and `y` are independent random vectors with the same centred
Gaussian law, then rotating the pair `(x, y)` preserves its joint law, and
`TauCeti.Probability.Distributions.Gaussian.Norm.Stein` differentiates a seminorm along such
rotations.

For extended-real functions, `TauCeti.dirDeriv` in `TauCeti.Analysis.Convex.DirectionalDerivative`
is the infimum of the difference quotients. The real derivative is used here because it is composed
with the chain rule.

## Main results

* `Seminorm.hasDerivWithinAt_add_smul`: the right derivative along a line exists.
* `Seminorm.abs_derivWithin_add_smul_le`: it is at most `p y` in absolute value.
* `Seminorm.neg_derivWithin_add_smul_neg_le`: the comparison of opposite directions.
* `Seminorm.neg_le_derivWithin_add_smul_mul_sq_add`: a lower bound for the sum of the derivatives in
  opposite directions, weighted with the squares of the seminorm at `a + b` and `a - b`.
* `Seminorm.hasDerivWithinAt_cos_smul_add_sin_smul`: the right derivative along a rotation.
* `Seminorm.abs_map_cos_smul_add_sin_smul_sub_le`: the increment of a seminorm along a rotation.
-/

public section

open Real Set
open scoped Topology

namespace Seminorm

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E)

/-! ### Lines -/

/-- A seminorm has a derivative from the right along every line. -/
theorem hasDerivWithinAt_add_smul (x y : E) :
    HasDerivWithinAt (fun s : ℝ ↦ p (x + s • y))
      (derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0) (Ioi 0) 0 :=
  (p.convexOn.comp_add_smul x y).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

/-- The one-sided derivative of a seminorm in the direction `y` is at most `p y` in absolute
value. -/
theorem abs_derivWithin_add_smul_le (x y : E) :
    |derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0| ≤ p y := by
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (p.hasDerivWithinAt_add_smul x y)).abs ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [slope_def_field, sub_zero, abs_div, abs_of_pos hs, div_le_iff₀ hs, zero_smul, add_zero]
  refine (abs_sub_map_le_sub p _ _).trans_eq ?_
  rw [add_sub_cancel_left, map_smul_eq_mul, Real.norm_of_nonneg hs.le, mul_comm]

/-- The left derivative of a seminorm along a line, which is minus the one-sided derivative in the
opposite direction, is at most the right derivative. -/
theorem neg_derivWithin_add_smul_neg_le (x y : E) :
    -derivWithin (fun s : ℝ ↦ p (x + s • -y)) (Ioi 0) 0 ≤
      derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0 := by
  have h := derivWithin_comp_neg (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0
  simp only [neg_smul, ← smul_neg, neg_Ioi, neg_zero] at h
  rw [h, neg_neg]
  exact (p.convexOn.comp_add_smul x y).leftDeriv_le_rightDeriv_of_mem_interior (by simp)

/-- The one-sided derivatives of a seminorm at `x` in the directions `-y` and `y`, weighted with the
squares of the seminorm at `a + b` and at `a - b`, have a sum of at least `-(4 * p a * p b * p y)`.
For equal weights the sum is nonnegative, and the two weights differ by at most
`4 * p a * p b`. -/
theorem neg_le_derivWithin_add_smul_mul_sq_add (x y a b : E) :
    -(4 * (p a * p b) * p y) ≤
      derivWithin (fun s : ℝ ↦ p (x + s • -y)) (Ioi 0) 0 * p (a + b) ^ 2 +
        derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0 * p (a - b) ^ 2 := by
  have h1 := TauCeti.abs_map_add_sq_sub_map_sub_sq_le p a b
  have h2 := p.neg_derivWithin_add_smul_neg_le x y
  have h4 := p.abs_derivWithin_add_smul_le x y
  have h5 := p.abs_derivWithin_add_smul_le x (-y)
  rw [map_neg_eq_map] at h5
  set D := derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0
  set D' := derivWithin (fun s : ℝ ↦ p (x + s • -y)) (Ioi 0) 0
  have h3 : |D' - D| ≤ 2 * p y := (abs_sub _ _).trans (by linarith)
  have h6 := mul_le_mul h3 h1 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h6
  have h7 := neg_le_of_abs_le h6
  have h8 := mul_nonneg (neg_le_iff_add_nonneg.1 h2)
    (add_nonneg (sq_nonneg (p (a + b))) (sq_nonneg (p (a - b))))
  linarith

/-! ### Rotations -/

/-- The derivative from the right of a seminorm along the rotation `h ↦ cos h • x + sin h • y` is
its one-sided derivative at `x` in the direction `y`. -/
theorem hasDerivWithinAt_cos_smul_add_sin_smul (x y : E) :
    HasDerivWithinAt (fun h : ℝ ↦ p (cos h • x + sin h • y))
      (derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0) (Ici 0) 0 := by
  have htan : HasDerivWithinAt tan 1 (Ico 0 1) 0 := by
    simpa using (hasDerivAt_tan (x := 0) (by simp)).hasDerivWithinAt
  have hmaps : MapsTo tan (Ico 0 1) (Ici 0) := fun h hh ↦
    tan_nonneg_of_nonneg_of_le_pi_div_two hh.1 (by linarith [hh.2, two_le_pi])
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ p (x + s • y))
      (derivWithin (fun s : ℝ ↦ p (x + s • y)) (Ioi 0) 0) (Ici 0) (tan 0) := by
    rw [tan_zero]
    exact (p.hasDerivWithinAt_add_smul x y).Ici_of_Ioi
  have h2 := (hasDerivAt_cos 0).hasDerivWithinAt.mul (h1.comp 0 htan hmaps)
  simp only [sin_zero, neg_zero, zero_mul, cos_zero, mul_one, one_mul, zero_add] at h2
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ (Ico_mem_nhdsGE zero_lt_one)
  refine h2.congr (fun h hh ↦ ?_) (by simp)
  have hc : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [hh.1, pi_pos],
    by linarith [hh.2, two_le_pi]⟩
  have hrot : cos h • x + sin h • y = cos h • (x + tan h • y) := by
    rw [smul_add, smul_smul, mul_comm, tan_mul_cos hc.ne']
  rw [hrot, map_smul_eq_mul, Real.norm_of_nonneg hc.le, Pi.mul_apply, Function.comp_apply]

/-- The increment of a seminorm along a rotation by the angle `h` is at most
`|h| * (p x + p y)`. -/
theorem abs_map_cos_smul_add_sin_smul_sub_le (x y : E) (h : ℝ) :
    |p (cos h • x + sin h • y) - p x| ≤ |h| * (p x + p y) := by
  refine (abs_sub_map_le_sub p _ _).trans ?_
  rw [show cos h • x + sin h • y - x = (cos h - 1) • x + sin h • y by module]
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, mul_add, Real.norm_eq_abs, Real.norm_eq_abs]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (apply_nonneg p x))
    (mul_le_mul_of_nonneg_right abs_sin_le_abs (apply_nonneg p y))
  simpa only [cos_zero, sub_zero] using abs_cos_sub_cos_le h 0

end Seminorm
