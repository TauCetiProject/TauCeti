/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.CylindricalEnds
import TauCeti.Analysis.Complex.HorizontalStrip
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.SpecialFunctions.Log.DivLeIff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Logarithmic coordinates on the cylindrical ends of the thrice-punctured sphere

Each end lift `cylindricalEndLift q` of the thrice-punctured sphere is a scaled exponential
`z ↦ c_q + b_q exp (-2πz)` (`Puncture.cylindricalEndLift_eq`), with `(c_q, b_q)` equal to
`(0, 1/2)`, `(1, -1/2)` and `(0, 2)` at `0`, `1` and `∞`. A logarithm inverts it: the end
coordinate `ζ_q(w) = -log ((w - c_q) / b_q) / (2π)` satisfies `cylindricalEndLift q (ζ_q w) = w`
for `w ≠ c_q` (`Puncture.cylindricalEndLift_endCoord`), and recovers a cylinder point `z` up to
an integer multiple of `i` (`Puncture.exists_endCoord_cylindricalEndLift`), so the end lift is
injective on every strip `t₀ ≤ Im z < t₀ + 1` (`Puncture.injOn_cylindricalEndLift`, an instance
of `TauCeti.Complex.injOn_of_exists_eq_add_intCast_mul_I`). Its real part is the longitudinal
coordinate `s`, a smooth function away from `c_q` (`Puncture.contDiffAt_re_endCoord`), whose
signed version `±s` is continuous on the thrice-punctured sphere
(`Puncture.continuous_endSign_mul_re_endCoord`), with differential
`v ↦ Re (v / (-2π (w - c_q)))` (`Puncture.hasFDerivAt_re_endCoord`). Its imaginary part is the
angular coordinate `t`, with values in `[-1/2, 1/2)` (`Puncture.im_endCoord_mem_Ico`); it jumps
by `1` across a ray, so only period-one functions of it are smooth
(`Puncture.contMDiffAt_comp_im_endCoord`). The angular one-form `dt` of the end
is `v ↦ Im (v / (-2π (w - c_q)))` (`Puncture.endAngularForm`), and it pulls back to `dt`
along the end lift (`Puncture.endAngularForm_cylindricalEndLift`).
The circle `s = x` of the end `q` has radius `‖b_q‖ exp (-2πx)` about `c_q`
(`Puncture.endRadius`), decreasing in `x` (`Puncture.strictAnti_endRadius`), and the points of
the end at one angle lie on one ray from `c_q`
(`Puncture.cylindricalEndLift_sub_endCenter_eq_exp_mul`).
The closed annulus `2 exp (2πr) ≤ ‖w‖ ≤ 2 exp (2πR)` is the image of the part `-R ≤ s ≤ -r`,
`t ∈ [-1/2, 1/2)` of the end at `∞` (`Puncture.exists_cylindricalEndLift_inf_eq`).

The ends at `0` and `1` are positive, parameterized by `s > 0`, and the end at `∞` is negative,
parameterized by `s < 0`; `Puncture.endSign` records the sign. Points with positive signed
longitudinal coordinate lie in the standard punctured neighborhood of the puncture
(`Puncture.exists_mem_neighborhood_cylindricalEndLift`), hence in the thrice-punctured sphere
(`Puncture.cylindricalEndLift_ne_zero_and_ne_one`), and the three ends have disjoint images
(`Puncture.cylindricalEndLift_ne_cylindricalEndLift`), so a point has positive signed longitudinal
coordinate on at most one end (`Puncture.endSign_mul_re_endCoord_nonpos`). Bounding all three signed
longitudinal coordinates by `R` cuts out the truncation `S_R` of the thrice-punctured sphere
(`TauCeti.ThricePuncturedSphere.truncation`), a compact set
(`TauCeti.ThricePuncturedSphere.isCompact_truncation`) inside `S`
(`TauCeti.ThricePuncturedSphere.truncation_subset`) over which integrals of data on `S` are
taken; an open set on which all three are at most `R` already lies in `S_R`
(`TauCeti.ThricePuncturedSphere.subset_truncation_of_isOpen`). Bounding them by separate heights
`R q` gives the truncation at these heights (`TauCeti.ThricePuncturedSphere.truncationAt`), also
compact (`TauCeti.ThricePuncturedSphere.isCompact_truncationAt`); with a smaller height on one end
it is `S_R` cut short along a circle of that end
(`TauCeti.ThricePuncturedSphere.truncation_inter_eq_truncationAt`). For `R ≥ 0`, `S_R` is
`S₀ = {1/2 ≤ ‖w‖, 1/2 ≤ ‖w - 1‖, ‖w‖ ≤ 2}` (`TauCeti.ThricePuncturedSphere.mem_truncation_zero_iff`)
together with the annuli of the three ends between the heights `0` and `R`
(`TauCeti.ThricePuncturedSphere.truncation_eq_union`); `S₀` contains the disc of radius `1/2`
about `-1` (`TauCeti.ThricePuncturedSphere.ball_subset_truncation_zero`). In the real coordinates
`ℝ × ℝ ≃ ℂ` the longitudinal coordinates are measurable
(`Puncture.measurable_re_endCoord`), and so are the truncation and its parts `±s ≤ c` on an end
(`TauCeti.ThricePuncturedSphere.measurableSet_preimage_truncation`,
`TauCeti.ThricePuncturedSphere.measurableSet_preimage_truncation_inter`). The truncations
increase with `R` and exhaust `S` (`TauCeti.ThricePuncturedSphere.truncation_mono`,
`TauCeti.ThricePuncturedSphere.iUnion_truncation`), so integrals over `S` are their limits as
`R → ∞`. A truncation lies in the interior of every truncation at a greater height
(`TauCeti.ThricePuncturedSphere.truncation_subset_interior_truncation`), and every compact subset
of `S` already lies in the interior of one truncation
(`TauCeti.ThricePuncturedSphere.exists_subset_interior_truncation`), so the interiors of the
truncations at heights tending to infinity eventually contain it
(`TauCeti.ThricePuncturedSphere.eventually_subset_interior_truncation`). They form an exhaustion
of `S` by open sets with compact closures, on which local statements about maps on `S` can be
assembled.

Moving the end at `0` by `w ↦ (w - c) / a` gives an input end with center `c` and scale `a`.
For a family of such ends with separated discs, a point of one disc lies off the support discs of
the others and in `‖w‖ ≤ 2 exp (2π)` (`TauCeti.ThricePuncturedSphere.le_norm_sub_of_norm_sub_lt`,
`TauCeti.ThricePuncturedSphere.norm_le_two_mul_exp_of_norm_sub_lt`), strict separation is an open
condition on the centers and scales
(`TauCeti.ThricePuncturedSphere.eventually_pairwise_add_lt_norm_sub_and_norm_add_lt`), and the
moved point `(w - c) / a` is smooth jointly in `c`, `a` and `w` where `a ≠ 0`
(`TauCeti.ThricePuncturedSphere.contDiffAt_sub_div`).

These coordinates are what is needed to install data prescribed on the ends, such as the
Hamiltonian terms `H(t) dt` of Floer perturbation data, as smooth data on the punctured sphere.
See Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, Chapter 4,
for the cylindrical end coordinates of a punctured Riemann surface.
-/

public noncomputable section

open Set Real Manifold
open scoped Topology

namespace TauCeti.ThricePuncturedSphere.Puncture

/-- The sign of an end: `1` at the positive ends at `0` and `1`, parameterized by `s > 0`, and
`-1` at the negative end at `∞`, parameterized by `s < 0`. -/
def endSign : Puncture → ℝ
  | .zero => 1
  | .one => 1
  | .inf => -1

@[simp] theorem endSign_zero : zero.endSign = 1 := (rfl)

@[simp] theorem endSign_one : one.endSign = 1 := (rfl)

@[simp] theorem endSign_inf : inf.endSign = -1 := (rfl)

/-- The sign of an end has absolute value one. -/
@[simp] theorem abs_endSign (q : Puncture) : |q.endSign| = 1 := by
  cases q <;> simp

/-- The sign of an end is `1` or `-1`. -/
theorem endSign_eq_one_or_eq_neg_one (q : Puncture) : q.endSign = 1 ∨ q.endSign = -1 := by
  cases q <;> simp

/-- The sign of an end squares to one. -/
@[simp] theorem endSign_mul_self (q : Puncture) : q.endSign * q.endSign = 1 := by
  cases q <;> simp

/-- Multiplying twice by the sign of an end is the identity. -/
@[simp] theorem endSign_mul_endSign_mul (q : Puncture) (x : ℝ) :
    q.endSign * (q.endSign * x) = x := by
  rw [← mul_assoc, endSign_mul_self, one_mul]

/-- The sign of an end is its own inverse. -/
@[simp] theorem inv_endSign (q : Puncture) : q.endSign⁻¹ = q.endSign := by
  cases q <;> simp

/-- The sign of an end is nonzero. -/
theorem endSign_ne_zero (q : Puncture) : q.endSign ≠ 0 := by
  cases q <;> simp

/-- If `c ∉ 2πℤ`, then `±c ∉ 2πℤ` for the sign `±` of an end. For the slope `c` of a quadratic
Hamiltonian this says that non-resonance does not depend on the sign of the end. -/
theorem endSign_mul_ne_two_pi_mul_intCast {c : ℝ} (hc : ∀ k : ℤ, c ≠ 2 * π * k) (q : Puncture)
    (k : ℤ) : q.endSign * c ≠ 2 * π * k := by
  rcases q.endSign_eq_one_or_eq_neg_one with h | h
  · rw [h, one_mul]
    exact hc k
  · intro h'
    rw [h] at h'
    exact hc (-k) (by push_cast; linarith)

/-- Bounds `|H_q| ≤ B_q` give the one-sided bounds `±h_q ≤ ±H_q` for the constants
`h_q = ∓B_q`. -/
theorem endSign_mul_neg_endSign_mul_le {V : Type*} {H : Puncture → ℝ → V → ℝ} {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (q : Puncture) (t : ℝ) (x : V) :
    q.endSign * -(q.endSign * B q) ≤ q.endSign * H q t x := by
  rw [mul_neg, ← mul_assoc, endSign_mul_self, one_mul]
  exact neg_le_of_abs_le (by rw [abs_mul, abs_endSign, one_mul]; exact hB q t x)

/-- For the constants `h_q = ∓B_q`, the signed sum `∑ q, ε_q h_q` is `-(B_0 + B_1 + B_∞)`. -/
theorem sum_endSign_mul_neg_endSign_mul (B : Puncture → ℝ) :
    ∑ q, q.endSign * -(q.endSign * B q) = -∑ q, B q := by
  simp [mul_neg, ← mul_assoc, Finset.sum_neg_distrib]

/-- The center of an end lift: `cylindricalEndLift q z - q.endCenter` is a multiple of
`exp (-2πz)`. It is `0` at the ends at `0` and `∞`, and `1` at the end at `1`. -/
def endCenter : Puncture → ℂ
  | .zero => 0
  | .one => 1
  | .inf => 0

@[simp] theorem endCenter_zero : zero.endCenter = 0 := (rfl)

@[simp] theorem endCenter_one : one.endCenter = 1 := (rfl)

/-- A nonzero complex number is the center `1` of the end at `1` or a point of the thrice-punctured
sphere `ℂ ∖ {0, 1}`. -/
theorem eq_endCenter_one_or_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    w = one.endCenter ∨ w ≠ 0 ∧ w ≠ 1 := by
  rcases eq_or_ne w 1 with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr ⟨hw, h⟩

@[simp] theorem endCenter_inf : inf.endCenter = 0 := (rfl)

/-- The scale of an end lift: `cylindricalEndLift q z = q.endCenter + q.endScale * exp (-2πz)`. -/
def endScale : Puncture → ℂ
  | .zero => 1 / 2
  | .one => -(1 / 2)
  | .inf => 2

@[simp] theorem endScale_zero : zero.endScale = 1 / 2 := (rfl)

@[simp] theorem endScale_one : one.endScale = -(1 / 2) := (rfl)

@[simp] theorem endScale_inf : inf.endScale = 2 := (rfl)

/-- The end lifts are nonconstant exponentials. -/
theorem endScale_ne_zero (q : Puncture) : q.endScale ≠ 0 := by
  cases q <;> norm_num

/-- The ends at the finite punctures have scale of norm `1 / 2`. -/
theorem norm_endScale {q : Puncture} (hq : q ≠ inf) : ‖q.endScale‖ = 1 / 2 := by
  cases q <;> simp_all

/-- The doubled scale of an end at a finite puncture has norm `1`. -/
theorem norm_two_mul_endScale {q : Puncture} (hq : q ≠ inf) : ‖2 * q.endScale‖ = 1 := by
  rw [norm_mul, norm_endScale hq]
  norm_num

/-- The end centers lie in the closed unit disc. -/
theorem norm_endCenter_le_one (q : Puncture) : ‖q.endCenter‖ ≤ 1 := by
  cases q <;> simp

/-- The centers of the two ends at the finite punctures are at distance `1`. -/
theorem norm_endCenter_sub_endCenter {q r : Puncture} (hq : q ≠ inf) (hr : r ≠ inf)
    (hrq : r ≠ q) : ‖q.endCenter - r.endCenter‖ = 1 := by
  cases q <;> cases r <;> simp_all

/-- A point at distance `d` from the center of one finite end is at distance at least `1 - d` from
the center of the other. -/
theorem one_sub_norm_sub_endCenter_le {q r : Puncture} (hq : q ≠ inf) (hr : r ≠ inf)
    (hrq : r ≠ q) (w : ℂ) : 1 - ‖w - q.endCenter‖ ≤ ‖w - r.endCenter‖ := by
  have h := norm_sub_norm_le (q.endCenter - r.endCenter) (q.endCenter - w)
  rwa [sub_sub_sub_cancel_left, norm_endCenter_sub_endCenter hq hr hrq, norm_sub_rev q.endCenter w]
    at h

/-- The ends other than the one at `∞` are positive. -/
theorem endSign_eq_one {q : Puncture} (hq : q ≠ inf) : q.endSign = 1 := by
  cases q <;> simp_all

/-- Two distinct inputs `q` and `r` of a pair of pants are `0` and `1`, in some order. -/
theorem eq_zero_and_eq_one_or_eq_one_and_eq_zero {q r : Puncture} (hq : q ≠ inf)
    (hrq : r ≠ q) (hr : r ≠ inf) : q = zero ∧ r = one ∨ q = one ∧ r = zero := by
  revert q r
  decide

/-- An end `p ≠ q` of a pair of pants with distinct inputs `q` and `r` is `r` or the output. -/
theorem eq_or_eq_inf_of_ne {p q r : Puncture} (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) (hp : p ≠ q) : p = r ∨ p = inf := by
  revert p q r
  decide

/-- The end centers are the two finite punctures, so they lie outside the punctured sphere. -/
theorem endCenter_eq_zero_or_eq_one (q : Puncture) : q.endCenter = 0 ∨ q.endCenter = 1 := by
  cases q <;> simp

/-- Points of the thrice-punctured sphere are not end centers. -/
theorem ne_endCenter {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) (q : Puncture) : w ≠ q.endCenter := by
  rcases q.endCenter_eq_zero_or_eq_one with h | h <;> rw [h]
  exacts [hw.1, hw.2]

/-- A point at distance less than `1` from the center of a finite end, other than the center, lies
in the thrice-punctured sphere: it is neither `0` nor `1`. -/
theorem ne_zero_and_ne_one_of_norm_sub_endCenter_lt {q : Puncture} (hq : q ≠ inf) {w : ℂ}
    (hc : w ≠ q.endCenter) (h : ‖w - q.endCenter‖ < 1) : w ≠ 0 ∧ w ≠ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩ <;> [rw [h0] at hc h; rw [h1] at hc h] <;>
    cases q <;> simp_all

/-- Every end lift is a scaled exponential about its center. -/
theorem cylindricalEndLift_eq (q : Puncture) (z : ℂ) :
    q.cylindricalEndLift z = q.endCenter + q.endScale * Complex.exp (-(2 * (π : ℂ)) * z) := by
  cases q <;> simp <;> ring

/-- Every end lift is the end lift at `0` scaled by twice the scale of the end and centred at the
center of the end, `φ_q(z) = c_q + 2 b_q φ₀(z)`. So for an input `q ≠ ∞` the end `q` is the input
end of center `c_q` and scale `2 b_q` of a sphere with moving input ends. -/
theorem cylindricalEndLift_eq_add_mul_cylindricalEndLift_zero (q : Puncture) (z : ℂ) :
    q.cylindricalEndLift z = q.endCenter + 2 * q.endScale * zero.cylindricalEndLift z := by
  rw [cylindricalEndLift_eq, cylindricalEndLift_zero]
  ring

/-- In polar form, the end lift traverses the circle of radius `‖b_q‖ exp (-2πs)` about the
center `c_q` of the end clockwise, starting at the argument of the scale `b_q`. -/
theorem cylindricalEndLift_ofReal_add_ofReal_mul_I (q : Puncture) (x t : ℝ) :
    q.cylindricalEndLift (x + t * Complex.I) =
      circleMap q.endCenter (‖q.endScale‖ * Real.exp (-(2 * π * x)))
        (Complex.arg q.endScale - 2 * π * t) := by
  rw [cylindricalEndLift_eq, circleMap]
  congr 1
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I q.endScale]
  push_cast
  simp only [mul_assoc, ← Complex.exp_add]
  ring_nf

/-- The derivative of an end lift at `z` is `-2π` times the displacement of its value from the
center of the end. -/
theorem deriv_cylindricalEndLift (q : Puncture) (z : ℂ) :
    deriv q.cylindricalEndLift z = -(2 * π * (q.cylindricalEndLift z - q.endCenter)) := by
  rw [(q.hasDerivAt_cylindricalEndLift z).deriv]
  cases q <;> simp <;> ring

/-- An end lift never takes the value of the center of its end. -/
theorem cylindricalEndLift_sub_endCenter_ne_zero (q : Puncture) (z : ℂ) :
    q.cylindricalEndLift z - q.endCenter ≠ 0 := by
  rw [cylindricalEndLift_eq, add_sub_cancel_left]
  exact mul_ne_zero q.endScale_ne_zero (Complex.exp_ne_zero _)

/-- The radius `‖b_q‖ exp (-2πx)` of the circle `s = x` of the end `q` about the center of the end:
the end lift at every point of real part `x` lies at this distance from the center
(`TauCeti.ThricePuncturedSphere.Puncture.norm_cylindricalEndLift_sub_endCenter`). -/
def endRadius (q : Puncture) (x : ℝ) : ℝ := ‖q.endScale‖ * Real.exp (-(2 * π * x))

theorem endRadius_def (q : Puncture) (x : ℝ) :
    q.endRadius x = ‖q.endScale‖ * Real.exp (-(2 * π * x)) :=
  (rfl)

/-- The circle `s = 0` of an end has radius `‖b_q‖`. -/
@[simp] theorem endRadius_zero (q : Puncture) : q.endRadius 0 = ‖q.endScale‖ := by
  simp [endRadius_def]

/-- An end lift at `z` lies on the circle `s = Re z` of its end: at distance
`‖b_q‖ exp (-2π Re z)` from the center of the end. -/
theorem norm_cylindricalEndLift_sub_endCenter (q : Puncture) (z : ℂ) :
    ‖q.cylindricalEndLift z - q.endCenter‖ = q.endRadius z.re := by
  rw [cylindricalEndLift_eq, add_sub_cancel_left, norm_mul, Complex.norm_exp, endRadius_def]
  simp

/-- **The points of an end at one angle lie on one ray from its center.** About the center of the
end, the end lift at height `y` is `exp (2π (x - y))` times the end lift at height `x`, at the same
angle `t`. -/
theorem cylindricalEndLift_sub_endCenter_eq_exp_mul (q : Puncture) (x y t : ℝ) :
    q.cylindricalEndLift (y + t * Complex.I) - q.endCenter =
      (Real.exp (2 * π * (x - y)) : ℂ) *
        (q.cylindricalEndLift (x + t * Complex.I) - q.endCenter) := by
  simp only [cylindricalEndLift_eq, add_sub_cancel_left, Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem endRadius_pos (q : Puncture) (x : ℝ) : 0 < q.endRadius x :=
  mul_pos (norm_pos_iff.2 q.endScale_ne_zero) (Real.exp_pos _)

/-- Every positive radius is the radius of the circle of the end at some height. -/
theorem endRadius_neg_log_div (q : Puncture) {r : ℝ} (hr : 0 < r) :
    q.endRadius (-Real.log (r / ‖q.endScale‖) / (2 * π)) = r := by
  have hb := norm_pos_iff.2 q.endScale_ne_zero
  rw [endRadius_def, mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg,
    Real.exp_log (div_pos hr hb), mul_div_cancel₀ _ hb.ne']

/-- The circles of an end shrink towards its center as the height grows. -/
theorem strictAnti_endRadius (q : Puncture) : StrictAnti q.endRadius := fun _ _ h ↦
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith [pi_pos]))
    (norm_pos_iff.2 q.endScale_ne_zero)

@[simp] theorem endRadius_le_endRadius_iff (q : Puncture) {x y : ℝ} :
    q.endRadius x ≤ q.endRadius y ↔ y ≤ x :=
  q.strictAnti_endRadius.le_iff_ge

@[simp] theorem endRadius_lt_endRadius_iff (q : Puncture) {x y : ℝ} :
    q.endRadius x < q.endRadius y ↔ y < x :=
  q.strictAnti_endRadius.lt_iff_gt

/-- The circle `s = x` of a finite end has radius `exp (-2πx) / 2`. -/
theorem endRadius_of_ne_inf {q : Puncture} (hq : q ≠ inf) (x : ℝ) :
    q.endRadius x = Real.exp (-(2 * π * x)) / 2 := by
  rw [endRadius_def, norm_endScale hq]
  ring

/-- On the part `s ≥ 0` of a finite end, the circles have radius at most `1 / 2`. -/
theorem endRadius_le_half {q : Puncture} (hq : q ≠ inf) {x : ℝ} (hx : 0 ≤ x) :
    q.endRadius x ≤ 1 / 2 :=
  ((q.endRadius_le_endRadius_iff).2 hx).trans_eq (by simp [endRadius_of_ne_inf hq])

/-- On the part `s > 0` of a finite end, the circles have radius less than `1 / 2`. -/
theorem endRadius_lt_half {q : Puncture} (hq : q ≠ inf) {x : ℝ} (hx : 0 < x) :
    q.endRadius x < 1 / 2 :=
  ((q.endRadius_lt_endRadius_iff).2 hx).trans_eq (by simp [endRadius_of_ne_inf hq])

/-- On the part `s ≥ 1` of a finite end, the end lift stays within distance
`exp (-2π) / 2 ≤ 1 / 4` of the center of the end. -/
theorem norm_cylindricalEndLift_sub_endCenter_le_quarter {q : Puncture} (hq : q ≠ inf) {z : ℂ}
    (hz : 1 ≤ z.re) : ‖q.cylindricalEndLift z - q.endCenter‖ ≤ 1 / 4 := by
  have hexp : 2 ≤ Real.exp (2 * π) := by
    linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
  have hinv := inv_anti₀ (by norm_num) hexp
  calc ‖q.cylindricalEndLift z - q.endCenter‖ = q.endRadius z.re :=
        q.norm_cylindricalEndLift_sub_endCenter z
    _ ≤ q.endRadius 1 := (q.endRadius_le_endRadius_iff).2 hz
    _ ≤ 1 / 4 := by
        rw [endRadius_of_ne_inf hq, mul_one, Real.exp_neg]
        linarith

/-- On the part `s ≤ 0` of the output end, the circles have radius at least `2`. -/
theorem two_le_endRadius_inf {x : ℝ} (hx : x ≤ 0) : 2 ≤ inf.endRadius x :=
  (by simp : (2 : ℝ) = inf.endRadius 0).trans_le ((inf.endRadius_le_endRadius_iff).2 hx)

/-- The real part of the exponent of the end lifts. -/
private theorem re_neg_two_pi_mul (z : ℂ) : (-(2 * (π : ℂ)) * z).re = -(2 * π) * z.re := by
  rw [show -(2 * (π : ℂ)) * z = ((-(2 * π) : ℝ) : ℂ) * z by push_cast; ring,
    Complex.re_ofReal_mul]

/-- On the part `s ≥ 0` of an input end `q`, the end lift stays within distance `1` of `0` or
`1`, hence within distance `2` of every `c ∈ [0, 1]`. -/
theorem norm_cylindricalEndLift_sub_le {q : Puncture} (hq : q ≠ inf) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖q.cylindricalEndLift z - c‖ ≤ 2 := by
  have hφ : ‖q.cylindricalEndLift z - q.endCenter‖ ≤ 1 := by
    rw [cylindricalEndLift_eq, add_sub_cancel_left, norm_mul, norm_endScale hq,
      Complex.norm_exp]
    have : Real.exp (-(2 * (π : ℂ)) * z).re ≤ 1 := by
      rw [Real.exp_le_one_iff, re_neg_two_pi_mul]
      nlinarith [Real.pi_pos]
    linarith
  have hc : ‖q.endCenter - (c : ℂ)‖ ≤ 1 := by
    rcases q.endCenter_eq_zero_or_eq_one with h | h <;> rw [h]
    · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc₀]
      exact hc₁
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  calc ‖q.cylindricalEndLift z - c‖
      = ‖(q.cylindricalEndLift z - q.endCenter) + (q.endCenter - c)‖ := by ring_nf
    _ ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add hφ hc)
    _ = 2 := by norm_num

/-- On the part `s ≤ -R` of the output end, the end lift stays outside the open disc of radius
`2 exp (2πR)` about `0`. -/
theorem two_mul_exp_le_norm_cylindricalEndLift_inf {R : ℝ} {z : ℂ} (hz : z.re ≤ -R) :
    2 * Real.exp (2 * π * R) ≤ ‖inf.cylindricalEndLift z‖ := by
  rw [cylindricalEndLift_inf, norm_mul, Complex.norm_ofNat, Complex.norm_exp, re_neg_two_pi_mul]
  have h : 2 * π * R ≤ -(2 * π) * z.re := by nlinarith [Real.pi_pos]
  linarith [Real.exp_le_exp.2 h]

/-- On the part `s > R` of the end at `0`, the end lift `φ₀(z) = exp (-2πz) / 2` scaled by a
nonzero `a` stays in the open disc of radius `‖a‖ exp (-2πR) / 2` about `0`. -/
theorem norm_mul_cylindricalEndLift_zero_lt {a z : ℂ} {R : ℝ} (ha : a ≠ 0) (hz : R < z.re) :
    ‖a * zero.cylindricalEndLift z‖ < ‖a‖ * Real.exp (-(2 * π * R)) / 2 := by
  have h := norm_cylindricalEndLift_sub_endCenter zero z
  rw [endRadius_def, endCenter_zero, sub_zero, endScale_zero] at h
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, h, h2]
  have : Real.exp (-(2 * π * z.re)) < Real.exp (-(2 * π * R)) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  nlinarith [norm_pos_iff.2 ha]

/-- The logarithmic end coordinate `ζ_q(w) = -log ((w - c_q) / b_q) / (2π)`. It inverts the end
lift (`cylindricalEndLift_endCoord`); its real part is the longitudinal coordinate and its
imaginary part an angular coordinate, determined by the point only modulo `1`. -/
def endCoord (q : Puncture) (w : ℂ) : ℂ :=
  -Complex.log ((w - q.endCenter) / q.endScale) / (2 * π)

theorem endCoord_def (q : Puncture) (w : ℂ) :
    q.endCoord w = -Complex.log ((w - q.endCenter) / q.endScale) / (2 * π) :=
  (rfl)

/-- Every end is the end at `0` moved by an affine map: the end coordinate of `q` at `w` is the
end coordinate of the end at `0` at `(w - c_q) / (2 b_q)`, since the end lift of `q` is
`z ↦ c_q + 2 b_q φ₀(z)` for the end lift `φ₀` of the end at `0`. -/
theorem endCoord_zero_sub_endCenter_div (q : Puncture) (w : ℂ) :
    zero.endCoord ((w - q.endCenter) / (2 * q.endScale)) = q.endCoord w := by
  have h := q.endScale_ne_zero
  rw [endCoord_def, endCoord_def]
  congr 3
  cases q <;> simp <;> field_simp

/-- The longitudinal coordinate of a point of an end. -/
theorem re_endCoord (q : Puncture) (w : ℂ) :
    (q.endCoord w).re = -Real.log ‖(w - q.endCenter) / q.endScale‖ / (2 * π) := by
  rw [endCoord, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.div_ofReal_re,
    Complex.neg_re, Complex.log_re]

/-- The center of an end has longitudinal coordinate `0`, the junk value of the logarithm of
`0`. -/
@[simp]
theorem re_endCoord_endCenter (q : Puncture) : (q.endCoord q.endCenter).re = 0 := by
  simp [re_endCoord]

/-- Approaching the center of an end, its longitudinal coordinate tends to `∞`. -/
theorem tendsto_re_endCoord_nhdsNE (q : Puncture) :
    Filter.Tendsto (fun w ↦ (q.endCoord w).re) (𝓝[≠] q.endCenter) Filter.atTop := by
  have h : Filter.Tendsto (fun w ↦ ‖(w - q.endCenter) / q.endScale‖) (𝓝[≠] q.endCenter)
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw ↦
      norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 hw) q.endScale_ne_zero)⟩
    have hc : Continuous fun w : ℂ ↦ ‖(w - q.endCenter) / q.endScale‖ := by fun_prop
    simpa using (hc.tendsto q.endCenter).mono_left nhdsWithin_le_nhds
  simpa only [re_endCoord, Function.comp_def] using (Filter.tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp h)).atTop_div_const (by positivity : 0 < 2 * π)

/-- On the end at `∞` the point `1` has longitudinal coordinate `log 2 / (2π) > 0`. -/
theorem re_endCoord_inf_one_pos : 0 < (inf.endCoord 1).re := by
  rw [re_endCoord, endCenter_inf, endScale_inf, sub_zero]
  have : ‖(1 : ℂ) / 2‖ = 2⁻¹ := by norm_num
  rw [this, Real.log_inv, neg_neg]
  exact div_pos (Real.log_pos one_lt_two) (by positivity)

/-- On the closed disc `‖w‖ ≤ 2 exp (2πR)` with `R ≥ 0`, the signed longitudinal coordinate `-s` of
the end at `∞` is at most `R`: the disc is bounded by the circle `s = -R` of that end. -/
theorem neg_re_endCoord_inf_le {R : ℝ} (hR : 0 ≤ R) {w : ℂ}
    (hw : ‖w‖ ≤ 2 * Real.exp (2 * π * R)) : -(inf.endCoord w).re ≤ R := by
  rw [re_endCoord, endCenter_inf, endScale_inf, sub_zero, neg_div, neg_neg,
    div_le_iff₀ (by positivity)]
  rcases eq_or_ne w 0 with rfl | hw₀
  · simpa using mul_nonneg hR Real.two_pi_pos.le
  · rw [Real.log_le_iff_le_exp (by simpa using hw₀), norm_div, Complex.norm_ofNat, mul_comm R]
    linarith

/-- A point of the closed disc `‖w‖ ≤ 2 exp (2πρ)` lies outside the circle `s = -L/2` of the end at
`∞` for every `L ≥ 0` with `L ≥ 2ρ`. -/
theorem endSign_mul_re_endCoord_inf_le {ρ L : ℝ} (hL : 0 ≤ L) (hLρ : 2 * ρ ≤ L) {w : ℂ}
    (hw : ‖w‖ ≤ 2 * Real.exp (2 * π * ρ)) : inf.endSign * (inf.endCoord w).re ≤ L / 2 := by
  rw [endSign_inf, neg_one_mul]
  exact neg_re_endCoord_inf_le (by linarith) (hw.trans (by gcongr; linarith))

/-- Away from `0`, the signed longitudinal coordinate `-s` of the end at `∞` exceeds `r` exactly
off the closed disc `‖w‖ ≤ 2 exp (2πr)` bounded by the circle `s = -r` of that end. -/
theorem lt_neg_re_endCoord_inf_iff {r : ℝ} {w : ℂ} (hw : w ≠ 0) :
    r < -(inf.endCoord w).re ↔ 2 * Real.exp (2 * π * r) < ‖w‖ := by
  rw [re_endCoord, endCenter_inf, endScale_inf, sub_zero, neg_div, neg_neg,
    lt_div_iff₀ (by positivity), norm_div, Complex.norm_ofNat,
    Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by norm_num), mul_comm r]
  constructor <;> intro h <;> linarith

/-- On the punctured disc `0 < ‖w - c_q‖ ≤ exp (-2πr) / 2` about the center of a positive end `q`,
the longitudinal coordinate of that end is at least `r`: the disc is bounded by the circle `s = r`
of the end. -/
theorem le_re_endCoord_of_norm_sub_endCenter_le {q : Puncture} (hq : q ≠ inf) {r : ℝ} {w : ℂ}
    (hw : w ≠ q.endCenter) (h : ‖w - q.endCenter‖ ≤ Real.exp (-(2 * π * r)) / 2) :
    r ≤ (q.endCoord w).re := by
  have hd : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  rw [re_endCoord, norm_div, norm_endScale hq, le_div_iff₀ (by positivity), le_neg,
    Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by norm_num), mul_comm r]
  linarith

/-- Away from the center of a positive end `q`, the longitudinal coordinate of that end is at most
`r` exactly off the open disc `‖w - c_q‖ < exp (-2πr) / 2` bounded by the circle `s = r`. -/
theorem re_endCoord_le_iff {q : Puncture} (hq : q ≠ inf) {r : ℝ} {w : ℂ} (hw : w ≠ q.endCenter) :
    (q.endCoord w).re ≤ r ↔ Real.exp (-(2 * π * r)) / 2 ≤ ‖w - q.endCenter‖ := by
  have hd : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  rw [re_endCoord, norm_div, norm_endScale hq, div_le_iff₀ (by positivity), neg_le,
    Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by norm_num), mul_comm r]
  constructor <;> intro h <;> linarith

/-- Off the open disc of radius `1/2` about the center of a positive end `q`, the longitudinal
coordinate of that end is nonpositive: the disc is bounded by the circle `s = 0` of the end. -/
theorem re_endCoord_nonpos_of_le_norm_sub_endCenter {q : Puncture} (hq : q ≠ inf) {w : ℂ}
    (h : 1 / 2 ≤ ‖w - q.endCenter‖) : (q.endCoord w).re ≤ 0 := by
  have hn : 1 ≤ ‖(w - q.endCenter) / q.endScale‖ := by
    rwa [norm_div, norm_endScale hq, le_div_iff₀ (by norm_num), one_mul]
  rw [re_endCoord, neg_div, neg_nonpos]
  exact div_nonneg (Real.log_nonneg hn) (by positivity)

/-- **The part `s > 0` of a positive end is far from the other finite end.** A point of the part
`s > 0` of the end `q ≠ ∞` lies at distance at least `exp (-2π) / 2` from the center of the other
finite end `r`. -/
theorem exp_neg_two_pi_div_two_le_norm_sub_endCenter {q r : Puncture} (hq : q ≠ inf)
    (hr : r ≠ inf) (hrq : r ≠ q) {w : ℂ} (h : 0 < (q.endCoord w).re) :
    Real.exp (-(2 * π)) / 2 ≤ ‖w - r.endCenter‖ := by
  have hlt : ‖w - q.endCenter‖ < 1 / 2 :=
    not_le.1 fun h' => (not_le.2 h) (re_endCoord_nonpos_of_le_norm_sub_endCenter hq h')
  linarith [one_sub_norm_sub_endCenter_le hq hr hrq w,
    Real.exp_le_one_iff.2 (by linarith [Real.pi_pos] : -(2 * π) ≤ 0)]

/-- **The part `s > 0` of a positive end lies in the disc `‖w‖ < 3/2`.** -/
theorem norm_lt_three_halves_of_re_endCoord_pos {q : Puncture} (hq : q ≠ inf) {w : ℂ}
    (h : 0 < (q.endCoord w).re) : ‖w‖ < 3 / 2 := by
  have hlt : ‖w - q.endCenter‖ < 1 / 2 :=
    not_le.1 fun h' => (not_le.2 h) (re_endCoord_nonpos_of_le_norm_sub_endCenter hq h')
  have h₁ := norm_add_le (w - q.endCenter) q.endCenter
  rw [sub_add_cancel] at h₁
  linarith [norm_endCenter_le_one q]

/-- **The part `s > 0` of a positive end lies in the disc `‖w‖ ≤ 2 exp (2π)`.** -/
theorem norm_le_two_mul_exp_of_re_endCoord_pos {q : Puncture} (hq : q ≠ inf) {w : ℂ}
    (h : 0 < (q.endCoord w).re) : ‖w‖ ≤ 2 * Real.exp (2 * π) := by
  linarith [norm_lt_three_halves_of_re_endCoord_pos hq h,
    Real.one_le_exp (by positivity : 0 ≤ 2 * π)]

/-- Off the disc `‖w‖ < exp (-2π) / 2`, the longitudinal coordinate of the end at `0` is at most
`1`. -/
theorem re_endCoord_zero_le_one {w : ℂ} (hw : Real.exp (-(2 * π)) / 2 ≤ ‖w‖) :
    (zero.endCoord w).re ≤ 1 := by
  have hw₀ : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
  have hlog : -(2 * π) ≤ Real.log (‖w‖ / (1 / 2)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by norm_num)]
    linarith
  rw [re_endCoord, endCenter_zero, endScale_zero, sub_zero, norm_div, div_le_one (by positivity)]
  norm_num at hlog ⊢
  linarith

/-- For `L ≥ 2`, at distance at least `1/2` from `0` the longitudinal coordinate of the end at `0`
is at most `L / 2`, so a plumbing at `0` of neck length `L` leaves the receiving datum unchanged
there. -/
theorem re_endCoord_zero_le_half {L : ℝ} (hL : 2 ≤ L) {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) :
    (zero.endCoord w).re ≤ L / 2 := by
  have h : Real.exp (-(2 * π)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])
  linarith [re_endCoord_zero_le_one (w := w) (by linarith)]

/-- A point with nonzero longitudinal coordinate is not the center of the end. -/
theorem ne_endCenter_of_re_endCoord_ne_zero (q : Puncture) {w : ℂ}
    (h : (q.endCoord w).re ≠ 0) : w ≠ q.endCenter := by
  rintro rfl
  exact h q.re_endCoord_endCenter

/-- A point with positive signed longitudinal coordinate is not the center of the end. -/
theorem ne_endCenter_of_endSign_mul_re_endCoord_pos (q : Puncture) {w : ℂ}
    (h : 0 < q.endSign * (q.endCoord w).re) : w ≠ q.endCenter :=
  q.ne_endCenter_of_re_endCoord_ne_zero (right_ne_zero_of_mul h.ne')

/-- The angular coordinate of a point of an end. -/
theorem im_endCoord (q : Puncture) (w : ℂ) :
    (q.endCoord w).im = -Complex.arg ((w - q.endCenter) / q.endScale) / (2 * π) := by
  rw [endCoord, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.div_ofReal_im,
    Complex.neg_im, Complex.log_im]

/-- The end coordinate is a right inverse of the end lift away from the center of the end. -/
theorem cylindricalEndLift_endCoord (q : Puncture) {w : ℂ} (hw : w ≠ q.endCenter) :
    q.cylindricalEndLift (q.endCoord w) = w := by
  have h : (w - q.endCenter) / q.endScale ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hw) q.endScale_ne_zero
  have hπ : 2 * (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [cylindricalEndLift_eq, endCoord, neg_div, neg_mul_neg, mul_div_cancel₀ _ hπ,
    Complex.exp_log h]
  field_simp [q.endScale_ne_zero]
  ring

/-- The end coordinate recovers a cylinder point from its image under the end lift, up to an
integer shift of the angular coordinate. -/
theorem exists_endCoord_cylindricalEndLift (q : Puncture) (z : ℂ) :
    ∃ k : ℤ, q.endCoord (q.cylindricalEndLift z) = z + k * Complex.I := by
  obtain ⟨n, hn⟩ := Complex.log_exp_exists (-(2 * (π : ℂ)) * z)
  refine ⟨-n, ?_⟩
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [endCoord, cylindricalEndLift_eq, add_sub_cancel_left,
    mul_div_cancel_left₀ _ q.endScale_ne_zero, hn]
  field_simp
  push_cast
  ring

/-- The end coordinate recovers the longitudinal coordinate of a cylinder point from its image
under the end lift. -/
@[simp]
theorem re_endCoord_cylindricalEndLift (q : Puncture) (z : ℂ) :
    (q.endCoord (q.cylindricalEndLift z)).re = z.re := by
  obtain ⟨k, hk⟩ := q.exists_endCoord_cylindricalEndLift z
  simp [hk]

/-- A function of period one takes the same value at the angular coordinate of the image of a
cylinder point under the end lift as at the angular coordinate of the point. -/
theorem apply_im_endCoord_cylindricalEndLift {α : Type*} {f : ℝ → α} (hf : Function.Periodic f 1)
    (q : Puncture) (z : ℂ) : f (q.endCoord (q.cylindricalEndLift z)).im = f z.im := by
  obtain ⟨k, hk⟩ := q.exists_endCoord_cylindricalEndLift z
  simpa [hk] using hf.int_mul k z.im

/-- The angular coordinate takes values in the period `[-1/2, 1/2)`. -/
theorem im_endCoord_mem_Ico (q : Puncture) (w : ℂ) :
    (q.endCoord w).im ∈ Ico (-1 / 2 : ℝ) (1 / 2) := by
  have h₁ := Complex.neg_pi_lt_arg ((w - q.endCenter) / q.endScale)
  have h₂ := Complex.arg_le_pi ((w - q.endCenter) / q.endScale)
  rw [im_endCoord, mem_Ico, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- A point of the closed annulus `2 exp (2πr) ≤ ‖w‖ ≤ 2 exp (2πR)` is the image of a point with
`-R ≤ s ≤ -r` and `t ∈ [-1/2, 1/2)` on the output end. -/
theorem exists_cylindricalEndLift_inf_eq {r R : ℝ} {w : ℂ}
    (h₁ : 2 * Real.exp (2 * π * r) ≤ ‖w‖) (h₂ : ‖w‖ ≤ 2 * Real.exp (2 * π * R)) :
    ∃ z : ℂ, z.re ∈ Icc (-R) (-r) ∧ z.im ∈ Ico (-1 / 2 : ℝ) (1 / 2) ∧
      inf.cylindricalEndLift z = w := by
  have hw₀ : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) h₁
  have hw : w ≠ inf.endCenter := by
    rw [endCenter_inf]
    exact norm_pos_iff.1 hw₀
  refine ⟨inf.endCoord w, ⟨?_, ?_⟩, inf.im_endCoord_mem_Ico w, inf.cylindricalEndLift_endCoord hw⟩
  · rw [re_endCoord, endCenter_inf, endScale_inf, sub_zero, norm_div, Complex.norm_ofNat,
      neg_div, neg_le_neg_iff, div_le_iff₀ Real.two_pi_pos,
      Real.log_le_iff_le_exp (by positivity), div_le_iff₀ two_pos, mul_comm R]
    linarith
  · rw [re_endCoord, endCenter_inf, endScale_inf, sub_zero, norm_div, Complex.norm_ofNat,
      neg_div, neg_le_neg_iff, le_div_iff₀ Real.two_pi_pos,
      Real.le_log_iff_exp_le (by positivity), le_div_iff₀ two_pos, mul_comm r]
    linarith

/-- An end lift is injective on every horizontal strip `t₀ ≤ Im z < t₀ + 1` of height one: two
points with the same image differ by an integer multiple of `i`. -/
theorem injOn_cylindricalEndLift (q : Puncture) (t₀ : ℝ) :
    InjOn q.cylindricalEndLift {z | z.im ∈ Ico t₀ (t₀ + 1)} :=
  TauCeti.Complex.injOn_of_exists_eq_add_intCast_mul_I
    (fun z _ ↦ q.exists_endCoord_cylindricalEndLift z) fun _ ha _ hb ↦ by
      simp only [mem_ofPred_eq, mem_Ico] at ha hb
      exact ⟨by linarith, by linarith⟩

/-- The longitudinal coordinate is smooth away from the center of the end. -/
theorem contDiffAt_re_endCoord (q : Puncture) {w : ℂ} (hw : w ≠ q.endCenter)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (fun w => (q.endCoord w).re) w := by
  simp_rw [re_endCoord]
  have h₀ : (w - q.endCenter) / q.endScale ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hw) q.endScale_ne_zero
  have hu : ContDiffAt ℝ n (fun w : ℂ => (w - q.endCenter) / q.endScale) w :=
    (contDiffAt_id.sub contDiffAt_const).div_const _
  exact ((hu.norm ℝ h₀).log (norm_ne_zero_iff.2 h₀)).neg.div_const _

/-- The signed longitudinal coordinate of an end is continuous on the thrice-punctured sphere. -/
theorem continuous_endSign_mul_re_endCoord (q : Puncture) :
    Continuous fun w : ThricePuncturedSphere ↦ q.endSign * (q.endCoord (w : ℂ)).re :=
  continuous_const.mul <| continuous_iff_continuousAt.2 fun w ↦
    ContinuousAt.comp (g := fun z : ℂ ↦ (q.endCoord z).re)
      (q.contDiffAt_re_endCoord (ne_endCenter w.property q) (n := 0)).continuousAt
      continuous_subtypeVal.continuousAt

section Periodic

variable {E G M E' G' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {I' : ModelWithCorners ℝ E' G'} [TopologicalSpace F] [ChartedSpace G' F]

/-- A smooth family `f t x` of period one in `t`, evaluated at the angular coordinate of an end,
is smooth away from the center of the end, jointly with the parameter `x` in a manifold. The
angular coordinate itself jumps by `1` across a ray; periodicity removes the jump. -/
theorem contMDiffAt_comp_im_endCoord (q : Puncture) {n : WithTop ℕ∞} {f : ℝ → M → F}
    (hf : Function.Periodic f 1)
    (hfs : ContMDiff (𝓘(ℝ, ℝ).prod I) I' n (Function.uncurry f)) {w : ℂ}
    (hw : w ≠ q.endCenter) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) I' n (fun p : ℂ × M => f (q.endCoord p.1).im p.2)
      (w, x) := by
  set u : ℂ → ℂ := fun w => (w - q.endCenter) / q.endScale
  have hu : ContDiffAt ℝ n u w := (contDiffAt_id.sub contDiffAt_const).div_const _
  have h₀ : u w ≠ 0 := div_ne_zero (sub_ne_zero.2 hw) q.endScale_ne_zero
  -- Evaluating `f` at a function of `w` that is smooth at `w` gives a smooth function.
  have hcomp (g : ℂ → ℝ) (hg : ContDiffAt ℝ n g w) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod I) I' n (fun p : ℂ × M => f (g p.1) p.2) (w, x) :=
    hfs.contMDiffAt.comp (I' := 𝓘(ℝ, ℝ).prod I) (w, x)
      ((hg.contMDiffAt.comp (w, x) contMDiffAt_fst).prodMk contMDiffAt_snd)
  -- The angular coordinate of a smooth function is smooth where it takes slit-plane values.
  have hlog (g : ℂ → ℂ) (hg : ContDiffAt ℝ n g w) (h : g w ∈ Complex.slitPlane) :
      ContDiffAt ℝ n (fun w => -(Complex.log (g w)).im / (2 * π)) w :=
    (Complex.imCLM.contDiff.contDiffAt.comp w
      (((Complex.contDiffAt_log h).restrict_scalars ℝ).comp w hg)).neg.div_const _
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane h₀ with h | h
  · refine hcomp (fun w => (q.endCoord w).im) ?_
    simp_rw [im_endCoord, ← Complex.log_im]
    exact hlog u hu h
  · -- Near the ray where the angular coordinate jumps, compare with the argument of `-u`.
    refine (hcomp _ ((hlog (fun w => -u w) hu.neg h).add
      (contDiffAt_const (c := (1 / 2 : ℝ))))).congr_of_eventuallyEq ?_
    have hne : ∀ᶠ p : ℂ × M in nhds (w, x), u p.1 ≠ 0 :=
      (hu.continuousAt.comp (f := Prod.fst) (x := (w, x)) continuousAt_fst).eventually_ne h₀
    filter_upwards [hne] with p hp
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Complex.arg_neg_coe_angle hp)
    have hπ : π ≠ 0 := Real.pi_ne_zero
    simp only [im_endCoord, Complex.log_im]
    rw [← hf.int_mul k (-Complex.arg (-u p.1) / (2 * π) + 1 / 2)]
    congr 1
    field_simp
    linarith

end Periodic

/-- The angular one-form `dt` of an end, as a covector at `w`: `v ↦ Im (v / (-2π (w - c_q)))`,
the imaginary part of the differential of the end coordinate. -/
def endAngularForm (q : Puncture) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - q.endCenter)))⁻¹

@[simp]
theorem endAngularForm_apply (q : Puncture) (w v : ℂ) :
    q.endAngularForm w v = ((-(2 * π * (w - q.endCenter)))⁻¹ * v).im :=
  (rfl)

/-- The angular form pulls back to `dt` along the end lift: it sends the image `φ'(z) v` of a
tangent vector `v` of the cylinder to `Im v`. -/
theorem endAngularForm_cylindricalEndLift (q : Puncture) (z v : ℂ) :
    q.endAngularForm (q.cylindricalEndLift z) (deriv q.cylindricalEndLift z * v) = v.im := by
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [endAngularForm_apply, deriv_cylindricalEndLift, ← mul_assoc,
    inv_mul_cancel₀ (by simp [hπ, q.cylindricalEndLift_sub_endCenter_ne_zero z]), one_mul]

/-- **The differential of the longitudinal coordinate.** Away from the center of the end, the
longitudinal coordinate `s = Re ζ_q` has derivative `v ↦ Re (v / (-2π (w - c_q)))`, the real part
of the differential of the end coordinate, whose imaginary part is the angular form
(`Puncture.endAngularForm`). -/
theorem hasFDerivAt_re_endCoord (q : Puncture) {w : ℂ} (hw : w ≠ q.endCenter) :
    HasFDerivAt (fun w ↦ (q.endCoord w).re)
      (Complex.reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (-(2 * π * (w - q.endCenter)))⁻¹) w := by
  have hb := q.endScale_ne_zero
  have hu0 : (w - q.endCenter) / q.endScale ≠ 0 := div_ne_zero (sub_ne_zero.2 hw) hb
  -- Up to a sign `σ` placing `σ (w - c_q) / b_q` on the slit plane, the longitudinal coordinate
  -- is the real part of the holomorphic function `-log (σ (w - c_q) / b_q) / 2π`.
  obtain ⟨σ, hσ, hσu⟩ :
      ∃ σ : ℂ, ‖σ‖ = 1 ∧ σ * ((w - q.endCenter) / q.endScale) ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hu0 with h | h
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨-1, by simp, by simpa using h⟩
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have heq : (fun w ↦ (q.endCoord w).re) =
      fun w ↦ (-Complex.log (σ * ((w - q.endCenter) / q.endScale)) / (2 * π)).re := by
    funext w'
    rw [re_endCoord, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.div_ofReal_re,
      Complex.neg_re, Complex.log_re, norm_mul, hσ, one_mul]
  have hd := ((((hasDerivAt_id w).sub_const q.endCenter).div_const q.endScale).const_mul σ).clog
    hσu |>.neg.div_const (2 * π : ℂ)
  rw [heq]
  refine (Complex.reCLM.hasFDerivAt.comp w (hd.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hwc : w - q.endCenter ≠ 0 := sub_ne_zero.2 hw
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Complex.reCLM_apply, ContinuousLinearMap.mul_apply', id_eq]
  congr 1
  field_simp

/-- The angular form is smooth away from the center of the end. -/
theorem contDiffAt_endAngularForm (q : Puncture) {w : ℂ} (hw : w ≠ q.endCenter)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n q.endAngularForm w := by
  have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h : ContDiffAt ℂ n (fun w : ℂ => (-(2 * π * (w - q.endCenter)))⁻¹) w :=
    (by fun_prop : ContDiffAt ℂ n (fun w : ℂ => -(2 * π * (w - q.endCenter))) w).inv
      (by simp [hπ, sub_eq_zero, hw])
  exact contDiffAt_const.clm_comp
    ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contDiffAt.comp w (h.restrict_scalars ℝ))

/-- A point of an end with positive signed longitudinal coordinate lies in the standard punctured
neighborhood of the puncture. -/
theorem exists_mem_neighborhood_cylindricalEndLift (q : Puncture) {z : ℂ}
    (hz : 0 < q.endSign * z.re) :
    ∃ p ∈ q.neighborhood, (p : ℂ) = q.cylindricalEndLift z := by
  cases q
  · refine ⟨_, (zero.cylindricalEnd
      (⟨z.re, by simpa using hz⟩, (z.im : AddCircle (1 : ℝ)))).property, ?_⟩
    rw [coe_cylindricalEnd_apply_mk zero (by decide)]
    simp [Complex.re_add_im]
  · refine ⟨_, (one.cylindricalEnd
      (⟨z.re, by simpa using hz⟩, (z.im : AddCircle (1 : ℝ)))).property, ?_⟩
    rw [coe_cylindricalEnd_apply_mk one (by decide)]
    simp [Complex.re_add_im]
  · refine ⟨_, (negativeEnd
      (⟨z.re, by simpa using hz⟩, (z.im : AddCircle (1 : ℝ)))).property, ?_⟩
    rw [coe_negativeEnd_apply_mk]
    simp [Complex.re_add_im]

/-- **The end lift slightly beyond height `0`.** The end lift of `q` stays in the thrice-punctured
sphere on the half-plane `2π (±Re z) > -log 2`, which contains the circle at height `0` of the end:
on the input ends it stays within distance `exp (-2π Re z) / 2 < 1` of the centre `0` or `1` of the
end, and on the output end at distance `2 exp (-2π Re z) > 1` from `0`, so it never meets the other
puncture. -/
theorem cylindricalEndLift_ne_zero_and_ne_one_of_neg_log_two_lt (q : Puncture) {z : ℂ}
    (hz : -Real.log 2 < 2 * π * (q.endSign * z.re)) :
    q.cylindricalEndLift z ≠ 0 ∧ q.cylindricalEndLift z ≠ 1 := by
  have he : Complex.exp (-(2 * (π : ℂ)) * z) ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖Complex.exp (-(2 * (π : ℂ)) * z)‖ = Real.exp (-(2 * π * z.re)) := by
    rw [Complex.norm_exp, re_neg_two_pi_mul, neg_mul]
  -- The bound on the input ends, where `±Re z = Re z`, and on the output end, where it is `-Re z`.
  have hlt (h : -Real.log 2 < 2 * π * z.re) : ‖Complex.exp (-(2 * (π : ℂ)) * z)‖ < 2 := by
    rw [hn]
    exact (Real.exp_lt_exp.2 (by linarith)).trans_eq (Real.exp_log two_pos)
  have hgt (h : -Real.log 2 < 2 * π * -z.re) : 2⁻¹ < ‖Complex.exp (-(2 * (π : ℂ)) * z)‖ := by
    have h2 : Real.exp (-Real.log 2) = 2⁻¹ := by rw [Real.exp_neg, Real.exp_log two_pos]
    rw [hn, ← h2]
    exact Real.exp_lt_exp.2 (by linarith)
  cases q with
  | zero =>
    simp only [endSign_zero, one_mul] at hz
    have h₂ := hlt hz
    rw [cylindricalEndLift_zero]
    refine ⟨div_ne_zero he two_ne_zero, fun h ↦ ?_⟩
    rw [div_eq_one_iff_eq two_ne_zero] at h
    rw [h] at h₂
    norm_num at h₂
  | one =>
    simp only [endSign_one, one_mul] at hz
    have h₂ := hlt hz
    rw [cylindricalEndLift_one]
    refine ⟨fun h ↦ ?_, fun h ↦ he ?_⟩
    · rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq two_ne_zero] at h
      rw [h] at h₂
      norm_num at h₂
    · rw [sub_eq_self, div_eq_zero_iff] at h
      exact h.resolve_right two_ne_zero
  | inf =>
    simp only [endSign_inf, neg_one_mul] at hz
    have h₂ := hgt hz
    rw [cylindricalEndLift_inf]
    refine ⟨mul_ne_zero two_ne_zero he, fun h ↦ ?_⟩
    have h' := congrArg norm h
    rw [norm_mul, norm_one, Complex.norm_ofNat] at h'
    linarith

/-- A point of an end with positive signed longitudinal coordinate lies in the thrice-punctured
sphere: it is neither `0` nor `1`. -/
theorem cylindricalEndLift_ne_zero_and_ne_one (q : Puncture) {z : ℂ}
    (hz : 0 < q.endSign * z.re) :
    q.cylindricalEndLift z ≠ 0 ∧ q.cylindricalEndLift z ≠ 1 :=
  q.cylindricalEndLift_ne_zero_and_ne_one_of_neg_log_two_lt (by
    nlinarith [Real.log_pos one_lt_two, Real.pi_pos])

/-- A point with positive signed longitudinal coordinate on an end lies in the thrice-punctured
sphere: it is neither `0` nor `1`. -/
theorem ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (q : Puncture) {w : ℂ}
    (h : 0 < q.endSign * (q.endCoord w).re) : w ≠ 0 ∧ w ≠ 1 := by
  have hw : w ≠ q.endCenter := q.ne_endCenter_of_endSign_mul_re_endCoord_pos h
  rw [← q.cylindricalEndLift_endCoord hw]
  exact q.cylindricalEndLift_ne_zero_and_ne_one h

/-- Distinct ends have disjoint images on their parts with positive signed longitudinal
coordinate. -/
theorem cylindricalEndLift_ne_cylindricalEndLift {q r : Puncture} (hqr : q ≠ r) {z z' : ℂ}
    (hz : 0 < q.endSign * z.re) (hz' : 0 < r.endSign * z'.re) :
    q.cylindricalEndLift z ≠ r.cylindricalEndLift z' := by
  obtain ⟨p, hp, hpz⟩ := q.exists_mem_neighborhood_cylindricalEndLift hz
  obtain ⟨p', hp', hpz'⟩ := r.exists_mem_neighborhood_cylindricalEndLift hz'
  intro h
  obtain rfl : p = p' := Subtype.ext (hpz.trans (h.trans hpz'.symm))
  exact Set.disjoint_left.1 (pairwise_disjoint_neighborhood hqr) hp hp'

/-- A point with positive signed longitudinal coordinate on one end has nonpositive signed
longitudinal coordinate on every other end. -/
theorem endSign_mul_re_endCoord_nonpos {q r : Puncture} (hqr : q ≠ r) {w : ℂ}
    (h : 0 < q.endSign * (q.endCoord w).re) : r.endSign * (r.endCoord w).re ≤ 0 := by
  by_contra! h'
  have hq : w ≠ q.endCenter := q.ne_endCenter_of_endSign_mul_re_endCoord_pos h
  have hr : w ≠ r.endCenter := r.ne_endCenter_of_endSign_mul_re_endCoord_pos h'
  exact cylindricalEndLift_ne_cylindricalEndLift hqr h h'
    ((q.cylindricalEndLift_endCoord hq).trans (r.cylindricalEndLift_endCoord hr).symm)

/-- The finite puncture other than `c_q` lies on the part `s < 0` of the end `q`. -/
theorem re_endCoord_lt_zero (hq : q ≠ inf) {v : ℂ} (hv : v = 0 ∨ v = 1)
    (hvq : v ≠ q.endCenter) : (q.endCoord v).re < 0 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  cases q
  · rcases hv with rfl | rfl
    · simp at hvq
    · rw [re_endCoord]
      norm_num
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hlog) Real.two_pi_pos
  · rcases hv with rfl | rfl
    · rw [re_endCoord]
      norm_num
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hlog) Real.two_pi_pos
    · simp at hvq
  · exact absurd rfl hq

/-- The longitudinal coordinate of an end, in the real coordinates `ℝ × ℝ ≃ ℂ`, is measurable. -/
theorem measurable_re_endCoord (q : Puncture) :
    Measurable fun z : ℝ × ℝ ↦ (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  simp_rw [re_endCoord]
  exact (Real.measurable_log.comp (by fun_prop : Continuous fun z : ℝ × ℝ ↦
    ‖(Complex.equivRealProdCLM.symm z - q.endCenter) / q.endScale‖).measurable).neg.div_const _

end TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.ThricePuncturedSphere

open Puncture

/-- The truncation `S_R` of the thrice-punctured sphere `S = ℂ ∖ {0, 1}`: the points of `S` at
which the signed longitudinal coordinate `±s` of every end is at most `R`. It is `S` with the
parts `±s > R` of its three cylindrical ends removed, and it is compact
(`TauCeti.ThricePuncturedSphere.isCompact_truncation`). -/
def truncation (R : ℝ) : Set ℂ :=
  {w | w ≠ 0 ∧ w ≠ 1 ∧ ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ R}

@[simp]
theorem mem_truncation {R : ℝ} {w : ℂ} :
    w ∈ truncation R ↔ w ≠ 0 ∧ w ≠ 1 ∧ ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ R :=
  Iff.rfl

/-- For `R > 0`, the boundary circle `±s = R` of each end lies in the truncation `S_R`. -/
theorem cylindricalEndLift_mem_truncation (r : Puncture) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    r.cylindricalEndLift (↑(r.endSign * R) + ↑t * Complex.I) ∈ truncation R := by
  have hr : r.endSign * (r.endCoord (r.cylindricalEndLift (↑(r.endSign * R) + ↑t * Complex.I))).re
      = R := by
    simp [← mul_assoc]
  have hpos := hr ▸ hR
  refine ⟨(r.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos hpos).1,
    (r.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos hpos).2, fun q ↦ ?_⟩
  rcases eq_or_ne r q with rfl | hrq
  · exact hr.le
  · exact (endSign_mul_re_endCoord_nonpos hrq hpos).trans hR.le

/-- The truncation lies in the thrice-punctured sphere `ℂ ∖ {0, 1}`. -/
theorem truncation_subset (R : ℝ) : truncation R ⊆ {w | w ≠ 0 ∧ w ≠ 1} :=
  fun _ hw => ⟨hw.1, hw.2.1⟩

/-- A point of norm greater than `1` lies in the thrice-punctured sphere: it is neither `0` nor
`1`. -/
theorem ne_zero_and_ne_one_of_one_lt_norm {w : ℂ} (h : 1 < ‖w‖) : w ≠ 0 ∧ w ≠ 1 :=
  ⟨by rintro rfl; norm_num at h, by rintro rfl; norm_num at h⟩

/-- The truncation of the thrice-punctured sphere `S = ℂ ∖ {0, 1}` at the heights `R q`: the points
of `S` at which the signed longitudinal coordinate `±s` of each end `q` is at most `R q`. For
equal heights it is the truncation `S_R` (`truncationAt_const`); with a smaller height on one end
it is the part of `S_R` cut short along a circle of that end (`truncation_inter_eq_truncationAt`),
the shape of a pair of pants glued into a larger surface along that end. -/
def truncationAt (R : Puncture → ℝ) : Set ℂ :=
  {w | w ≠ 0 ∧ w ≠ 1 ∧ ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ R q}

@[simp]
theorem mem_truncationAt {R : Puncture → ℝ} {w : ℂ} :
    w ∈ truncationAt R ↔ w ≠ 0 ∧ w ≠ 1 ∧ ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ R q :=
  Iff.rfl

/-- The truncation at equal heights `R` is the truncation `S_R`. -/
@[simp]
theorem truncationAt_const (R : ℝ) : truncationAt (fun _ ↦ R) = truncation R := by
  ext w
  simp

/-- Cutting the truncation `S_R` along the circle `±s = c` of the end `q`, for `c ≤ R`, gives the
truncation at the height `c` on `q` and `R` on the other two ends. -/
theorem truncation_inter_eq_truncationAt (q : Puncture) {c R : ℝ} (hcR : c ≤ R) :
    truncation R ∩ {w | q.endSign * (q.endCoord w).re ≤ c} =
      truncationAt (Function.update (fun _ ↦ R) q c) := by
  ext w
  simp only [mem_inter_iff, mem_truncation, mem_ofPred_eq, mem_truncationAt]
  constructor
  · rintro ⟨⟨h₀, h₁, hR⟩, hc⟩
    refine ⟨h₀, h₁, fun r ↦ ?_⟩
    rcases eq_or_ne r q with rfl | hr
    · simpa using hc
    · simpa [hr] using hR r
  · rintro ⟨h₀, h₁, h⟩
    refine ⟨⟨h₀, h₁, fun r ↦ ?_⟩, by simpa using h q⟩
    rcases eq_or_ne r q with rfl | hr
    · exact (by simpa using h r : r.endSign * (r.endCoord w).re ≤ c).trans hcR
    · simpa [hr] using h r

/-- The truncation at heights `R` is cut out by norm inequalities: it is the closed disc
`‖w‖ ≤ 2 exp (2π R_∞)` with the open discs of radius `exp (-2π R₀) / 2` about `0` and
`exp (-2π R₁) / 2` about `1` removed. -/
theorem truncationAt_eq (R : Puncture → ℝ) :
    truncationAt R = {w | Real.exp (-(2 * π * R zero)) / 2 ≤ ‖w‖} ∩
      {w | Real.exp (-(2 * π * R one)) / 2 ≤ ‖w - 1‖} ∩
        Metric.closedBall 0 (2 * Real.exp (2 * π * R inf)) := by
  ext w
  simp only [mem_truncationAt, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall,
    dist_zero_right]
  -- The longitudinal coordinates of the three ends, in terms of norms.
  have h₀ (hw : w ≠ 0) : zero.endSign * (zero.endCoord w).re ≤ R zero ↔
      Real.exp (-(2 * π * R zero)) / 2 ≤ ‖w‖ := by
    rw [endSign_zero, one_mul, re_endCoord, endCenter_zero, endScale_zero, sub_zero,
      Real.neg_log_div_le_iff (by simpa using hw) (by positivity), div_le_iff₀ two_pos]
    simp [mul_comm]
  have h₁ (hw : w ≠ 1) : one.endSign * (one.endCoord w).re ≤ R one ↔
      Real.exp (-(2 * π * R one)) / 2 ≤ ‖w - 1‖ := by
    rw [endSign_one, one_mul, re_endCoord, endCenter_one, endScale_one,
      Real.neg_log_div_le_iff (by simpa [sub_eq_zero] using hw) (by positivity),
      div_le_iff₀ two_pos]
    simp [mul_comm]
  have h₂ (hw : w ≠ 0) : inf.endSign * (inf.endCoord w).re ≤ R inf ↔
      ‖w‖ ≤ 2 * Real.exp (2 * π * R inf) := by
    rw [endSign_inf, neg_one_mul, re_endCoord, endCenter_inf, endScale_inf, sub_zero,
      neg_div, neg_neg, Real.log_div_le_iff (by simpa using hw) (by positivity)]
    simp only [norm_div, Complex.norm_ofNat]
    rw [div_le_iff₀ two_pos, mul_comm]
  constructor
  · rintro ⟨hw₀, hw₁, h⟩
    exact ⟨⟨(h₀ hw₀).1 (h zero), (h₁ hw₁).1 (h one)⟩, (h₂ hw₀).1 (h inf)⟩
  · rintro ⟨⟨ha, hb⟩, hc⟩
    have hw₀ : w ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at ha
      linarith [Real.exp_pos (-(2 * π * R zero))]
    have hw₁ : w ≠ 1 := by
      rintro rfl
      simp only [sub_self, norm_zero] at hb
      linarith [Real.exp_pos (-(2 * π * R one))]
    refine ⟨hw₀, hw₁, fun q => ?_⟩
    cases q
    exacts [(h₀ hw₀).2 ha, (h₁ hw₁).2 hb, (h₂ hw₀).2 hc]

/-- The truncation is cut out by norm inequalities: it is the closed annulus
`exp (-2πR) / 2 ≤ ‖w‖ ≤ 2 exp (2πR)` with the open disc of radius `exp (-2πR) / 2` about `1`
removed. -/
theorem truncation_eq (R : ℝ) :
    truncation R = {w | Real.exp (-(2 * π * R)) / 2 ≤ ‖w‖} ∩
      {w | Real.exp (-(2 * π * R)) / 2 ≤ ‖w - 1‖} ∩
        Metric.closedBall 0 (2 * Real.exp (2 * π * R)) := by
  rw [← truncationAt_const, truncationAt_eq]

/-- **Membership in the truncation `S₀`.** A point lies in `S₀` exactly when it is at distance at
least `1/2` from both inputs `0` and `1` and at distance at most `2` from `0`. -/
theorem mem_truncation_zero_iff {w : ℂ} :
    w ∈ truncation 0 ↔ 1 / 2 ≤ ‖w‖ ∧ 1 / 2 ≤ ‖w - 1‖ ∧ ‖w‖ ≤ 2 := by
  rw [truncation_eq]
  simp [and_assoc]

/-- The disc of radius `1 / 2` about `-1` lies in the truncation `S₀`. -/
theorem ball_subset_truncation_zero : Metric.ball (-1 : ℂ) (1 / 2) ⊆ truncation 0 := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
  have h₁ := norm_sub_le (w + 1) w
  have h₂ := norm_sub_le (w + 1) (w - 1)
  have h₃ := norm_sub_le (w + 1) 1
  rw [add_sub_cancel_left, norm_one] at h₁
  rw [show w + 1 - (w - 1) = 2 by ring, Complex.norm_two] at h₂
  rw [add_sub_cancel_right, norm_one] at h₃
  exact mem_truncation_zero_iff.2 ⟨by linarith, by linarith, by linarith⟩

/-- For `R ≥ 0`, the truncation `S_R` is the truncation `S₀` together with the annuli of the three
ends between the heights `0` and `R`. -/
theorem truncation_eq_union {R : ℝ} (hR : 0 ≤ R) :
    truncation R = ((truncation 0 ∪ {w | 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * Real.exp (2 * π * R)}) ∪
      {w | Real.exp (-(2 * π * R)) / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / 2}) ∪
        {w | Real.exp (-(2 * π * R)) / 2 ≤ ‖w - 1‖ ∧ ‖w - 1‖ ≤ 1 / 2} := by
  have he : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have he' : 1 ≤ Real.exp (2 * π * R) := Real.one_le_exp_iff.2 (by nlinarith [Real.pi_pos])
  ext w
  have h₁ : ‖w‖ - 1 ≤ ‖w - 1‖ := by simpa using norm_sub_norm_le w 1
  have h₂ : 1 - ‖w‖ ≤ ‖w - 1‖ := by simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) w
  simp only [truncation_eq, mul_zero, neg_zero, Real.exp_zero, mul_one, mem_union, mem_inter_iff,
    mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    by_cases h₃ : 2 < ‖w‖
    · exact .inl (.inl (.inr ⟨h₃.le, hc⟩))
    by_cases h₄ : ‖w‖ < 1 / 2
    · exact .inl (.inr ⟨ha, h₄.le⟩)
    by_cases h₅ : ‖w - 1‖ < 1 / 2
    · exact .inr ⟨hb, h₅.le⟩
    exact .inl (.inl (.inl ⟨⟨by linarith, by linarith⟩, by linarith⟩))
  · rintro (((⟨⟨ha, hb⟩, hc⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) | ⟨ha, hb⟩)
    · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, hb⟩
    · exact ⟨⟨ha, by linarith⟩, by linarith⟩
    · exact ⟨⟨by linarith, ha⟩, by linarith⟩

/-- The points of the disc `‖w‖ ≤ 2 exp (2πR)` outside the truncation `S_R` lie in the open disc
`‖w‖ < 2 exp (2π)`: for `R ≥ 0` they are within `exp (-2πR) / 2 ≤ 1 / 2` of `0` or `1`, and for
`R < 0` the disc is already smaller. -/
theorem closedBall_sdiff_truncation_subset_ball {R : ℝ} :
    Metric.closedBall 0 (2 * Real.exp (2 * π * R)) \ truncation R ⊆
      Metric.ball 0 (2 * Real.exp (2 * π)) := by
  rintro w ⟨hwD, hwT⟩
  rw [mem_ball_zero_iff]
  rcases lt_or_ge R 0 with hR | hR
  · have := Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos] : 2 * π * R < 2 * π)
    rw [Metric.mem_closedBall, dist_zero_right] at hwD
    linarith
  have he : Real.exp (-(2 * π * R)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h1 : 1 ≤ Real.exp (2 * π) := Real.one_le_exp (by positivity)
  rw [truncation_eq] at hwT
  have hnorm := norm_sub_norm_le w 1
  rw [norm_one] at hnorm
  by_cases h₀ : Real.exp (-(2 * π * R)) / 2 ≤ ‖w‖
  · have h₁ : ‖w - 1‖ < Real.exp (-(2 * π * R)) / 2 := by
      by_contra! h
      exact hwT ⟨⟨h₀, h⟩, hwD⟩
    linarith
  · linarith

/-- The truncation `S_R` lies in the closed annulus `exp (-2πR) / 2 ≤ ‖w‖ ≤ 2 exp (2πR)`. -/
theorem truncation_subset_closedBall_sdiff_ball (R : ℝ) :
    truncation R ⊆ Metric.closedBall 0 (2 * Real.exp (2 * π * R)) \
      Metric.ball 0 (Real.exp (-(2 * π * R)) / 2) :=
  fun w hw => by
    rw [truncation_eq] at hw
    exact ⟨hw.2, fun h => (not_le.2 (mem_ball_zero_iff.1 h)) hw.1.1⟩

/-- The points of the closed annulus `exp (-2πR) / 2 ≤ ‖w‖ ≤ 2 exp (2πR)` outside the truncation
`S_R` lie in the open disc of radius `exp (-2πR) / 2` about `1`. -/
theorem closedBall_sdiff_ball_sdiff_truncation_subset_ball (R : ℝ) :
    (Metric.closedBall 0 (2 * Real.exp (2 * π * R)) \
        Metric.ball 0 (Real.exp (-(2 * π * R)) / 2)) \ truncation R ⊆
      Metric.ball 1 (Real.exp (-(2 * π * R)) / 2) := by
  rintro w ⟨⟨hwB, hwb⟩, hwT⟩
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra! h
  rw [truncation_eq] at hwT
  exact hwT ⟨⟨not_lt.1 fun h' => hwb (mem_ball_zero_iff.2 h'), h⟩, hwB⟩

/-- The truncation at heights `R` is compact. -/
theorem isCompact_truncationAt (R : Puncture → ℝ) : IsCompact (truncationAt R) := by
  rw [truncationAt_eq]
  exact (isCompact_closedBall _ _).inter_left
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))))

/-- The truncation of the thrice-punctured sphere is compact. -/
theorem isCompact_truncation (R : ℝ) : IsCompact (truncation R) :=
  truncationAt_const R ▸ isCompact_truncationAt fun _ ↦ R

/-- The truncation `S_R` of the thrice-punctured sphere is measurable in the real coordinates. -/
theorem measurableSet_preimage_truncation (R : ℝ) :
    MeasurableSet (Complex.equivRealProdCLM.symm ⁻¹' truncation R) :=
  (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
    (isCompact_truncation R)).isClosed.measurableSet

/-- The part `±s ≤ c` of the end `q` of the truncation `S_R` is measurable in the real
coordinates. -/
theorem measurableSet_preimage_truncation_inter (q : Puncture) (R c : ℝ) :
    MeasurableSet (Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
      {z | q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c}) :=
  (measurableSet_preimage_truncation R).inter
    (measurableSet_le ((measurable_re_endCoord q).const_mul _) measurable_const)

/-- The truncations of the thrice-punctured sphere increase with the cutoff. -/
theorem truncation_mono : Monotone truncation := fun _ _ hRR' _ hw =>
  ⟨hw.1, hw.2.1, fun q => (hw.2.2 q).trans hRR'⟩

/-- For `R ≤ R'`, the points of norm greater than `2 exp (2πR')` lie outside the truncation
`S_R`. -/
theorem notMem_truncation_of_lt_norm {R R' : ℝ} (hR : R ≤ R') {w : ℂ}
    (hw : 2 * Real.exp (2 * π * R') < ‖w‖) : w ∉ truncation R := fun hmem => by
  have h := (truncation_subset_closedBall_sdiff_ball _ (truncation_mono hR hmem)).1
  rw [Metric.mem_closedBall, dist_zero_right] at h
  linarith

/-- The poles `0` and `1` lie outside every truncation. -/
theorem notMem_truncation_of_eq_zero_or_eq_one {c : ℂ} (hc : c = 0 ∨ c = 1) (R : ℝ) :
    c ∉ truncation R := fun h => by
  obtain ⟨h₀, h₁, -⟩ := mem_truncation.1 h
  rcases hc with rfl | rfl
  exacts [h₀ rfl, h₁ rfl]

/-- Near a pole `c ∈ {0, 1}` and a cutoff `R₀`, the points lie outside the truncations `S_R`,
locally uniformly in the cutoff `R`. -/
theorem eventually_notMem_truncation {c : ℂ} (hc : c = 0 ∨ c = 1) (R₀ : ℝ) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 (c, R₀), p.1 ∉ truncation p.2 := by
  have hR : ∀ᶠ p : ℂ × ℝ in 𝓝 (c, R₀), p.2 < R₀ + 1 :=
    continuous_snd.continuousAt.eventually (gt_mem_nhds (lt_add_one R₀))
  have hw : ∀ᶠ p : ℂ × ℝ in 𝓝 (c, R₀), p.1 ∉ truncation (R₀ + 1) :=
    continuous_fst.continuousAt.eventually ((isCompact_truncation _).isClosed.isOpen_compl.mem_nhds
      (notMem_truncation_of_eq_zero_or_eq_one hc _))
  filter_upwards [hR, hw] with p hpR hpw h
  exact hpw (truncation_mono hpR.le h)

/-- An open set on which the signed longitudinal coordinate `±s` of every end is at most `R` lies
in the truncation `S_R`: it avoids the poles `0` and `1`, near which some `±s` exceeds `R`. -/
theorem subset_truncation_of_isOpen {U : Set ℂ} (hU : IsOpen U) {R : ℝ}
    (h : ∀ w ∈ U, ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ R) : U ⊆ truncation R :=
  (((dense_compl_singleton (0 : ℂ)).sdiff_singleton 1).open_subset_closure_inter hU).trans <|
    closure_minimal (fun w ⟨hwU, hw₀, hw₁⟩ ↦ mem_truncation.2 ⟨hw₀, hw₁, h w hwU⟩)
      (isCompact_truncation R).isClosed

/-- The truncations exhaust the thrice-punctured sphere `S = ℂ ∖ {0, 1}`. -/
theorem iUnion_truncation : ⋃ R, truncation R = {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
  ext w
  simp only [mem_iUnion, mem_truncation, mem_ofPred_eq]
  constructor
  · rintro ⟨R, h₀, h₁, -⟩
    exact ⟨h₀, h₁⟩
  · rintro ⟨h₀, h₁⟩
    obtain ⟨R, hR⟩ := Finite.bddAbove_range fun q : Puncture => q.endSign * (q.endCoord w).re
    exact ⟨R, h₀, h₁, fun q => hR ⟨q, rfl⟩⟩

/-- A point of `S` whose three signed longitudinal coordinates are `< R` is an interior point of
the truncation `S_R`. -/
theorem mem_interior_truncation {R : ℝ} {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1)
    (h : ∀ q : Puncture, q.endSign * (q.endCoord w).re < R) : w ∈ interior (truncation R) := by
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [isOpen_ne.mem_nhds hw.1, isOpen_ne.mem_nhds hw.2,
    Filter.eventually_all.2 fun q : Puncture =>
      ((q.contDiffAt_re_endCoord (ne_endCenter hw q) (n := 0)).continuousAt.const_mul
        q.endSign).eventually (gt_mem_nhds (h q))] with w' h₀ h₁ hq
  exact ⟨h₀, h₁, fun q => (hq q).le⟩

/-- A truncation `S_{R'}` at a smaller height `R' < R` lies in the interior of the truncation
`S_R`. -/
theorem truncation_subset_interior_truncation {R' R : ℝ} (h : R' < R) :
    truncation R' ⊆ interior (truncation R) := fun w hw => by
  have hw' := mem_truncation.1 hw
  exact mem_interior_truncation ⟨hw'.1, hw'.2.1⟩ fun q => (hw'.2.2 q).trans_lt h

/-- Every compact subset of the thrice-punctured sphere `S` lies in the interior of a
truncation `S_R`. -/
theorem exists_subset_interior_truncation {C : Set ℂ} (hC : IsCompact C)
    (hCS : C ⊆ {w : ℂ | w ≠ 0 ∧ w ≠ 1}) : ∃ R : ℝ, C ⊆ interior (truncation R) := by
  have hcover : C ⊆ ⋃ n : ℕ, interior (truncation n) := fun w hw => by
    obtain ⟨R, hR⟩ := mem_iUnion.1 (iUnion_truncation.symm ▸ hCS hw : w ∈ ⋃ R, truncation R)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    exact mem_iUnion.2 ⟨n, mem_interior_truncation (hCS hw) fun q => (hR.2.2 q).trans_lt hn⟩
  obtain ⟨n, hn⟩ := hC.elim_directed_cover _ (fun _ => isOpen_interior) hcover
    (Monotone.directed_le fun _ _ h => interior_mono (truncation_mono (Nat.cast_le.2 h)))
  exact ⟨n, hn⟩

/-- As the heights `T i` tend to infinity, the interiors of the truncations `S_{T i}` eventually
contain every compact subset of the thrice-punctured sphere `S`. -/
theorem eventually_subset_interior_truncation {ι : Type*} {l : Filter ι} {T : ι → ℝ}
    (hT : Filter.Tendsto T l Filter.atTop) {C : Set ℂ} (hC : IsCompact C)
    (hCS : C ⊆ {w : ℂ | w ≠ 0 ∧ w ≠ 1}) : ∀ᶠ i in l, C ⊆ interior (truncation (T i)) := by
  obtain ⟨R, hR⟩ := exists_subset_interior_truncation hC hCS
  filter_upwards [hT.eventually_ge_atTop R] with i hi
  exact hR.trans (interior_mono (truncation_mono hi))

/-! ### Moving input ends

An input end with center `c` and scale `a` is the end at `0` moved by `w ↦ (w - c) / a`; its
cutoff weight `β(s₀((w - c) / a) - 1)` is supported in the disc `‖w - c‖ < ‖a‖ exp (-2π) / 2`. -/

/-- The factor `exp (-2π)` relating the radius of the support of an input end weight to the radius
of its end disc is less than `1`. -/
theorem exp_neg_two_pi_lt_one : Real.exp (-(2 * π)) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])

/-- `exp (-2π) / 2 ≤ 1/3`, so the part of the end at `0` beyond the height `1` lies in the disc
`‖w‖ < 1/3` (`TauCeti.ThricePuncturedSphere.Puncture.re_endCoord_zero_le_one`). -/
theorem exp_neg_two_pi_div_two_le_one_third : Real.exp (-(2 * π)) / 2 ≤ 1 / 3 := by
  have h₁ : 2 * π + 1 ≤ Real.exp (2 * π) := Real.add_one_le_exp _
  have h₂ : Real.exp (-(2 * π)) * Real.exp (2 * π) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.two_le_pi, Real.exp_pos (-(2 * π))]

/-- A point of a disc `‖w - c i‖ < r i` disjoint from discs `‖w - c j‖ < r j` containing the
discs `‖w - c j‖ < ‖a j‖ exp (-2π) / 2` lies outside the latter discs. -/
theorem le_norm_sub_of_norm_sub_lt {ι : Type*} {c a : ι → ℂ} {r : ι → ℝ} {i : ι}
    (hr : ∀ j, j ≠ i → ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ r j)
    (hsep : ∀ j, j ≠ i → r i + r j ≤ ‖c i - c j‖) {w : ℂ} (hw : ‖w - c i‖ < r i) (j : ι)
    (hji : j ≠ i) : ‖a j‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - c j‖ := by
  have h₂ : ‖c j - c i‖ ≤ ‖w - c i‖ + ‖w - c j‖ := by
    simpa using norm_sub_le (w - c i) (w - c j)
  linarith [hsep j hji, hr j hji, norm_sub_rev (c i) (c j)]

/-- A point of a disc `‖w - c‖ < r` with `‖c‖ + r ≤ 2 exp (2π)` lies in the disc
`‖w‖ ≤ 2 exp (2π)`. -/
theorem norm_le_two_mul_exp_of_norm_sub_lt {c w : ℂ} {r : ℝ}
    (hout : ‖c‖ + r ≤ 2 * Real.exp (2 * π)) (hw : ‖w - c‖ < r) : ‖w‖ ≤ 2 * Real.exp (2 * π) := by
  have h₂ : ‖w‖ ≤ ‖c‖ + ‖w - c‖ := by simpa using norm_add_le c (w - c)
  linarith

/-- **Strict separation of the input discs is an open condition.** If the discs
`‖w - c i‖ < ‖a i‖ exp (-2π) / 2` have strictly separated closures inside the open disc
`‖w‖ < 2 exp (2π)`, the same holds at every configuration near `(c, a)`. -/
theorem eventually_pairwise_add_lt_norm_sub_and_norm_add_lt {ι : Type*} [Finite ι] {c a : ι → ℂ}
    (hsep : Pairwise fun i j =>
      ‖a i‖ * Real.exp (-(2 * π)) / 2 + ‖a j‖ * Real.exp (-(2 * π)) / 2 < ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ * Real.exp (-(2 * π)) / 2 < 2 * Real.exp (2 * π)) :
    ∀ᶠ ca : (ι → ℂ) × (ι → ℂ) in 𝓝 (c, a),
      (Pairwise fun i j => ‖ca.2 i‖ * Real.exp (-(2 * π)) / 2 +
        ‖ca.2 j‖ * Real.exp (-(2 * π)) / 2 < ‖ca.1 i - ca.1 j‖) ∧
      ∀ i, ‖ca.1 i‖ + ‖ca.2 i‖ * Real.exp (-(2 * π)) / 2 < 2 * Real.exp (2 * π) := by
  refine (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_).and
    (Filter.eventually_all.2 fun i => ?_)
  · by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hc : Continuous fun ca : (ι → ℂ) × (ι → ℂ) => ‖ca.1 i - ca.1 j‖ := by fun_prop
      have ha : Continuous fun ca : (ι → ℂ) × (ι → ℂ) =>
          ‖ca.2 i‖ * Real.exp (-(2 * π)) / 2 + ‖ca.2 j‖ * Real.exp (-(2 * π)) / 2 := by fun_prop
      exact (ha.continuousAt.eventually_lt hc.continuousAt (hsep hij)).mono fun _ h _ => h
  · have h : Continuous fun ca : (ι → ℂ) × (ι → ℂ) =>
        ‖ca.1 i‖ + ‖ca.2 i‖ * Real.exp (-(2 * π)) / 2 := by fun_prop
    exact h.continuousAt.eventually_lt continuousAt_const (hout i)

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- The point `(w - c) / a` of the plane on which an input end with center `c` and scale `a` is
modelled is `C^n` jointly in the center, the scale and the domain point `w`, at every point with
`a ≠ 0`. -/
theorem contDiffAt_sub_div {n : WithTop ℕ∞} {c a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    ContDiffAt ℝ n (fun q : (ℂ × ℂ) × ℂ => (q.2 - q.1.1) / q.1.2) ((c, a), w) := by
  have h : ContDiffAt ℂ n (fun q : (ℂ × ℂ) × ℂ => (q.2 - q.1.1) / q.1.2) ((c, a), w) := by
    refine ContDiffAt.div (x := ((c, a), w)) (f := fun q : (ℂ × ℂ) × ℂ => q.2 - q.1.1)
      (g := fun q : (ℂ × ℂ) × ℂ => q.1.2) ?_ ?_ ha <;> fun_prop
  exact h.restrict_scalars ℝ

/-- The point `(w - c) / a` of the plane on which an input end with center `c` and scale `a` is
modelled, paired with the target point, is `C^n` jointly in the center, the scale, the domain point
`w` and the target point, at every point with `a ≠ 0`. -/
theorem contMDiffAt_sub_div_prodMk {n : WithTop ℕ∞} {c a : ℂ} (ha : a ≠ 0) (w : ℂ) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ × ℂ).prod (𝓘(ℝ, ℂ).prod I)) (𝓘(ℝ, ℂ).prod I) n
      (fun p : (ℂ × ℂ) × (ℂ × M) => ((p.2.1 - p.1.1) / p.1.2, p.2.2)) ((c, a), (w, x)) :=
  ((contDiffAt_sub_div ha w).contMDiffAt.comp (f := fun p : (ℂ × ℂ) × (ℂ × M) => (p.1, p.2.1))
    ((c, a), (w, x)) (contMDiffAt_fst.prodMk_space (contMDiffAt_fst.comp _ contMDiffAt_snd))).prodMk
    (contMDiffAt_snd.comp _ contMDiffAt_snd)

/-- Evaluating the centers and the scales of a configuration at the input `i` is smooth. -/
theorem contMDiff_apply_prodMk {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} (i : ι) :
    ContMDiff (𝓘(ℝ, (ι → ℂ) × (ι → ℂ)).prod (𝓘(ℝ, ℂ).prod I))
      (𝓘(ℝ, ℂ × ℂ).prod (𝓘(ℝ, ℂ).prod I)) n
      (fun p : ((ι → ℂ) × (ι → ℂ)) × (ℂ × M) => ((p.1.1 i, p.1.2 i), p.2)) :=
  have hL : ContDiff ℝ n (fun q : (ι → ℂ) × (ι → ℂ) => (q.1 i, q.2 i)) := by fun_prop
  (hL.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

end TauCeti.ThricePuncturedSphere
