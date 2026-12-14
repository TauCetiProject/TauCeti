/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Integral

/-!
# The primitive of the smooth transition on the input ends of the pair of pants

Let `G` be the primitive of the smooth transition vanishing on `(-∞, 0]`
(`TauCeti.smoothTransitionIntegral`), and `s` the longitudinal coordinate of an input end of the
pair of pants `ℂ ∖ {0, 1}`, at distance `r` from its center. The term `-c G(s - 1)` enters the
exponent `-g` of the weight `e^{-g}` conjugating the linearized operator of the quadratic
Hamiltonian `(c / 2) ‖y‖²` to the Cauchy–Riemann operator; its derivative carries the cutoff
`β(s - 1)` whose support `TauCeti.Floer.smoothTransition_endCoord_zero_eq_zero_of_le_norm_sub`
describes. This file bounds that term:

* `TauCeti.Floer.smoothTransitionIntegral_re_endCoord_sub_one_eq_zero`: `G(s - 1) = 0` for
  `r ≥ 1/2`, where `s ≤ 0`.
* `TauCeti.Floer.exp_two_mul_neg_mul_smoothTransitionIntegral_le_inv_sq`:
  `e^{-2 c G(s - 1)} ≤ r⁻²` for `0 < r < 1/2` when `c ≥ -2π`, since there `2π s = -log (2 r)` and
  `0 ≤ G(s - 1) ≤ s`.

The bounds are stated for any end other than the output end, so that they also apply to input ends
moved by affine maps, read in the end at `0`. They give the weight bounds of the quadratic model
operators on the pair of pants and on spheres with moving input ends.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, where
  the linearized operators of quadratic Hamiltonians serve as models for the index.
-/

public section

open Real

namespace TauCeti.Floer

open ThricePuncturedSphere ThricePuncturedSphere.Puncture

/-- Beyond distance `1/2` from the center of an input end, the primitive `G` of the smooth
transition vanishes at the longitudinal coordinate minus one: that coordinate is nonpositive
there. -/
theorem smoothTransitionIntegral_re_endCoord_sub_one_eq_zero {q : Puncture}
    (hq : q ≠ inf) {w : ℂ} (hw : 1 / 2 ≤ ‖w - q.endCenter‖) :
    smoothTransitionIntegral ((q.endCoord w).re - 1) = 0 :=
  smoothTransitionIntegral_of_nonpos
    (by linarith [re_endCoord_nonpos_of_le_norm_sub_endCenter hq hw])

/-- **The weight on an input end.** Near the center of an input end, at distance `0 < r < 1/2`,
the term `-c G(s - 1)` of `-g` is at most `-log (2 r)` when `c ≥ -2π`: there `2π s = -log (2 r)`
and `0 ≤ G(s - 1) ≤ s`. -/
private theorem neg_mul_smoothTransitionIntegral_le {q : Puncture} (hq : q ≠ inf) {c : ℝ}
    (hc : -(2 * π) ≤ c) (w : ℂ) :
    -(c * smoothTransitionIntegral ((q.endCoord w).re - 1)) ≤
      max (-Real.log (2 * ‖w - q.endCenter‖)) 0 := by
  -- `2π s = -log (2 r)`.
  have hs : 2 * π * (q.endCoord w).re = -Real.log (2 * ‖w - q.endCenter‖) := by
    rw [re_endCoord, norm_div, norm_endScale hq]
    field_simp
  set G := smoothTransitionIntegral ((q.endCoord w).re - 1)
  have hG0 : 0 ≤ G := smoothTransitionIntegral_nonneg _
  have hGs : G ≤ max ((q.endCoord w).re) 0 :=
    (smoothTransitionIntegral_le_max _).trans (max_le_max (by linarith) le_rfl)
  rcases le_total 0 c with hc0 | -
  · exact (neg_nonpos.2 (mul_nonneg hc0 hG0)).trans (le_max_right _ _)
  · calc -(c * G) ≤ 2 * π * G := by nlinarith [mul_le_mul_of_nonneg_right hc hG0]
      _ ≤ 2 * π * max ((q.endCoord w).re) 0 := by gcongr
      _ = max (-Real.log (2 * ‖w - q.endCenter‖)) 0 := by
          rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, hs]

/-- On an input end, the bound `-c G(s - 1) ≤ max (-log (2 r)) 0` gives `e^{-2 c G(s - 1)} ≤ r⁻²`
at distance `r < 1/2` from the center. -/
private theorem exp_neg_two_mul_le_inv_sq {r a : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    (ha : a ≤ max (-Real.log (2 * r)) 0) : Real.exp (2 * a) ≤ (r ^ 2)⁻¹ := by
  have hlog : 0 ≤ -Real.log (2 * r) :=
    neg_nonneg.2 (Real.log_nonpos (by positivity) (by linarith))
  rw [max_eq_left hlog] at ha
  have he : Real.exp (-Real.log (2 * r)) = (2 * r)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
  calc Real.exp (2 * a) ≤ Real.exp (2 * -Real.log (2 * r)) := Real.exp_le_exp.2 (by linarith)
    _ = ((2 * r) * (2 * r))⁻¹ := by
        rw [two_mul, Real.exp_add, he]
        ring
    _ ≤ (r ^ 2)⁻¹ := by
        gcongr
        nlinarith

/-- **The exponential weight on an input end.** At distance `0 < r < 1/2` from the center of an
input end, the term `-c G(s - 1)` of a quadratic model exponent, for a slope `c ≥ -2π`, satisfies
`e^{-2 c G(s - 1)} ≤ r⁻²`, where `s` is the longitudinal coordinate of the end and `G` the primitive
of the smooth transition. -/
theorem exp_two_mul_neg_mul_smoothTransitionIntegral_le_inv_sq {q : Puncture} (hq : q ≠ inf)
    {c : ℝ} (hc : -(2 * π) ≤ c) {w : ℂ} (hw₀ : w ≠ q.endCenter) (hw : ‖w - q.endCenter‖ < 1 / 2) :
    Real.exp (2 * -(c * smoothTransitionIntegral ((q.endCoord w).re - 1))) ≤
      (‖w - q.endCenter‖ ^ 2)⁻¹ :=
  exp_neg_two_mul_le_inv_sq (norm_pos_iff.2 (sub_ne_zero.2 hw₀)) hw
    (neg_mul_smoothTransitionIntegral_le hq hc w)

end TauCeti.Floer
