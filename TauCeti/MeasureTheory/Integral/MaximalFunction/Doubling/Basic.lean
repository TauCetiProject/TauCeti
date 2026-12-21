/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.Average

/-!
# The maximal function for doubling measures: pointwise comparison and weak type `(1, 1)`

Let `μ` be a doubling measure with constant `D` on a pseudometric space (`TauCeti.IsDoubling`). The
uncentred maximal function `M_u f` (`TauCeti.uncenteredMaximalFunction`) and the centred one `M_c f`
(`TauCeti.maximalFunction`) are comparable at every point,

`M_c f ≤ M_u f ≤ D² M_c f`,

where the first inequality holds for every measure
(`TauCeti.maximalFunction_le_uncenteredMaximalFunction`). For `D = 0` every ball is null and
`M_u f = 0`. If open sets are measurable, `M_u` is of weak type `(1, 1)`:

`t μ({M_u f > t}) ≤ D² ‖f‖₁`

for every `t` and every `f`. No finiteness, positivity or separability of `μ` is assumed, and `f`
need not be measurable.

## Main results

* `TauCeti.uncenteredMaximalFunction_le_mul_maximalFunction`: the comparison `M_u f ≤ D² M_c f`.
* `TauCeti.uncenteredMaximalFunction_eq_zero_of_isDoubling_zero`: `M_u f = 0` if `D = 0`.
* `TauCeti.mul_meas_lt_uncenteredMaximalFunction_le`: the weak type `(1, 1)` bound.

## Proof of the weak type bound

A ball `B` on which the average of `‖f‖ₑ` exceeds `t` has `0 < μ(B)` and
`t μ(4B) ≤ D² t μ(B) ≤ ∫_B D² ‖f‖ₑ`. Applying the non-separable open-ball Vitali covering estimate
`TauCeti.mul_measure_biUnion_ball_le_lintegral` with `ν = μ`, enlargement factor `τ = 4`, and
integrand `D² ‖f‖ₑ` yields the bound directly.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III, Théorème 2.1.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] {μ : Measure X}
  {D : ℝ≥0} {f : X → F} {t : ℝ≥0∞}

/-- **Centred and uncentred maximal functions** for a doubling measure:
`M_u f ≤ D² M_c f`, with `M_c` the centred maximal function `TauCeti.maximalFunction`. A ball
`B(y, r)` containing `x` lies in `B(x, 2r)`, which lies in `B(y, 4r)`, of measure at most
`D² μ(B(y, r))`. -/
theorem uncenteredMaximalFunction_le_mul_maximalFunction (hD : IsDoubling μ D)
    (f : X → F) (x : X) :
    uncenteredMaximalFunction μ f x ≤ D ^ 2 * maximalFunction μ f x := by
  refine uncenteredMaximalFunction_le fun y r hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hx
  rw [mem_ball] at hx
  have hsub : ball y r ⊆ ball x (2 * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z y x, dist_comm y x]
  have hsub' : ball x (2 * r) ⊆ ball y (2 ^ 2 * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z x y]
  have hμ : μ (ball x (2 * r)) ≤ D ^ 2 * μ (ball y r) :=
    (measure_mono hsub').trans (hD.measure_ball_two_pow_mul_le y r 2)
  refine le_trans ?_ (mul_le_mul_right (setLAverage_le_maximalFunction μ f x
    (mul_pos two_pos hr)) _)
  rcases eq_or_ne (μ (ball y r)) ∞ with hmy | hmy
  · rw [setLAverage_eq, hmy, ENNReal.div_top]
    exact zero_le
  have hmx : μ (ball x (2 * r)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hmy) hμ
  simpa only [ENNReal.rpow_one] using
    rpow_setLAverage_le_mul_rpow_setLAverage_of_subset (g := fun z ↦ ‖f z‖ₑ) zero_le_one hsub hmx hμ

/-- For a doubling measure with constant `0` every ball is null, so the maximal function
vanishes. -/
theorem uncenteredMaximalFunction_eq_zero_of_isDoubling_zero (hD : IsDoubling μ 0)
    (f : X → F) : uncenteredMaximalFunction μ f = 0 := by
  funext x
  exact le_antisymm (by simpa using uncenteredMaximalFunction_le_mul_maximalFunction hD f x)
    zero_le

/-- **The weak type `(1, 1)` bound of the uncentred maximal function.** For a doubling measure `μ`
with constant `D` on a pseudometric space, every function `f` and every `t`,
`t μ({M_u f > t}) ≤ D² ∫ ‖f‖`. -/
theorem mul_meas_lt_uncenteredMaximalFunction_le [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredMaximalFunction μ f x} ≤ D ^ 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  let I : Set (X × ℝ) := {p | t < ⨍⁻ z in ball p.1 p.2, ‖f z‖ₑ ∂μ}
  have hU : {x | t < uncenteredMaximalFunction μ f x} = ⋃ p ∈ I, ball p.1 p.2 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Prod.exists, lt_uncenteredMaximalFunction_iff,
      I]
    exact ⟨fun ⟨y, r, hx, ht⟩ ↦ ⟨y, r, ht, hx⟩, fun ⟨y, r, ht, hx⟩ ↦ ⟨y, r, hx, ht⟩⟩
  rw [hU, ← lintegral_const_mul' (D ^ 2 : ℝ≥0∞) _ (by simp)]
  refine mul_measure_biUnion_ball_le_lintegral (I := I) (c := Prod.fst) (r := Prod.snd)
    (τ := 4) (by norm_num) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [lintegral_const_mul' (D ^ 2 : ℝ≥0∞) _ (by simp)]
    calc t * μ (ball p.1 (4 * p.2))
        = t * μ (ball p.1 (2 ^ 2 * p.2)) := by norm_num
      _ ≤ t * ((D : ℝ≥0∞) ^ 2 * μ (ball p.1 p.2)) := by
          gcongr
          exact_mod_cast hD.measure_ball_two_pow_mul_le p.1 p.2 2
      _ = (D : ℝ≥0∞) ^ 2 * (t * μ (ball p.1 p.2)) := by ring
      _ ≤ (D : ℝ≥0∞) ^ 2 * ∫⁻ z in ball p.1 p.2, ‖f z‖ₑ ∂μ := by
          gcongr
          exact mul_measure_le_setLIntegral_of_le_setLAverage hp.le
  · have hpos : 0 < μ (ball p.1 p.2) := measure_pos_of_lt_setLAverage hp
    have hr : 0 < p.2 := nonempty_ball.1 (nonempty_of_measure_ne_zero hpos.ne')
    exact hpos.trans_le (measure_mono (ball_subset_ball (by linarith)))

end TauCeti
