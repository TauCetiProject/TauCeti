/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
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

The maximal function also localizes: at two points `y, z` of a ball `B = B(c, r)`,

`M_u f z ≤ M_u (1_{3B} ‖f‖) z + D³ M_u f y`,

since a ball containing `z` that leaves `3B` has radius larger than `r`, so it lies in a ball about
`c` that also contains `y`, of at most `D³` times its measure. So the part of `f` far from `B`
contributes to `M_u f` on `B` at most `D³` times the value of `M_u f` at any single point of `B`,
which is how it is handled in the Coifman–Rochberg theorem.

## Main results

* `TauCeti.uncenteredMaximalFunction_le_mul_maximalFunction`: the comparison `M_u f ≤ D² M_c f`.
* `TauCeti.uncenteredMaximalFunction_eq_zero_of_isDoubling_zero`: `M_u f = 0` if `D = 0`.
* `TauCeti.mul_meas_lt_uncenteredMaximalFunction_le`: the weak type `(1, 1)` bound.
* `TauCeti.IsDoubling.uncenteredMaximalFunction_le_indicator_add_mul`: the localization of `M_u f`
  to a ball.

## Proof of the weak type bound

The superlevel set `{M_u f > t}` is the union of the balls `B` on which the average of `‖f‖ₑ`
exceeds `t`. Such a ball has `0 < μ(B)`, hence `0 < ν(τB)` for every measure `ν` with `μ ≪ ν`, so
the non-separable open-ball Vitali covering estimate `TauCeti.mul_measure_biUnion_ball_le_lintegral`
reduces a bound for `ν({M_u f > t})` to an estimate on each such ball
(`TauCeti.mul_measure_lt_uncenteredMaximalFunction_le_lintegral`). With `ν = μ`, enlargement
factor `τ = 4`, and integrand `D² ‖f‖ₑ`, that estimate is `t μ(4B) ≤ D² t μ(B) ≤ ∫_B D² ‖f‖ₑ`.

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
  rw [← lintegral_const_mul' (D ^ 2 : ℝ≥0∞) _ (by simp)]
  refine mul_measure_lt_uncenteredMaximalFunction_le_lintegral (τ := 4) (by norm_num)
    (fun _ _ h ↦ h) f
    fun y r _ ht ↦ ?_
  rw [lintegral_const_mul' (D ^ 2 : ℝ≥0∞) _ (by simp)]
  calc t * μ (ball y (4 * r))
      = t * μ (ball y (2 ^ 2 * r)) := by norm_num
    _ ≤ t * ((D : ℝ≥0∞) ^ 2 * μ (ball y r)) := by
        gcongr
        exact_mod_cast hD.measure_ball_two_pow_mul_le y r 2
    _ = (D : ℝ≥0∞) ^ 2 * (t * μ (ball y r)) := by ring
    _ ≤ (D : ℝ≥0∞) ^ 2 * ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ := by
        gcongr
        exact mul_measure_le_setLIntegral_of_le_setLAverage ht.le

/-- **Localization of the maximal function** for a doubling measure with constant `D`. Let `y` and
`z` lie in the ball `B = B(c, r)`. Then `M_u f z` is at most the maximal function at `z` of the part
`1_{3B} ‖f‖` of `f` near `B`, plus `D³ M_u f y`:

`M_u f z ≤ M_u (1_{3B} ‖f‖) z + D³ M_u f y`. -/
theorem IsDoubling.uncenteredMaximalFunction_le_indicator_add_mul [OpensMeasurableSpace X]
    (hD : IsDoubling μ D) (f : X → F) {c y z : X} {r : ℝ} (hy : y ∈ ball c r)
    (hz : z ∈ ball c r) :
    uncenteredMaximalFunction μ f z ≤
      uncenteredMaximalFunction μ ((ball c (3 * r)).indicator fun x ↦ ‖f x‖ₑ) z +
        D ^ 3 * uncenteredMaximalFunction μ f y := by
  refine uncenteredMaximalFunction_le fun c' r' hz' ↦ ?_
  by_cases hsub : ball c' r' ⊆ ball c (3 * r)
  · -- On a ball inside `3B` the function `f` agrees with its part near `B`.
    have heq : ⨍⁻ x in ball c' r', ‖f x‖ₑ ∂μ =
        ⨍⁻ x in ball c' r', ‖(ball c (3 * r)).indicator (fun x ↦ ‖f x‖ₑ) x‖ₑ ∂μ := by
      rw [setLAverage_eq, setLAverage_eq]
      congr 1
      refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [indicator_of_mem (hsub hx), eNorm_eq_self]
    rw [heq]
    exact (setLAverage_le_uncenteredMaximalFunction μ _ hz').trans le_self_add
  -- A ball leaving `3B` has radius larger than `r` and lies in `B(c, 3r')`.
  obtain ⟨u, hu, hu3⟩ := not_subset.1 hsub
  rw [mem_ball] at hy hz hz' hu
  rw [mem_ball, not_lt] at hu3
  have hr : r < r' := by linarith [dist_triangle u z c, dist_triangle u c' z, dist_comm z c']
  have h₁ : ball c' r' ⊆ ball c (3 * r') := fun x hx ↦ by
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle4 x c' z c, dist_comm z c']
  have h₂ : ball c (3 * r') ⊆ ball c' (2 ^ 3 * r') := fun x hx ↦ by
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle4 x c z c', dist_comm c z, dist_nonneg (x := z) (y := c')]
  have hμ : μ (ball c (3 * r')) ≤ D ^ 3 * μ (ball c' r') :=
    (measure_mono h₂).trans (hD.measure_ball_two_pow_mul_le c' r' 3)
  rcases eq_or_ne (μ (ball c (3 * r'))) ∞ with htop | htop
  · -- Then the ball containing `z` has infinite measure, and its average vanishes.
    have h' : μ (ball c' r') = ∞ := by
      by_contra hne
      exact (htop ▸ hμ).not_gt (ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.2 hne))
    rw [setLAverage_eq, h', ENNReal.div_top]
    exact zero_le
  calc ⨍⁻ x in ball c' r', ‖f x‖ₑ ∂μ
      ≤ μ (ball c (3 * r')) / μ (ball c' r') * ⨍⁻ x in ball c (3 * r'), ‖f x‖ₑ ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset h₁ htop
    _ ≤ D ^ 3 * uncenteredMaximalFunction μ f y :=
        mul_le_mul' (ENNReal.div_le_of_le_mul hμ)
          (setLAverage_le_uncenteredMaximalFunction μ f
            (mem_ball.2 (by linarith [dist_nonneg (x := y) (y := c)])))
    _ ≤ _ := le_add_self

end TauCeti
