/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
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

The proof follows the covering argument for spaces of homogeneous type. A ball `B` on which the
average of `‖f‖ₑ` exceeds `t` has `0 < μ(B) < ∞` and `t μ(B) ≤ ∫_B ‖f‖ₑ`. Among those of radius at
most `R`, Vitali's lemma with enlargement factor `3 / 2` selects a disjoint subfamily such that
each ball of the family lies in `4B'` for a selected ball `B'`. The selected balls have total
measure at most `t⁻¹ ‖f‖₁`, so there are countably many, and
`μ(4B') ≤ D² μ(B')`. Letting `R → ∞` gives the bound.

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

/-- **Weighted weak-type covering engine for the uncentred maximal function.** If every ball
`B(y, r)` where `t < ⨍⁻_{B(y, r)} ‖f‖ₑ ∂μ` satisfies
`s * ν (B(y, 4r)) ≤ K * ∫⁻_{B(y, r)} g ∂μ` and `0 < ν (B(y, 4r))`, then
`s * ν {x | t < uncenteredMaximalFunction μ f x} ≤ K * ∫⁻ x, g x ∂μ`. -/
theorem mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound [OpensMeasurableSpace X]
    {ν : Measure X} {g : X → ℝ≥0∞} {s K : ℝ≥0∞} (f : X → F) (t : ℝ≥0∞)
    (hball : ∀ y r, t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ →
      s * ν (ball y (4 * r)) ≤ K * ∫⁻ z in ball y r, g z ∂μ)
    (hνpos : ∀ y r, t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ → 0 < ν (ball y (4 * r))) :
    s * ν {x | t < uncenteredMaximalFunction μ f x} ≤ K * ∫⁻ x, g x ∂μ := by
  have hU : {x | t < uncenteredMaximalFunction μ f x} =
      ⋃ n : ℕ, {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, r, hx, ht⟩ := lt_uncenteredMaximalFunction_iff.1 hx
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact mem_iUnion.2 ⟨n, y, r, hn, hx, ht⟩
    · obtain ⟨-, y, r, -, hx, ht⟩ := mem_iUnion.1 hx
      exact lt_uncenteredMaximalFunction_iff.2 ⟨y, r, hx, ht⟩
  have hmono : Monotone fun n : ℕ ↦
      {x | ∃ y, ∃ r : ℝ, r ≤ n ∧ x ∈ ball y r ∧ t < ⨍⁻ z in ball y r, ‖f z‖ₑ ∂μ} :=
    fun m n hmn x ⟨y, r, hr, hx, ht⟩ ↦ ⟨y, r, hr.trans (by exact_mod_cast hmn), hx, ht⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n ↦ mul_meas_ball_radius_le_of_ball_bound
    (fun _ _ h ↦ radius_pos_of_measure_ball_pos (measure_pos_of_lt_setLAverage h)) n hball hνpos

/-- **The weak type `(1, 1)` bound of the uncentred maximal function.** For a doubling measure `μ`
with constant `D` on a pseudometric space, every function `f` and every `t`,
`t μ({M_u f > t}) ≤ D² ∫ ‖f‖`. -/
theorem mul_meas_lt_uncenteredMaximalFunction_le [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredMaximalFunction μ f x} ≤ D ^ 2 * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  refine mul_meas_lt_uncenteredMaximalFunction_le_of_ball_bound f t (fun y r ht ↦ ?_)
    (fun y r ht ↦ ?_)
  · have h4 : μ (ball y (4 * r)) ≤ (D : ℝ≥0∞) ^ 2 * μ (ball y r) := by
      rw [show (4 : ℝ) * r = 2 ^ 2 * r by ring]
      exact_mod_cast hD.measure_ball_two_pow_mul_le y r 2
    calc t * μ (ball y (4 * r))
        ≤ t * ((D : ℝ≥0∞) ^ 2 * μ (ball y r)) := by gcongr
      _ = (D : ℝ≥0∞) ^ 2 * (t * μ (ball y r)) := by ring
      _ ≤ (D : ℝ≥0∞) ^ 2 * ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ := by
          gcongr; exact mul_measure_le_setLIntegral_of_le_setLAverage ht.le
  · have hpos := measure_pos_of_lt_setLAverage ht
    have hr := radius_pos_of_measure_ball_pos hpos
    exact hpos.trans_le (measure_mono (ball_subset_ball (by linarith)))

end TauCeti
