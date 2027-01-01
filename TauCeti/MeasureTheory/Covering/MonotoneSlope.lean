/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Stieltjes
import TauCeti.MeasureTheory.Covering.Vitali

/-!
# Points at which a monotone function is steep at some scale

Let `f` be monotone on `[a, b]`. A point `x ∈ [a, b]` is steep at some scale, for the slope `M`, if
`M * |y - x| ≤ |f y - f x|` for some `y ≠ x` in `[a, b]`. The increments of `f` over disjoint
intervals add up to at most `f b - f a`
(`MonotoneOn.exists_measure_forall_sub_le_measure_Icc`), so the Vitali covering lemma shows that
the set of these points has measure at most `9 * (f b - f a) / M`
(`MonotoneOn.mul_volume_le_of_forall_exists_mul_abs_sub_le`).

Differentiability of `f` is not used, and the scale `|y - x|` may be large. In contrast to a bound
on the derivative of `f`, the estimate therefore controls the increments of `f` at all scales
simultaneously, outside a small set.
-/

public section

open Filter MeasureTheory Metric Set Topology

/-- The increments of a monotone function on `[a, b]`, which need not be continuous, are bounded by
a measure on `ℝ` of total mass `f b - f a`. -/
theorem MonotoneOn.exists_measure_forall_sub_le_measure_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hab : a ≤ b) :
    ∃ ν : Measure ℝ, ν univ = ENNReal.ofReal (f b - f a) ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ENNReal.ofReal (f v - f u) ≤ ν (Icc u v) := by
  -- Extend `f` by constants, and let `g` be the Stieltjes function of the extension.
  let F : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict f)
  have hFf {x : ℝ} (hx : x ∈ Icc a b) : F x = f x := IccExtend_of_mem hab _ hx
  have hF : Monotone F := (monotoneOn_iff_monotone.1 hf).IccExtend hab
  let g := hF.stieltjesFunction
  have hFg (x : ℝ) : F x ≤ g x := hF.le_rightLim le_rfl
  have hgF {x y : ℝ} (hxy : x < y) : g x ≤ F y := hF.rightLim_le hxy
  refine ⟨g.measure, ?_, fun u hu v hv ↦ ?_⟩
  · refine g.measure_univ (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)
    · filter_upwards [Iio_mem_atBot a] with x hx
      have hx' : x < a := hx
      refine le_antisymm ?_ ?_
      · simpa [F, IccExtend_of_le_left, hx'.le] using hFg x
      · simpa [hFf (left_mem_Icc.2 hab)] using hgF hx'
    · filter_upwards [Ici_mem_atTop b] with x hx
      have hx' : b ≤ x := hx
      refine le_antisymm ?_ ?_
      · simpa [F, IccExtend_of_right_le, hx'] using hFg x
      · simpa [F, IccExtend_of_right_le, hx'.trans (lt_add_one x).le] using hgF (lt_add_one x)
  · rw [g.measure_Icc]
    have hlim : Function.leftLim g u ≤ F u :=
      le_of_tendsto (g.mono.tendsto_leftLim u) (eventually_mem_nhdsWithin.mono fun _ ↦ hgF)
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (hFf hv ▸ hFg v) (hlim.trans_eq (hFf hu)))

/-- **The weak-type estimate for the slopes of a monotone function.** Let `f` be monotone on
`[a, b]`, and suppose that for every `x ∈ s ⊆ [a, b]` some chord of the graph of `f` from `x` to
another point `y ∈ [a, b]` has slope at least `M`. Then `M` times the outer Lebesgue measure of `s`
is at most `9 * (f b - f a)`. -/
theorem MonotoneOn.mul_volume_le_of_forall_exists_mul_abs_sub_le {f : ℝ → ℝ} {a b M : ℝ}
    (hf : MonotoneOn f (Icc a b)) {s : Set ℝ} (hs : s ⊆ Icc a b)
    (h : ∀ x ∈ s, ∃ y ∈ Icc a b, y ≠ x ∧ M * |y - x| ≤ |f y - f x|) :
    ENNReal.ofReal M * volume s ≤ ENNReal.ofReal (9 * (f b - f a)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hab : a ≤ b := (hs hx₀).1.trans (hs hx₀).2
  obtain ⟨ν, huniv, hincr⟩ := hf.exists_measure_forall_sub_le_measure_Icc hab
  -- The ball of radius `9 / 8 * |y - x|` about `x` contains the interval between `x` and `y`.
  have hcov : ENNReal.ofReal (M / 9) * volume s ≤ ∫⁻ _, 1 ∂ν := by
    refine TauCeti.mul_measure_le_lintegral_of_forall_exists_ball (R := 9 / 8 * (b - a))
      fun x hx ↦ ?_
    obtain ⟨y, hy, hyx, hM⟩ := h x hx
    have hxy : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hyx)
    have hdist : |y - x| ≤ b - a :=
      abs_sub_le_iff.2 ⟨by linarith [hy.2, (hs hx).1], by linarith [hy.1, (hs hx).2]⟩
    refine ⟨9 / 8 * |y - x|, ⟨by positivity, by gcongr⟩, ?_⟩
    have hsub : uIcc x y ⊆ ball x (9 / 8 * |y - x|) := fun z hz ↦ by
      rw [mem_ball, Real.dist_eq]
      linarith [abs_sub_left_of_mem_uIcc hz]
    calc ENNReal.ofReal (M / 9) * volume (closedBall x (4 * (9 / 8 * |y - x|)))
        = ENNReal.ofReal (M * |y - x|) := by
          rw [Real.volume_closedBall, ← ENNReal.ofReal_mul' (by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal |f y - f x| := ENNReal.ofReal_le_ofReal hM
      _ ≤ ν (uIcc x y) := by
          rcases le_total x y with hle | hle
          · rw [uIcc_of_le hle, abs_of_nonneg (sub_nonneg.2 (hf (hs hx) hy hle))]
            exact hincr x (hs hx) y hy
          · rw [uIcc_of_ge hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hf hy (hs hx) hle))]
            exact hincr y hy x (hs hx)
      _ ≤ ∫⁻ _ in ball x (9 / 8 * |y - x|), 1 ∂ν := by
          rw [setLIntegral_one]
          exact measure_mono hsub
  rw [lintegral_one, huniv] at hcov
  calc ENNReal.ofReal M * volume s
      = ENNReal.ofReal 9 * (ENNReal.ofReal (M / 9) * volume s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ M (by norm_num)]
    _ ≤ ENNReal.ofReal 9 * ENNReal.ofReal (f b - f a) := by gcongr
    _ = ENNReal.ofReal (9 * (f b - f a)) := (ENNReal.ofReal_mul (by norm_num)).symm
