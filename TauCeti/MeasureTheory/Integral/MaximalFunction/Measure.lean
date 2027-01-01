/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Measure.Ball.Semicontinuity
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict

/-!
# The maximal function of a measure

Let `μ` and `ν` be measures on a pseudometric space. The **maximal function** of `ν` with respect
to `μ` is

`M ν x = ⨆ r > 0, ν (B(x, r)) / μ (B(x, r))`.

For `ν = ‖f‖ μ` it is the centred Hardy–Littlewood maximal function of `f`, but `ν` may be singular
with respect to `μ`, for instance a point mass.

## Main definitions

* `MeasureTheory.Measure.maximalFunction`: the maximal function of a measure.

## Main results

The weak type inequalities and the finiteness almost everywhere assume that open sets are
measurable (`[OpensMeasurableSpace X]`).

* `MeasureTheory.Measure.maximalFunction_withDensity_enorm`: the maximal function of the measure
  with density `‖f‖ₑ` is `TauCeti.maximalFunction μ f`.
* `MeasureTheory.Measure.lowerSemicontinuous_maximalFunction`: the maximal function is lower
  semicontinuous, for all measures `μ` and `ν`.
* `MeasureTheory.Measure.mul_measure_lt_maximalFunction_le`: if `μ (B(x, τ r)) ≤ C μ (B(x, r))` for
  some `τ > 3` and all balls, then `t * μ {x | t < M ν x} ≤ C * ν univ` for every measure `ν`.
* `MeasureTheory.Measure.mul_measure_lt_maximalFunction_le_three_pow`: the constant is `3 ^ n` if
  `μ (B(x, τ r)) ≤ τ ^ n μ (B(x, r))` for all `τ > 3` and all balls.
* `TauCeti.IsDoubling.mul_measure_lt_maximalFunction_le`: the **weak type `(1, 1)`
  inequality** `t * μ {x | t < M ν x} ≤ D ^ 2 * ν univ` for a doubling measure `μ` with constant
  `D` and every measure `ν`.
* `TauCeti.IsDoubling.ae_maximalFunction_lt_top`: the maximal function of a finite measure
  with respect to a doubling measure is finite almost everywhere.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, Chapter 7.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §2.1.
-/

public section

open MeasureTheory Metric Set Filter

open scoped ENNReal NNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν ν' : Measure X} {x : X}
  {t : ℝ≥0∞}

namespace MeasureTheory.Measure

/-- The **maximal function** of a measure `ν` with respect to a measure `μ`: the supremum of
`ν (B(x, r)) / μ (B(x, r))` over the radii `r > 0`. The quotient is taken in `ℝ≥0∞`. -/
noncomputable def maximalFunction (ν μ : Measure X) (x : X) : ℝ≥0∞ :=
  ⨆ r > 0, ν (ball x r) / μ (ball x r)

/-- The defining formula for the maximal function of a measure. -/
theorem maximalFunction_def (ν μ : Measure X) (x : X) :
    ν.maximalFunction μ x = ⨆ r > 0, ν (ball x r) / μ (ball x r) := (rfl)

/-- Each quotient `ν (B(x, r)) / μ (B(x, r))` is at most the maximal function at `x`. -/
theorem div_le_maximalFunction (ν μ : Measure X) (x : X) (r : ℝ) :
    ν (ball x r) / μ (ball x r) ≤ ν.maximalFunction μ x := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  · rw [maximalFunction_def]
    exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ν (ball x r) / μ (ball x r)) r hr

/-- If `ν (B(x, r)) / μ (B(x, r)) ≤ t` for every `r > 0`, the maximal function at `x` is at most
`t`. -/
theorem maximalFunction_le (h : ∀ r > 0, ν (ball x r) / μ (ball x r) ≤ t) :
    ν.maximalFunction μ x ≤ t := by
  rw [maximalFunction_def]
  exact iSup₂_le h

/-- The maximal function at `x` exceeds `t` if and only if `ν (B(x, r)) / μ (B(x, r)) > t` for some
`r > 0`. -/
theorem lt_maximalFunction_iff :
    t < ν.maximalFunction μ x ↔ ∃ r > 0, t < ν (ball x r) / μ (ball x r) := by
  simp only [maximalFunction_def, lt_iSup_iff, exists_prop]

/-- The maximal function is monotone in the measure. -/
theorem maximalFunction_mono (h : ν ≤ ν') (μ : Measure X) (x : X) :
    ν.maximalFunction μ x ≤ ν'.maximalFunction μ x :=
  maximalFunction_le fun r _ ↦
    (ENNReal.div_le_div_right (h _) _).trans (div_le_maximalFunction ν' μ x r)

/-- The maximal function of the zero measure is zero. -/
@[simp]
theorem maximalFunction_zero (μ : Measure X) (x : X) :
    (0 : Measure X).maximalFunction μ x = 0 := by
  simp [maximalFunction_def]

/-- The maximal function is subadditive in the measure. -/
theorem maximalFunction_add_le (ν ν' μ : Measure X) (x : X) :
    (ν + ν').maximalFunction μ x ≤ ν.maximalFunction μ x + ν'.maximalFunction μ x := by
  refine maximalFunction_le fun r _ ↦ ?_
  rw [add_apply, ENNReal.add_div]
  exact add_le_add (div_le_maximalFunction ν μ x r) (div_le_maximalFunction ν' μ x r)

/-- The maximal function is homogeneous in the measure. -/
@[simp]
theorem maximalFunction_smul (c : ℝ≥0∞) (ν μ : Measure X) (x : X) :
    (c • ν).maximalFunction μ x = c * ν.maximalFunction μ x := by
  simp only [maximalFunction_def, smul_apply, smul_eq_mul, mul_div_assoc, ENNReal.mul_iSup]

/-- The maximal function of the measure with density `‖f‖ₑ` with respect to `μ` is the centred
Hardy–Littlewood maximal function of `f`. -/
theorem maximalFunction_withDensity_enorm {F : Type*} [ENorm F] (μ : Measure X) (f : X → F)
    (x : X) :
    (μ.withDensity fun y ↦ ‖f y‖ₑ).maximalFunction μ x = TauCeti.maximalFunction μ f x := by
  rw [maximalFunction_def, TauCeti.maximalFunction_def]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  rw [setLAverage_eq]
  by_cases h : μ (ball x r) = ∞
  · simp [h]
  · rw [withDensity_apply_of_ne_top _ h]

/-- The maximal function of a measure is lower semicontinuous, for all measures `μ` and `ν`. -/
theorem lowerSemicontinuous_maximalFunction (ν μ : Measure X) :
    LowerSemicontinuous (ν.maximalFunction μ) := by
  intro x t ht
  obtain ⟨r, -, hr⟩ := lt_maximalFunction_iff.1 ht
  -- The measure `ν` of `B(x, r)` is the supremum of its values on smaller concentric balls.
  rw [← eball_ofReal (ε := r), measure_eball_eq_iSup_lt ν] at hr
  simp only [ENNReal.iSup_div, lt_iSup_iff, eball_ofReal] at hr
  obtain ⟨s, hsr, hs⟩ := hr
  lift s to ℝ≥0 using hsr.ne_top
  rw [eball_coe] at hs
  -- For `y` close to `x`, some ball around `y` lies between `B(x, s)` and `B(x, r)`.
  have hδ : 0 < (r - s) / 2 := half_pos (sub_pos.2 (ENNReal.coe_lt_ofReal.1 hsr))
  filter_upwards [ball_mem_nhds x hδ] with y hy
  rw [mem_ball] at hy
  refine hs.trans_le (le_trans ?_ (div_le_maximalFunction ν μ y (s + (r - s) / 2)))
  gcongr
  · exact ball_subset_ball' (by rw [dist_comm]; linarith)
  · exact ball_subset_ball' (by linarith)

/-- If open sets are measurable, the maximal function of a measure is measurable, for all measures
`μ` and `ν`. -/
@[fun_prop]
theorem measurable_maximalFunction [OpensMeasurableSpace X] (ν μ : Measure X) :
    Measurable (ν.maximalFunction μ) :=
  (lowerSemicontinuous_maximalFunction ν μ).measurable

/-- Multiplying the reference measure by a constant `0 < c < ∞` divides the maximal function by
`c`. -/
theorem maximalFunction_smul_right {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (ν μ : Measure X)
    (x : X) : ν.maximalFunction (c • μ) x = c⁻¹ * ν.maximalFunction μ x := by
  simp only [maximalFunction_def, smul_apply, smul_eq_mul, ENNReal.mul_iSup, div_eq_mul_inv,
    ENNReal.mul_inv (.inl hc) (.inl hc'), mul_left_comm]

/-- **Weak type inequality for the maximal function of a measure.** Suppose that open sets are
measurable and that `μ (B(x, τ r)) ≤ C μ (B(x, r))` for some `τ > 3` and every ball. Then
`t * μ {x | t < M ν x} ≤ C * ν univ` for every measure `ν`. -/
theorem mul_measure_lt_maximalFunction_le [OpensMeasurableSpace X] {τ : ℝ} (hτ : 3 < τ) {C : ℝ≥0}
    (hC : ∀ x, ∀ r > 0, μ (ball x (τ * r)) ≤ C * μ (ball x r))
    (ν : Measure X) (t : ℝ≥0∞) :
    t * μ {x | t < ν.maximalFunction μ x} ≤ C * ν univ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  -- The measure `μ` is doubling, hence positive on balls.
  have hD : TauCeti.IsDoubling μ C := TauCeti.isDoubling_iff.2 fun x r ↦ by
    rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
    · exact (measure_mono (ball_subset_ball (by gcongr; linarith))).trans (hC x r hr)
  have := hD.isOpenPosMeasure hμ
  choose! r hr hlt using fun x (hx : x ∈ {x | t < ν.maximalFunction μ x}) ↦
    lt_maximalFunction_iff.1 hx
  calc t * μ {x | t < ν.maximalFunction μ x}
      ≤ t * μ (⋃ x ∈ {x | t < ν.maximalFunction μ x}, ball x (r x)) := by
        gcongr
        exact fun x hx ↦ mem_biUnion hx (mem_ball_self (hr x hx))
    _ ≤ ∫⁻ _, C ∂ν := by
        refine TauCeti.mul_measure_biUnion_ball_le_lintegral hτ (fun x hx ↦ ?_)
          fun x hx ↦ measure_ball_pos μ x (mul_pos (by linarith) (hr x hx))
        calc t * μ (ball x (τ * r x)) ≤ t * (C * μ (ball x (r x))) := by
              gcongr
              exact hC x _ (hr x hx)
          _ = C * (t * μ (ball x (r x))) := mul_left_comm _ _ _
          _ ≤ C * ν (ball x (r x)) := by
              gcongr
              exact ENNReal.mul_le_of_le_div (hlt x hx).le
          _ = ∫⁻ _ in ball x (r x), C ∂ν := (setLIntegral_const _ _).symm
    _ = C * ν univ := lintegral_const _

/-- **Weak type inequality with constant `3 ^ n`.** Suppose that open sets are measurable and that
`μ (B(x, τ r)) ≤ τ ^ n μ (B(x, r))` for all `τ > 3` and every ball. Then
`t * μ {x | t < M ν x} ≤ 3 ^ n * ν univ` for every measure `ν`. -/
theorem mul_measure_lt_maximalFunction_le_three_pow [OpensMeasurableSpace X] {n : ℕ}
    (h : ∀ τ > 3, ∀ x, ∀ r > 0,
      μ (ball x (τ * r)) ≤ ENNReal.ofReal τ ^ n * μ (ball x r))
    (ν : Measure X) (t : ℝ≥0∞) :
    t * μ {x | t < ν.maximalFunction μ x} ≤ 3 ^ n * ν univ := by
  have hlim : Tendsto (fun τ : ℝ ↦ ENNReal.ofReal τ ^ n * ν univ) (𝓝[>] 3)
      (𝓝 (3 ^ n * ν univ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (.inl (by simp))
    have h3 : Continuous fun τ : ℝ ↦ ENNReal.ofReal τ ^ n :=
      (ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal
    simpa using (h3.tendsto 3).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hle := mul_measure_lt_maximalFunction_le (C := τ.toNNReal ^ n) hτ
    (fun x r hr ↦ (h τ hτ x r hr).trans_eq
      (by rw [ENNReal.coe_pow, ENNReal.ofNNReal_toNNReal])) ν t
  simpa only [ENNReal.coe_pow, ENNReal.ofNNReal_toNNReal] using hle

end MeasureTheory.Measure

namespace TauCeti.IsDoubling

variable {D : ℝ≥0}

/-- **Weak type `(1, 1)` inequality for the maximal function of a measure** with respect to a
doubling measure `μ` with constant `D`: if open sets are measurable, then
`t * μ {x | t < M ν x} ≤ D ^ 2 * ν univ` for every measure `ν`. -/
theorem mul_measure_lt_maximalFunction_le [OpensMeasurableSpace X] (hD : IsDoubling μ D)
    (ν : Measure X) (t : ℝ≥0∞) :
    t * μ {x | t < ν.maximalFunction μ x} ≤ D ^ 2 * ν univ := by
  rw [← ENNReal.coe_pow]
  refine Measure.mul_measure_lt_maximalFunction_le (τ := 4) (by norm_num) (fun x r _ ↦ ?_) ν t
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hD.measure_ball_two_pow_mul_le x r 2

/-- If open sets are measurable, the maximal function of a finite measure with respect to a doubling
measure is finite almost everywhere. -/
theorem ae_maximalFunction_lt_top [OpensMeasurableSpace X] (hD : IsDoubling μ D) (ν : Measure X)
    [IsFiniteMeasure ν] : ∀ᵐ x ∂μ, ν.maximalFunction μ x < ∞ := by
  have hle (n : ℕ) : n * μ {x | ¬ν.maximalFunction μ x < ∞} ≤ D ^ 2 * ν univ := by
    refine le_trans ?_ (hD.mul_measure_lt_maximalFunction_le ν n)
    gcongr with x
    exact fun hx ↦ (ENNReal.natCast_lt_top n).trans_le (not_lt.1 hx)
  by_contra h
  have htop := iSup_le hle
  rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul (mt ae_iff.2 h)] at htop
  exact (ENNReal.mul_lt_top (by simp) (measure_lt_top ν univ)).not_ge htop

end TauCeti.IsDoubling
