/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.CenteredCovariance

/-!
# The centered covariance operator and covariances of inner products

For a random element `X` of a real Hilbert space with a finite second moment, under a finite
measure, the form `⟪C x, y⟫` of its centered covariance operator `C` is the covariance of the real
random variables `⟪x, X⟫` and `⟪y, X⟫`. The Hilbert space need not be separable.

## Main results

* `TauCeti.memLp_two_of_centeredCovariance_ne_zero`: a random element with nonzero centered
  covariance operator has a finite second moment.
* `TauCeti.inner_centeredCovariance_eq_covariance`: `⟪C x, y⟫` is a covariance.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → H}

/-- An almost everywhere measurable random element whose centered covariance operator is not zero
has a finite second moment: the operator is zero by convention when the second moment is
infinite. -/
theorem memLp_two_of_centeredCovariance_ne_zero (hX : AEMeasurable X μ)
    (h : centeredCovariance μ X ≠ 0) : MemLp X 2 μ := by
  set m := ∫ ω, X ω ∂μ with hm
  rw [centeredCovariance_def, ← hm] at h
  have h2 : MemLp id 2 (μ.map fun ω ↦ X ω - m) :=
    of_not_not fun hn ↦ h (covarianceOperator_of_not_memLp hn)
  have hY : AEMeasurable (fun ω ↦ X ω - m) μ :=
    (continuous_sub_right m).measurable.comp_aemeasurable hX
  have hY2 : MemLp (fun ω ↦ X ω - m) 2 μ := (memLp_map_measure_iff h2.aestronglyMeasurable hY).1 h2
  have hXm : AEStronglyMeasurable X μ := by
    simpa using hY2.aestronglyMeasurable.add_const m
  have hid := hXm.aestronglyMeasurable_id_map
  -- Mathlib's uncentering lemma, applied to the law of `X`.
  refine (memLp_map_measure_iff hid hX).1 (memLp_id_of_self_sub_integral ?_)
  rw [integral_map hX (f := fun y ↦ y) hid, ← hm]
  exact (memLp_map_measure_iff (hid.sub aestronglyMeasurable_const) hX).2 hY2

/-- **The covariance operator and covariances.** For a random element `X` with a finite second
moment, `⟪C x, y⟫` is the covariance of `⟪x, X⟫` and `⟪y, X⟫`. -/
theorem inner_centeredCovariance_eq_covariance [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (x y : H) :
    ⟪centeredCovariance μ X x, y⟫ = cov[fun ω ↦ ⟪x, X ω⟫, fun ω ↦ ⟪y, X ω⟫; μ] := by
  have hY : MemLp (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) 2 μ := hX.sub (memLp_const _)
  have hYm := hY.aestronglyMeasurable.aemeasurable
  have hid : MemLp id 2 (μ.map fun ω ↦ X ω - ∫ ω', X ω' ∂μ) :=
    (memLp_map_measure_iff hY.aestronglyMeasurable.aestronglyMeasurable_id_map hYm).2 hY
  have hX1 := hX.integrable one_le_two
  rw [centeredCovariance_def, covarianceOperator_inner hid, integral_map hYm (by fun_prop),
    covariance]
  simp_rw [inner_sub_right, integral_inner hX1]

end TauCeti
