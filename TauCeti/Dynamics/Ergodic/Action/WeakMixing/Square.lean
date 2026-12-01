/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.WeakMixing.Basic
public import Mathlib.MeasureTheory.Group.Action
import TauCeti.Analysis.SpecificLimits.Cesaro.Integral
import TauCeti.Dynamics.Ergodic.Action.Koopman

/-!
# Weak mixing with squared residuals

Let `ℝ` act jointly measurably on `X`, preserving a finite measure `μ`. For measurable sets `A`
and `B` write `r(t) = μ((t +ᵥ ·)⁻¹' A ∩ B) − μ(A)μ(B)` for the residual of the pair, read as a
real number. The definition of weak mixing (`MeasureTheory.Measure.IsWeaklyMixing`) asks that the
Cesàro means `T⁻¹ ∫₀ᵀ |r(t)| dt` tend to `0`. This file proves that the same condition with the
squared residuals `T⁻¹ ∫₀ᵀ r(t)² dt → 0` is equivalent
(`MeasureTheory.Measure.isWeaklyMixing_iff_tendsto_average_sq`).

The residual is continuous in `t` (`TauCeti.continuous_measureReal_preimage_vadd_inter`) and
bounded by `C = μ(X) + μ(X)²`, so both results follow from the equivalence of the two Cesàro
conditions for bounded functions (`TauCeti.tendsto_average_abs_iff_tendsto_average_sq`).

## Main results

* `MeasureTheory.Measure.IsWeaklyMixing.tendsto_average_sq`: the squared residuals of a weakly
  mixing action tend to `0` in Cesàro mean;
* `MeasureTheory.Measure.isWeaklyMixing_iff_tendsto_average_sq`: weak mixing is equivalent to the
  condition with squared residuals.

## References

* M. Hochman, *Notes on ergodic theory*, 2012, Theorem 6.1.7 and Lemma 6.1.6 (for actions of
  `ℤ`).
-/

public section

open Filter MeasureTheory Set Topology

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [IsFiniteMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-- The residual `μ((t +ᵥ ·)⁻¹' A ∩ B) − μ(A)μ(B)` is continuous in `t`. -/
private theorem continuous_residual {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Continuous fun t : ℝ => μ.real ((fun x => t +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B :=
  (TauCeti.continuous_measureReal_preimage_vadd_inter μ hA hB (measure_ne_top _ _)
    (measure_ne_top _ _)).sub continuous_const

omit [MeasurableVAdd₂ ℝ X] [VAddInvariantMeasure ℝ X μ] in
/-- The residual is bounded by `μ(X) + μ(X)²`. -/
private theorem abs_residual_le (A B : Set X) (t : ℝ) :
    |μ.real ((fun x => t +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B| ≤
      μ.real univ + μ.real univ ^ 2 := by
  have h₁ : μ.real ((fun x => t +ᵥ x) ⁻¹' A ∩ B) ≤ μ.real univ := measureReal_mono (subset_univ _)
  have h₂ : μ.real A * μ.real B ≤ μ.real univ ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (measureReal_mono (subset_univ _)) (measureReal_mono (subset_univ _))
      measureReal_nonneg measureReal_nonneg
  have h₃ : 0 ≤ μ.real A * μ.real B := mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [abs_le]
  constructor <;> nlinarith [measureReal_nonneg (μ := μ) (s := (fun x => t +ᵥ x) ⁻¹' A ∩ B)]

/-- **Weak mixing with squared residuals.** For a weakly mixing jointly measurable action of `ℝ`
preserving a finite measure `μ`, and measurable sets `A` and `B`, the squared residuals
`(μ((t +ᵥ ·)⁻¹' A ∩ B) − μ(A)μ(B))²` tend to `0` in Cesàro mean. -/
theorem IsWeaklyMixing.tendsto_average_sq (h : IsWeaklyMixing μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        (μ.real ((fun x => t +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B) ^ 2) atTop (𝓝 0) :=
  (TauCeti.tendsto_average_abs_iff_tendsto_average_sq
    (fun T => (continuous_residual hA hB).intervalIntegrable 0 T) (abs_residual_le A B)).1
    (isWeaklyMixing_def.1 h A B hA hB)

/-- **Weak mixing is equivalent to its form with squared residuals.** A jointly measurable action
of `ℝ` preserving a finite measure `μ` is weakly mixing exactly when, for all measurable sets `A`
and `B`, the squared residuals `(μ((t +ᵥ ·)⁻¹' A ∩ B) − μ(A)μ(B))²` tend to `0` in Cesàro mean. -/
theorem isWeaklyMixing_iff_tendsto_average_sq :
    IsWeaklyMixing μ ↔ ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T,
        (μ.real ((fun x => t +ᵥ x) ⁻¹' A ∩ B) - μ.real A * μ.real B) ^ 2) atTop (𝓝 0) :=
  isWeaklyMixing_def.trans <| forall₄_congr fun A B hA hB =>
    TauCeti.tendsto_average_abs_iff_tendsto_average_sq
      (fun T => (continuous_residual hA hB).intervalIntegrable 0 T) (abs_residual_le A B)

end MeasureTheory.Measure
