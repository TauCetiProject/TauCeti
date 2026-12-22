/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Dynamics.Ergodic.Correlation.Decay
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Correlations of the rotation flow of the circle

Checks for `TauCeti.flowCorrelation`, `TauCeti.HasCorrelationBound` and
`TauCeti.IsExponentiallyMixing`.

* `ℝ` acts on `UnitAddCircle` by translation, `t +ᵥ x = t + x`. The observable
  `fourier 1 x = exp (2 π i x)` has autocorrelation `exp (2 π i t)`
  (`TauCeti.flowCorrelation_fourier_one`), of modulus `1` at every time. So the flow is not mixing,
  and has no correlation bound for any exponent `θ ≤ 1`.
* At `t = 1 / 4` this autocorrelation is `i`. Conjugating the moved observable instead of the fixed
  one would give `-i`.
* On every probability space, the correlation of the constant `1` with itself vanishes, because the
  product of the means is subtracted. Without the subtraction it would be `1` at every time, and no
  flow would have a correlation bound.
-/

public section

open Complex Filter MeasureTheory Topology
open scoped ComplexConjugate NNReal

namespace TauCeti

/-- The autocorrelation of `fourier 1` under the rotation flow of the circle is `exp (2 π i t)`. -/
theorem flowCorrelation_fourier_one (t : ℝ) :
    flowCorrelation (volume : Measure UnitAddCircle) (AddCircle.fourier 1) (AddCircle.fourier 1) t =
      exp (2 * Real.pi * I * t) := by
  have h₀ : ∫ x : UnitAddCircle, AddCircle.fourier 1 x = 0 :=
    integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index one_ne_zero one_pos)
  have h (x : UnitAddCircle) : AddCircle.fourier 1 (t +ᵥ x) * conj (AddCircle.fourier 1 x) =
      exp (2 * Real.pi * I * t) := by
    induction x using QuotientAddGroup.induction_on with | H x =>
    have hx : t +ᵥ (x : UnitAddCircle) = ((t + x : ℝ) : UnitAddCircle) := by
      rw [AddAction.Quotient.vadd_coe, vadd_eq_add]
    rw [hx]
    simp only [AddCircle.fourier_coe_apply]
    rw [← exp_conj, ← exp_add]
    congr 1
    simp only [map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat, map_intCast]
    push_cast
    ring
  rw [flowCorrelation_def, h₀, zero_mul, sub_zero]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- The autocorrelation of `fourier 1` at a quarter turn is `i`, which fixes the side of the
conjugate in `TauCeti.flowCorrelation`. -/
example : flowCorrelation (volume : Measure UnitAddCircle) (AddCircle.fourier 1)
    (AddCircle.fourier 1) (1 / 4) = I := by
  have h : (2 * Real.pi * I * ((1 / 4 : ℝ) : ℂ)) = Real.pi / 2 * I := by
    push_cast
    ring
  rw [flowCorrelation_fourier_one, h, exp_pi_div_two_mul_I]

/-- The rotation flow of the circle is not mixing. -/
theorem not_addMixingAlong_unitAddCircle :
    ¬ AddMixingAlong ℝ UnitAddCircle (volume : Measure UnitAddCircle) atTop := by
  intro h
  have hf : MemLp (AddCircle.fourier 1 : UnitAddCircle → ℂ) 2 volume :=
    .of_bound (AddCircle.fourier 1).continuous.aestronglyMeasurable 1 (.of_forall fun x ↦ by simp)
  have := (addMixingAlong_iff_tendsto_flowCorrelation.1 h hf hf).norm
  have h₁ (t : ℝ) : ‖exp (2 * Real.pi * I * t)‖ = 1 := by
    rw [show (2 * Real.pi * I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  simp only [flowCorrelation_fourier_one, h₁, norm_zero] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- The rotation flow of the circle has no correlation bound for any exponent `θ ≤ 1`. -/
theorem not_hasCorrelationBound_unitAddCircle {θ : ℝ≥0} (hθ : θ ≤ 1) (ρ : ℝ → ℝ) :
    ¬ HasCorrelationBound (volume : Measure UnitAddCircle) θ ρ :=
  fun h ↦ not_addMixingAlong_unitAddCircle (h.addMixingAlong_atTop hθ)

/-- The rotation flow of the circle is not exponentially mixing for any exponent `θ ≤ 1`. -/
example {θ : ℝ≥0} (hθ : θ ≤ 1) : ¬ IsExponentiallyMixing (volume : Measure UnitAddCircle) θ := by
  rw [isExponentiallyMixing_iff_exists_hasCorrelationBound]
  rintro ⟨C, κ, -, h⟩
  exact not_hasCorrelationBound_unitAddCircle hθ _ h

/-- The correlation of the constant `1` with itself vanishes at every time. -/
example {X : Type*} [MeasurableSpace X] [VAdd ℝ X] (μ : Measure X) [IsProbabilityMeasure μ]
    (t : ℝ) : flowCorrelation μ (fun _ ↦ 1) (fun _ ↦ 1) t = 0 := by
  rw [flowCorrelation_eq_observableCorrelation, observableCorrelation_const_left]

end TauCeti
