/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rotations of a finite-dimensional complex space preserve Haar measure

On a finite-dimensional complex normed space `E`, multiplication by a complex number `c` with
`‖c‖ = 1` is a real linear isometry of `E`, so it preserves every additive Haar measure on `E`
(`LinearIsometryEquiv.measurePreserving_addHaar`) and does not change integrals. On `ι → ℂ` this
is the diagonal rotation `z ↦ (c z_i)_i`.

## Main results

* `MeasureTheory.Measure.measurePreserving_smul_of_norm_eq_one`: `z ↦ c • z` preserves `μ`.
* `MeasureTheory.Measure.integral_comp_smul_of_norm_eq_one`: `∫ g (c • z) dμ = ∫ g z dμ`.
-/

public section

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℂ}

/-- Multiplication by a complex number of norm one preserves every additive Haar measure on a
finite-dimensional complex normed space. -/
theorem measurePreserving_smul_of_norm_eq_one (hc : ‖c‖ = 1) :
    MeasurePreserving (c • · : E → E) μ μ := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
  -- The map is the real linear isometry underlying the complex linear equivalence `c • ·`.
  let f : E ≃ₗᵢ[ℝ] E :=
    { (LinearEquiv.smulOfNeZero ℂ E c hc0).restrictScalars ℝ with
      norm_map' := fun x ↦ by simp [norm_smul, hc] }
  have hf : (f : E → E) = (c • ·) := funext fun x ↦ LinearEquiv.smulOfNeZero_apply ℂ E c hc0 x
  simpa only [hf] using f.measurePreserving_addHaar μ

/-- Integrals for an additive Haar measure on a finite-dimensional complex normed space are
unchanged by multiplying the variable by a complex number of norm one. -/
theorem integral_comp_smul_of_norm_eq_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hc : ‖c‖ = 1) (g : E → F) :
    ∫ z, g (c • z) ∂μ = ∫ z, g z ∂μ :=
  (μ.measurePreserving_smul_of_norm_eq_one hc).integral_comp
    (measurableEmbedding_const_smul₀ (norm_ne_zero_iff.mp (by simp [hc]))) g

end MeasureTheory.Measure
