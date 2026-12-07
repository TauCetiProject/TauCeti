/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Pointwise convolution of functions on a group

For a measure `μ` on a group `G` and functions `f h : G → R` with values in a normed ring, not
necessarily unital, the convolution is `(f * h)(x) = ∫ f(y) h(y⁻¹ x) dμ(y)`, evaluated pointwise
(with the Bochner integral's convention that a non-integrable integrand gives `0`). This file
defines it with its linearity in each argument.

## Main definitions

* `MeasureTheory.Measure.groupConvolution μ f h`: `x ↦ ∫ f(y) h(y⁻¹ x) dμ(y)`.

## Main results

* `MeasureTheory.Measure.groupConvolution_zero_left`, `…_zero_right`: convolution with `0`.
* `MeasureTheory.Measure.groupConvolution_add_left`, `…_add_right`: additivity in each argument,
  under integrability of the integrands.
* `MeasureTheory.Measure.groupConvolution_smul_left`, `…_smul_right`: scalars factor out.

## Attribution

The definition is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>),
file `SFVKMathlib/MeasureTheory/Group/GelfandPair.lean` (`MeasureTheory.groupConvolution`).
-/

public section

noncomputable section

open MeasureTheory

variable {G : Type*} [Group G]

namespace MeasureTheory.Measure

variable [MeasurableSpace G] {R : Type*} [NonUnitalNormedRing R] [NormedSpace ℝ R]

/-- The **convolution** `(f * h)(x) = ∫ f(y) h(y⁻¹ x) dμ(y)` of two functions on a group. -/
def groupConvolution (μ : Measure G) (f h : G → R) (x : G) : R :=
  ∫ y, f y * h (y⁻¹ * x) ∂μ

/-- The defining integral of the convolution. -/
theorem groupConvolution_def (μ : Measure G) (f h : G → R) (x : G) :
    μ.groupConvolution f h x = ∫ y, f y * h (y⁻¹ * x) ∂μ := (rfl)

/-- The convolution with the zero function on the left is zero. -/
@[simp]
theorem groupConvolution_zero_left (μ : Measure G) (h : G → R) : μ.groupConvolution 0 h = 0 := by
  funext x
  simp [groupConvolution_def]

/-- The convolution with the zero function on the right is zero. -/
@[simp]
theorem groupConvolution_zero_right (μ : Measure G) (f : G → R) :
    μ.groupConvolution f 0 = 0 := by
  funext x
  simp [groupConvolution_def]

/-- Convolution distributes over addition in its left argument when both integrands are
integrable at the evaluation point. -/
theorem groupConvolution_add_left (μ : Measure G) (f g h : G → R) (x : G)
    (hf : Integrable (fun y => f y * h (y⁻¹ * x)) μ)
    (hg : Integrable (fun y => g y * h (y⁻¹ * x)) μ) :
    μ.groupConvolution (f + g) h x = μ.groupConvolution f h x + μ.groupConvolution g h x := by
  simp only [groupConvolution_def, Pi.add_apply, add_mul]
  exact integral_add hf hg

/-- Convolution distributes over addition in its right argument when both integrands are
integrable at the evaluation point. -/
theorem groupConvolution_add_right (μ : Measure G) (f g h : G → R) (x : G)
    (hg : Integrable (fun y => f y * g (y⁻¹ * x)) μ)
    (hh : Integrable (fun y => f y * h (y⁻¹ * x)) μ) :
    μ.groupConvolution f (g + h) x = μ.groupConvolution f g x + μ.groupConvolution f h x := by
  simp only [groupConvolution_def, Pi.add_apply, mul_add]
  exact integral_add hg hh

/-- A constant scalar in the left argument factors out of convolution. -/
@[simp]
theorem groupConvolution_smul_left {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 R] [NormSMulClass 𝕜 R] [SMulCommClass ℝ 𝕜 R] [IsScalarTower 𝕜 R R]
    (μ : Measure G) (c : 𝕜) (f h : G → R) :
    μ.groupConvolution (c • f) h = c • μ.groupConvolution f h := by
  funext x
  simp only [groupConvolution_def, Pi.smul_apply, smul_mul_assoc, integral_smul]

/-- A constant scalar in the right argument factors out of convolution. -/
@[simp]
theorem groupConvolution_smul_right {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 R] [NormSMulClass 𝕜 R] [SMulCommClass ℝ 𝕜 R] [SMulCommClass 𝕜 R R]
    (μ : Measure G) (c : 𝕜) (f h : G → R) :
    μ.groupConvolution f (c • h) = c • μ.groupConvolution f h := by
  funext x
  simp only [groupConvolution_def, Pi.smul_apply, mul_smul_comm, integral_smul]

end MeasureTheory.Measure
