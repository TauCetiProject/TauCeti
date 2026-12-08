/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Pointwise convolution of functions on a group

For a measure `μ` on a group `G` and functions `f h : G → R` with values in a normed ring, not
necessarily unital, the convolution is `μ.groupConvolution f h x = ∫ y, f y * h (y⁻¹ * x) ∂μ`,
evaluated pointwise (with the Bochner integral's convention that a non-integrable integrand
gives `0`). This file proves additivity under integrability at the evaluation point and scalar
factorization under the respective compatibility hypotheses with ring multiplication.

## Main definitions

* `MeasureTheory.Measure.groupConvolution μ f h`: `x ↦ ∫ f(y) h(y⁻¹ x) dμ(y)`.

## Main results

* `MeasureTheory.Measure.groupConvolution_zero_left`, `…_zero_right`: convolution with `0`.
* `MeasureTheory.Measure.groupConvolution_add_left`, `…_add_right`: additivity in each argument,
  under integrability of the integrands.
* `MeasureTheory.Measure.groupConvolution_smul_left`, `…_smul_right`: scalars factor out under
  the respective compatibility hypotheses with ring multiplication.
* `MeasureTheory.Measure.continuous_groupConvolution`: convolution is continuous for continuous
  inputs when the first is compactly supported and the measure is finite on compact sets.
* `MeasureTheory.Measure.hasCompactSupport_groupConvolution`: convolution preserves compact support.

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

/-- The **convolution** `μ.groupConvolution f h x = ∫ y, f y * h (y⁻¹ * x) ∂μ`
of two functions on a group. -/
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

/-- A constant scalar in the left argument factors out of convolution when scalar multiplication
commutes with real scalars and associates with ring multiplication. -/
@[simp]
theorem groupConvolution_smul_left {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 R] [NormSMulClass 𝕜 R] [SMulCommClass ℝ 𝕜 R] [IsScalarTower 𝕜 R R]
    (μ : Measure G) (c : 𝕜) (f h : G → R) :
    μ.groupConvolution (c • f) h = c • μ.groupConvolution f h := by
  funext x
  simp only [groupConvolution_def, Pi.smul_apply, smul_mul_assoc, integral_smul]

/-- A constant scalar in the right argument factors out of convolution when scalar multiplication
commutes with real scalars and left ring multiplication. -/
@[simp]
theorem groupConvolution_smul_right {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [Module 𝕜 R] [NormSMulClass 𝕜 R] [SMulCommClass ℝ 𝕜 R] [SMulCommClass 𝕜 R R]
    (μ : Measure G) (c : 𝕜) (f h : G → R) :
    μ.groupConvolution f (c • h) = c • μ.groupConvolution f h := by
  funext x
  simp only [groupConvolution_def, Pi.smul_apply, mul_smul_comm, integral_smul]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Convolution is continuous when the first input is continuous and compactly supported and the
second input is continuous, for a measure finite on compact sets. -/
theorem continuous_groupConvolution [OpensMeasurableSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {f h : G → R} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hh : Continuous h) : Continuous (μ.groupConvolution f h) := by
  apply TauCeti.continuous_integral_of_compact_support μ hfc
  · exact (hf.comp continuous_snd).mul
      (hh.comp (continuous_snd.inv.mul continuous_fst))
  · intro x y hy
    exact subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hy))

/-- The convolution of two compactly supported functions is compactly supported. -/
theorem hasCompactSupport_groupConvolution (μ : Measure G) {f h : G → R}
    (hf : HasCompactSupport f) (hh : HasCompactSupport h) :
    HasCompactSupport (μ.groupConvolution f h) := by
  exact TauCeti.hasCompactSupport_integral_of_inv_mul_mem μ hf hh fun x y hy =>
    TauCeti.mem_tsupport_and_inv_mul_mem_tsupport hy
      (by intro h; simp [h]) (by intro h; simp [h])

end MeasureTheory.Measure
