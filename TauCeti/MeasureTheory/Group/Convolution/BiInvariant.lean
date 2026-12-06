/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.BiInvariant
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Convolution of bi-invariant functions

`Subgroup.IsBiInvariant.groupConvolution` proves that the convolution of two bi-invariant
functions is bi-invariant when the measure is left invariant.

## Attribution

The proof is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), file
`SFVKMathlib/MeasureTheory/Group/GelfandPair.lean` (`Subgroup.IsBiInvariant.groupConvolution`).
-/

public section

noncomputable section

open MeasureTheory

variable {G : Type*} [Group G]

/-- The convolution of two bi-`K`-invariant functions with respect to a left-invariant measure is
bi-`K`-invariant. -/
theorem Subgroup.IsBiInvariant.groupConvolution [MeasurableSpace G] [MeasurableMul G]
    {R : Type*} [NonUnitalNormedRing R] [NormedSpace ℝ R] {K : Subgroup G} {μ : Measure G}
    [μ.IsMulLeftInvariant] {f h : G → R} (hf : K.IsBiInvariant f) (hh : K.IsBiInvariant h) :
    K.IsBiInvariant (μ.groupConvolution f h) := by
  apply Subgroup.isBiInvariant_iff.mpr
  intro a ha b hb x
  simp only [Measure.groupConvolution_def]
  rw [← integral_mul_left_eq_self (fun y => f y * h (y⁻¹ * (a * x * b))) a]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun y => ?_
  simp only
  rw [hf.apply_mul_left ha, show (a * y)⁻¹ * (a * x * b) = y⁻¹ * x * b by group,
    hh.apply_mul_right hb]
