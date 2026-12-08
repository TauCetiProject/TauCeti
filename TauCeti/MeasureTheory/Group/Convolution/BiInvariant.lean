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
functions is bi-invariant when the measure is invariant under left multiplication by the subgroup.
The two one-sided closure lemmas require invariance only of the corresponding input.

## Attribution

The proof is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>), file
`SFVKMathlib/MeasureTheory/Group/GelfandPair.lean` (`Subgroup.IsBiInvariant.groupConvolution`).
-/

public section

noncomputable section

open MeasureTheory

variable {G : Type*} [Group G]

namespace MeasureTheory.Measure

/-- Left invariance of the first input passes to convolution when the measure is invariant
under left multiplication by the subgroup. -/
theorem groupConvolution_mul_left [MeasurableSpace G] {R : Type*} [NonUnitalNormedRing R]
    [NormedSpace ℝ R] (μ : Measure G) {K : Subgroup G} [MeasurableConstSMul K G]
    [SMulInvariantMeasure K G μ] {f h : G → R}
    (hf : ∀ a ∈ K, ∀ x, f (a * x) = f x) {a : G} (ha : a ∈ K) (x : G) :
    μ.groupConvolution f h (a * x) = μ.groupConvolution f h x := by
  simp only [groupConvolution_def]
  rw [← integral_smul_eq_self (fun y => f y * h (y⁻¹ * (a * x))) (g := (⟨a, ha⟩ : K))]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun y => ?_
  have hcancel : (a * y)⁻¹ * (a * x) = y⁻¹ * x := by group
  simp only [Subgroup.smul_def, smul_eq_mul, hf a ha, hcancel]

/-- Right invariance of the second input passes to convolution for any measure. -/
theorem groupConvolution_mul_right [MeasurableSpace G] {R : Type*} [NonUnitalNormedRing R]
    [NormedSpace ℝ R] (μ : Measure G) {K : Subgroup G} {f h : G → R}
    (hh : ∀ b ∈ K, ∀ x, h (x * b) = h x) {b : G} (hb : b ∈ K) (x : G) :
    μ.groupConvolution f h (x * b) = μ.groupConvolution f h x := by
  simp only [groupConvolution_def]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun y => by
    simp only [← mul_assoc, hh b hb]

end MeasureTheory.Measure

/-- The convolution of two bi-`K`-invariant functions is bi-`K`-invariant when the measure is
invariant under left multiplication by `K`. -/
theorem Subgroup.IsBiInvariant.groupConvolution [MeasurableSpace G]
    {R : Type*} [NonUnitalNormedRing R] [NormedSpace ℝ R] {K : Subgroup G} {μ : Measure G}
    [MeasurableConstSMul K G] [SMulInvariantMeasure K G μ]
    {f h : G → R} (hf : K.IsBiInvariant f) (hh : K.IsBiInvariant h) :
    K.IsBiInvariant (μ.groupConvolution f h) := by
  apply Subgroup.isBiInvariant_iff.mpr
  intro a ha b hb x
  rw [μ.groupConvolution_mul_right (fun b hb => hh.apply_mul_right hb) hb,
    μ.groupConvolution_mul_left (fun a ha => hf.apply_mul_left ha) ha]
