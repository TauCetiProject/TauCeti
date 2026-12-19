/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lebesgue measure on the line under translations and dilations

The translates `[a + q L, a + (q + 1) L)`, `q : ℤ`, of a half-open cell of length `L > 0`
partition the line, so Lebesgue measure is the sum of its restrictions to them. An affine change
of variables `y = b + L u` with `L > 0` multiplies a Bochner integral over the line by `L`.
A dilation by a nonzero factor preserves almost everywhere strong measurability with respect to an
additive Haar measure on a finite-dimensional real normed space, since it is quasi-measure
preserving.

## Main results

* `TauCeti.volume_eq_sum_restrict_Ico_add_zsmul`: Lebesgue measure on the line is the sum of
  its restrictions to the translated cells.
* `TauCeti.integral_eq_smul_integral_add_mul`: `∫ y, F y = L • ∫ u, F (b + L * u)` for `L > 0`.
* `MeasureTheory.AEStronglyMeasurable.comp_smul`: precomposition with a nonzero dilation keeps
  a.e. strong measurability.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Lebesgue measure on the line is the sum of its restrictions to the translates of a
half-open cell of positive length. -/
theorem volume_eq_sum_restrict_Ico_add_zsmul (a : ℝ) {L : ℝ} (hL : 0 < L) :
    (volume : Measure ℝ) =
      Measure.sum fun q : ℤ ↦ volume.restrict (Ico (a + q • L) (a + q • L + L)) := by
  have hcells (q : ℤ) : Ico (a + q • L) (a + q • L + L) = Ico (a + q • L) (a + (q + 1) • L) := by
    rw [add_smul, one_smul, add_assoc]
  simp_rw [hcells]
  rw [← Measure.restrict_iUnion (pairwise_disjoint_Ico_add_zsmul a L) fun _ ↦ measurableSet_Ico,
    iUnion_Ico_add_zsmul hL, Measure.restrict_univ]

/-- Affine change of variables `y = b + L u`, `L > 0`, in a Bochner integral on the line. -/
theorem integral_eq_smul_integral_add_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℝ → X) {L : ℝ} (hL : 0 < L) (b : ℝ) :
    ∫ y, F y = L • ∫ u, F (b + L * u) := by
  rw [Measure.integral_comp_mul_left (fun v ↦ F (b + v)) L, integral_add_left_eq_self,
    abs_of_pos (inv_pos.2 hL), smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

end TauCeti

namespace MeasureTheory.AEStronglyMeasurable

/-- Precomposition with a dilation by a nonzero factor keeps a function a.e. strongly measurable
for an additive Haar measure on a finite-dimensional real normed space. -/
theorem comp_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [TopologicalSpace F] {f : E → F} (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : r ≠ 0) :
    AEStronglyMeasurable (fun x ↦ f (r • x)) μ :=
  hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul μ hr)

end MeasureTheory.AEStronglyMeasurable
