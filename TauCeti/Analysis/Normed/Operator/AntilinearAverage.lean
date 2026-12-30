/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# The antilinear average of a continuous endomorphism

For continuous endomorphisms `A` and `B` of a real topological vector space, this file studies the
average `(B + A B A) / 2`. When `A² = -1` it is the part of `B` that anticommutes with `A`, that is,
the complex-antilinear part of `B` for the complex structure `A`. It is linear in `B`. On a normed
space it is bounded in `B` and smooth in `A` and `B` together.

## Main definitions

* `ContinuousLinearMap.antilinearAverage`: the average `(B + A B A) / 2`.

## Main results

* `ContinuousLinearMap.toLinearMap_antilinearAverage`: the average is the complex-antilinear part
  `TauCeti.complexAntilinearPart`, as a continuous endomorphism.
* `ContinuousLinearMap.antilinearAverage_mul_of_mul_self_eq_neg_one`: when `A² = -1` the average
  anticommutes with `A`.
* `ContinuousLinearMap.norm_antilinearAverage_le`, `ContDiff.antilinearAverage`: the norm bound and
  the smoothness.
-/

public noncomputable section

namespace ContinuousLinearMap

section Topological

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℝ V]

/-- The average `(B + A B A) / 2`. When `A² = -1` it is the part of `B` that anticommutes with
`A` (`ContinuousLinearMap.antilinearAverage_mul_of_mul_self_eq_neg_one`). This is the
complex-antilinear part `TauCeti.complexAntilinearPart` of `B`, as a continuous endomorphism
(`ContinuousLinearMap.toLinearMap_antilinearAverage`). -/
def antilinearAverage (A B : V →L[ℝ] V) : V →L[ℝ] V :=
  (2⁻¹ : ℝ) • (B + A * B * A)

/-- The definition of the average. -/
theorem antilinearAverage_def (A B : V →L[ℝ] V) :
    antilinearAverage A B = (2⁻¹ : ℝ) • (B + A * B * A) := (rfl)

/-- The average at a vector. -/
theorem antilinearAverage_apply (A B : V →L[ℝ] V) (v : V) :
    antilinearAverage A B v = (2⁻¹ : ℝ) • (B v + A (B (A v))) := (rfl)

/-- The linear map underlying the average is the complex-antilinear part. -/
theorem toLinearMap_antilinearAverage (A B : V →L[ℝ] V) :
    (antilinearAverage A B).toLinearMap =
      TauCeti.complexAntilinearPart A.toLinearMap A.toLinearMap B.toLinearMap := by
  ext v
  simp [antilinearAverage_apply]

/-- When `A² = -1`, the average anticommutes with `A`. -/
theorem antilinearAverage_mul_of_mul_self_eq_neg_one {A : V →L[ℝ] V} (hA : A * A = -1)
    (B : V →L[ℝ] V) : antilinearAverage A B * A = -(A * antilinearAverage A B) := by
  have hA' : A.toLinearMap ∘ₗ A.toLinearMap = -LinearMap.id :=
    LinearMap.ext fun v ↦ by simpa using DFunLike.congr_fun hA v
  ext v
  have h := (TauCeti.isComplexAntilinear_complexAntilinearPart hA' hA' B.toLinearMap).apply v
  rw [← toLinearMap_antilinearAverage] at h
  simpa only [mul_apply_eq_comp, neg_apply, coe_coe] using h

/-- The average of zero is zero. -/
@[simp]
theorem antilinearAverage_zero (A : V →L[ℝ] V) : antilinearAverage A 0 = 0 :=
  coe_injective <| by simp [toLinearMap_antilinearAverage]

/-- The average is additive in the averaged endomorphism. -/
@[simp]
theorem antilinearAverage_add (A B B' : V →L[ℝ] V) :
    antilinearAverage A (B + B') = antilinearAverage A B + antilinearAverage A B' :=
  coe_injective <| by
    simp only [toLinearMap_antilinearAverage, toLinearMap_add, map_add]

/-- The average is homogeneous in the averaged endomorphism. -/
@[simp]
theorem antilinearAverage_smul (A : V →L[ℝ] V) (c : ℝ) (B : V →L[ℝ] V) :
    antilinearAverage A (c • B) = c • antilinearAverage A B :=
  coe_injective <| by
    simp only [toLinearMap_antilinearAverage, toLinearMap_smul, map_smul]

end Topological

/-- The average is bounded by the averaged endomorphism. -/
theorem norm_antilinearAverage_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] V) :
    ‖antilinearAverage A B‖ ≤ (1 + ‖A‖ ^ 2) * ‖B‖ := by
  have h : ‖A * B * A‖ ≤ ‖A‖ ^ 2 * ‖B‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg A)).trans
      (le_of_eq (by ring))
  rw [antilinearAverage_def, norm_smul, norm_inv, Real.norm_ofNat]
  nlinarith [norm_add_le B (A * B * A), norm_nonneg (B + A * B * A)]

end ContinuousLinearMap

/-- Averages of `C^n` families are `C^n`. -/
theorem ContDiff.antilinearAverage {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {A B : E → V →L[ℝ] V}
    (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n fun x ↦ (A x).antilinearAverage (B x) :=
  (hB.add ((hA.mul hB).mul hA)).const_smul _
