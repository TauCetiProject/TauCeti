/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.LinearAlgebra.Complex.LinearPart

/-!
# The antilinear part of a continuous linear map

Let `A` and `A'` be continuous endomorphisms of real topological vector spaces `V` and `W`. This
file studies the map `(B + A' B A) / 2`, for a continuous linear map `B : V → W`. When `A² = -1` and
`A'² = -1` it is the part of `B` that anticommutes with the two structures, that is, the
complex-antilinear part of `B` for the complex structures `A` and `A'`. It is linear in `B`. On
normed spaces it is bounded in `B` and smooth in `A`, `A'` and `B` together.

`ContinuousLinearMap.complexAntilinearPart` is the case of complex vector spaces, where both
structures are the multiplication by `i`.

## Main definitions

* `ContinuousLinearMap.antilinearPart`: the antilinear part `(B + A' B A) / 2`.

## Main results

* `ContinuousLinearMap.toLinearMap_antilinearPart`: the underlying linear map is the
  complex-antilinear part `TauCeti.complexAntilinearPart`.
* `ContinuousLinearMap.antilinearPart_comp_of_mul_self_eq_neg_one`: when `A² = -1` and `A'² = -1`,
  the antilinear part anticommutes with `A` and `A'`.
* `ContinuousLinearMap.norm_antilinearPart_le`, `ContDiff.antilinearPart`: the norm bound and
  the smoothness.
-/

public noncomputable section

namespace ContinuousLinearMap

section Topological

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousConstSMul ℝ W]

/-- The antilinear part `(B + A' B A) / 2` of `B` with respect to `A` and `A'`. When `A² = -1` and
`A'² = -1` it is the part of `B` that anticommutes with these structures
(`ContinuousLinearMap.antilinearPart_comp_of_mul_self_eq_neg_one`). This is
`TauCeti.complexAntilinearPart`, as a continuous linear map
(`ContinuousLinearMap.toLinearMap_antilinearPart`). -/
def antilinearPart (A : V →L[ℝ] V) (A' : W →L[ℝ] W) (B : V →L[ℝ] W) : V →L[ℝ] W :=
  (2⁻¹ : ℝ) • (B + A' ∘L B ∘L A)

/-- The definition of the antilinear part. -/
theorem antilinearPart_def (A : V →L[ℝ] V) (A' : W →L[ℝ] W) (B : V →L[ℝ] W) :
    antilinearPart A A' B = (2⁻¹ : ℝ) • (B + A' ∘L B ∘L A) := (rfl)

/-- The antilinear part at a vector. -/
theorem antilinearPart_apply (A : V →L[ℝ] V) (A' : W →L[ℝ] W) (B : V →L[ℝ] W) (v : V) :
    antilinearPart A A' B v = (2⁻¹ : ℝ) • (B v + A' (B (A v))) := (rfl)

/-- The linear map underlying the antilinear part is the algebraic complex-antilinear part. -/
theorem toLinearMap_antilinearPart (A : V →L[ℝ] V) (A' : W →L[ℝ] W) (B : V →L[ℝ] W) :
    (antilinearPart A A' B).toLinearMap =
      TauCeti.complexAntilinearPart A.toLinearMap A'.toLinearMap B.toLinearMap := by
  ext v
  simp [antilinearPart_apply]

/-- When `A² = -1` and `A'² = -1`, the antilinear part anticommutes with `A` and `A'`. -/
theorem antilinearPart_comp_of_mul_self_eq_neg_one [IsTopologicalAddGroup V] {A : V →L[ℝ] V}
    (hA : A * A = -1) {A' : W →L[ℝ] W} (hA' : A' * A' = -1) (B : V →L[ℝ] W) :
    antilinearPart A A' B ∘L A = -(A' ∘L antilinearPart A A' B) := by
  have h₁ : A.toLinearMap ∘ₗ A.toLinearMap = -LinearMap.id :=
    LinearMap.ext fun v ↦ by simpa using DFunLike.congr_fun hA v
  have h₂ : A'.toLinearMap ∘ₗ A'.toLinearMap = -LinearMap.id :=
    LinearMap.ext fun v ↦ by simpa using DFunLike.congr_fun hA' v
  ext v
  have h := (TauCeti.isComplexAntilinear_complexAntilinearPart h₁ h₂ B.toLinearMap).apply v
  rw [← toLinearMap_antilinearPart] at h
  simpa only [comp_apply, neg_apply, coe_coe] using h

/-- The antilinear part of zero is zero. -/
@[simp]
theorem antilinearPart_zero (A : V →L[ℝ] V) (A' : W →L[ℝ] W) :
    antilinearPart A A' (0 : V →L[ℝ] W) = 0 :=
  coe_injective <| by simp [toLinearMap_antilinearPart]

/-- The antilinear part is additive. -/
@[simp]
theorem antilinearPart_add (A : V →L[ℝ] V) (A' : W →L[ℝ] W) (B B' : V →L[ℝ] W) :
    antilinearPart A A' (B + B') = antilinearPart A A' B + antilinearPart A A' B' :=
  coe_injective <| by
    simp only [toLinearMap_antilinearPart, toLinearMap_add, map_add]

/-- The antilinear part is homogeneous. -/
@[simp]
theorem antilinearPart_smul (A : V →L[ℝ] V) (A' : W →L[ℝ] W) (c : ℝ) (B : V →L[ℝ] W) :
    antilinearPart A A' (c • B) = c • antilinearPart A A' B :=
  coe_injective <| by
    simp only [toLinearMap_antilinearPart, toLinearMap_smul, map_smul]

end Topological

/-- The norm of the antilinear part `(B + A' B A) / 2` is at most `(1 + ‖A'‖ ‖A‖) ‖B‖`. -/
theorem norm_antilinearPart_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] V) (A' : W →L[ℝ] W) (B : V →L[ℝ] W) :
    ‖antilinearPart A A' B‖ ≤ (1 + ‖A'‖ * ‖A‖) * ‖B‖ := by
  have h : ‖A' ∘L B ∘L A‖ ≤ ‖A'‖ * ‖A‖ * ‖B‖ :=
    (opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg A')).trans (le_of_eq (by ring))
  rw [antilinearPart_def, norm_smul, norm_inv, Real.norm_ofNat]
  nlinarith [norm_add_le B (A' ∘L B ∘L A), norm_nonneg (B + A' ∘L B ∘L A)]

end ContinuousLinearMap

/-- The antilinear part of a `C^n` family with respect to `C^n` families is `C^n`. -/
theorem ContDiff.antilinearPart {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → V →L[ℝ] V} {A' : E → W →L[ℝ] W} {B : E → V →L[ℝ] W}
    (hA : ContDiff ℝ n A) (hA' : ContDiff ℝ n A') (hB : ContDiff ℝ n B) :
    ContDiff ℝ n fun x ↦ (A x).antilinearPart (A' x) (B x) :=
  (hB.add (hA'.clm_comp (hB.clm_comp hA))).const_smul _
