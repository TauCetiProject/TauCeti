/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Distribution.LinearEquiv

/-!
# Homogeneous distributions

A distribution `T` on a real normed space `E` of dimension `d` is homogeneous of degree `s` if its
pullback along each dilation `x ↦ r x`, `r > 0`, is `r ^ s T`. On test functions this reads
`T (φ (r⁻¹ x)) = r ^ (s + d) T φ`. A locally integrable function `f` with `f (r x) = r ^ s f x`
defines a homogeneous distribution of degree `s`, and the point mass at the origin is homogeneous
of degree `-d`.

## Main declarations

* `Distribution.IsHomogeneous`: homogeneity of a distribution on `E`.
* `Distribution.isHomogeneous_iff_forall_apply`: homogeneity in terms of test functions.
* `Distribution.isHomogeneous_ofFun`: the distribution of a homogeneous function.
* `Distribution.isHomogeneous_delta_zero`: the point mass at the origin.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞} {s : ℝ}

section General

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {S T : 𝓓'^{n}((⊤ : Opens E), F)}

/-- A distribution `T` on `E` is **homogeneous of degree `s`** if its pullback along the dilation
`x ↦ r x` is `r ^ s T`, for every `r > 0`. A locally integrable function with
`f (r x) = r ^ s f x` defines a homogeneous distribution (`Distribution.isHomogeneous_ofFun`). -/
def IsHomogeneous (T : 𝓓'^{n}((⊤ : Opens E), F)) (s : ℝ) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r),
    compCLMOfContinuousLinearEquiv (.smulLeft (Units.mk0 r hr.ne')) (by simp) T =
      r ^ s • T

/-- The defining property of a homogeneous distribution. -/
theorem isHomogeneous_iff : T.IsHomogeneous s ↔ ∀ (r : ℝ) (hr : 0 < r),
    compCLMOfContinuousLinearEquiv (.smulLeft (Units.mk0 r hr.ne')) (by simp) T =
      r ^ s • T :=
  Iff.rfl

/-- The pullback of a distribution along the dilation `x ↦ r x` pairs a test function `φ` with it
through `r ^ (-d) T (φ (r⁻¹ x))`, where `d` is the dimension. -/
theorem compCLMOfContinuousLinearEquiv_smulLeft_apply {r : ℝ} (hr : 0 < r)
    {φ ψ : 𝓓^{n}((⊤ : Opens E), ℝ)} (hψ : ∀ x, ψ x = φ (r⁻¹ • x)) :
    compCLMOfContinuousLinearEquiv (.smulLeft (Units.mk0 r hr.ne')) (by simp) T φ =
      (r ^ finrank ℝ E)⁻¹ • T ψ := by
  have hdet : LinearMap.det ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : E ≃L[ℝ] E) :
      E →ₗ[ℝ] E) = r ^ finrank ℝ E := by
    rw [show ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : E ≃L[ℝ] E) : E →ₗ[ℝ] E) =
      r • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [compCLMOfContinuousLinearEquiv_apply, hdet, abs_of_pos (by positivity)]
  congr 2
  ext x
  rw [hψ, ContinuousLinearEquiv.transportTestFunction_apply]
  rfl

/-- **Homogeneity on test functions.** A distribution on a space of dimension `d` is homogeneous of
degree `s` if and only if `T (φ (r⁻¹ x)) = r ^ (s + d) T φ` for every test function `φ` and
every `r > 0`. -/
theorem isHomogeneous_iff_forall_apply : T.IsHomogeneous s ↔ ∀ r : ℝ, 0 < r →
    ∀ φ ψ : 𝓓^{n}((⊤ : Opens E), ℝ), (∀ x, ψ x = φ (r⁻¹ • x)) →
      T ψ = r ^ (s + finrank ℝ E) • T φ := by
  have key {r : ℝ} (hr : 0 < r) (φ ψ : 𝓓^{n}((⊤ : Opens E), ℝ)) :
      (r ^ finrank ℝ E)⁻¹ • T ψ = r ^ s • T φ ↔ T ψ = r ^ (s + finrank ℝ E) • T φ := by
    rw [inv_smul_eq_iff₀ (by positivity), smul_smul, mul_comm, Real.rpow_add hr, Real.rpow_natCast]
  constructor
  · intro h r hr φ ψ hψ
    rw [← key hr, ← compCLMOfContinuousLinearEquiv_smulLeft_apply hr hψ, h r hr, smul_apply]
  · intro h r hr
    ext φ
    set ψ := (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : E ≃L[ℝ] E).transportTestFunction
      ℝ (V := ⊤) (Ω := ⊤) (by simp) φ
    have hψ (x : E) : ψ x = φ (r⁻¹ • x) :=
      ContinuousLinearEquiv.transportTestFunction_apply _ _ _ _
    rw [compCLMOfContinuousLinearEquiv_smulLeft_apply hr hψ, smul_apply, key hr]
    exact h r hr φ ψ hψ

theorem isHomogeneous_zero : (0 : 𝓓'^{n}((⊤ : Opens E), F)).IsHomogeneous s := fun r _ ↦ by
  rw [map_zero, smul_zero]

theorem IsHomogeneous.add (hS : S.IsHomogeneous s) (hT : T.IsHomogeneous s) :
    (S + T).IsHomogeneous s := fun r hr ↦ by
  rw [map_add, hS r hr, hT r hr, smul_add]

theorem IsHomogeneous.const_smul (hT : T.IsHomogeneous s) (c : ℝ) : (c • T).IsHomogeneous s :=
  fun r hr ↦ by rw [map_smul, hT r hr, smul_comm]

/-- Applying a continuous linear map to the values preserves homogeneity. -/
theorem IsHomogeneous.mapCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] (hT : T.IsHomogeneous s) (A : F →L[ℝ] F') :
    (mapCLM A T).IsHomogeneous s := fun r hr ↦ by
  rw [← mapCLM_compCLMOfContinuousLinearEquiv, hT r hr, map_smul]

end General

/-- The point mass at the origin is homogeneous of degree `-dim E`. -/
theorem isHomogeneous_delta_zero :
    (delta 0 : 𝓓'^{n}((⊤ : Opens E), ℝ)).IsHomogeneous (-finrank ℝ E) := by
  refine isHomogeneous_iff_forall_apply.2 fun r _ φ ψ hψ ↦ ?_
  simp [hψ]

/-- A locally integrable function `f` such that `f (r x) = r ^ s f x` for almost every `x`, for each
`r > 0`, defines a distribution homogeneous of degree `s`. -/
theorem isHomogeneous_ofFun [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → F} (hf : LocallyIntegrable f μ)
    (hfs : ∀ r : ℝ, 0 < r → ∀ᵐ x ∂μ, f (r • x) = r ^ s • f x) :
    (ofFun ⊤ f μ n).IsHomogeneous s := fun r hr ↦ by
  rw [compCLMOfContinuousLinearEquiv_ofFun _ _ _ (hf.locallyIntegrableOn _), ← ofFun_smul]
  exact ofFun_congr_ae (ae_restrict_of_ae (hfs r hr))

end Distribution
