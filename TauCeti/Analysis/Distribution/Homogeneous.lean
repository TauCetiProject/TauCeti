/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Topology.Algebra.Module.Equiv.SMul

/-!
# Homogeneous distributions

A distribution `T` on a real normed space `E` of dimension `d` is homogeneous of degree `s` if its
pullback along each dilation `x ↦ r x`, `r > 0`, is `r ^ s T`. On test functions this reads
`T (φ (r⁻¹ x)) = r ^ (s + d) T φ`. A locally integrable function `f` with `f (r x) = r ^ s f x`
defines a homogeneous distribution of degree `s`, for instance `‖x‖ ^ s`, and the point mass at the
origin is homogeneous of degree `-d`. A directional derivative lowers the degree
by one.

## Main declarations

* `Distribution.IsHomogeneous`: homogeneity of a distribution on `E`.
* `Distribution.isHomogeneous_iff_forall_apply`: homogeneity in terms of test functions.
* `Distribution.IsHomogeneous.lineDerivOp`, `Distribution.IsHomogeneous.iteratedLineDerivOp`:
  derivatives of homogeneous distributions.
* `Distribution.isHomogeneous_ofFun`: the distribution of a homogeneous function.
* `Distribution.isHomogeneous_ofFun_norm_rpow`: the distribution of `‖x‖ ^ s`.
* `Distribution.isHomogeneous_delta_zero`: the point mass at the origin.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 3.2.
-/

public section

noncomputable section

open LineDeriv MeasureTheory Module Set TopologicalSpace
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
    rw [← key hr, ← compCLMOfContinuousLinearEquiv_smulLeft_apply hr (by simp) hψ, h r hr,
      smul_apply]
  · intro h r hr
    ext φ
    set ψ := (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : E ≃L[ℝ] E).transportTestFunction
      ℝ (V := ⊤) (Ω := ⊤) (by simp) φ
    have hψ (x : E) : ψ x = φ (r⁻¹ • x) := by
      rw [ContinuousLinearEquiv.transportTestFunction_apply,
        ContinuousLinearEquiv.smulLeft_symm_apply, Units.smul_def, Units.val_inv_eq_inv_val,
        Units.val_mk0]
    rw [compCLMOfContinuousLinearEquiv_smulLeft_apply hr (by simp) hψ, smul_apply, key hr]
    exact h r hr φ ψ hψ

@[simp]
theorem isHomogeneous_zero : (0 : 𝓓'^{n}((⊤ : Opens E), F)).IsHomogeneous s := fun r _ ↦ by
  rw [map_zero, smul_zero]

theorem IsHomogeneous.add (hS : S.IsHomogeneous s) (hT : T.IsHomogeneous s) :
    (S + T).IsHomogeneous s := fun r hr ↦ by
  rw [map_add, hS r hr, hT r hr, smul_add]

theorem IsHomogeneous.const_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] [ContinuousConstSMul 𝕜 F] (hT : T.IsHomogeneous s) (c : 𝕜) :
    (c • T).IsHomogeneous s :=
  fun r hr ↦ by rw [compCLMOfContinuousLinearEquiv_smul, hT r hr, smul_comm (r ^ s) c T]

/-- Applying a continuous linear map to the values preserves homogeneity. -/
theorem IsHomogeneous.mapCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] (hT : T.IsHomogeneous s) (A : F →L[ℝ] F') :
    (mapCLM A T).IsHomogeneous s := fun r hr ↦ by
  rw [← mapCLM_compCLMOfContinuousLinearEquiv, hT r hr, map_smul]

/-- **Derivatives of homogeneous distributions.** A directional derivative of a distribution
homogeneous of degree `s` is homogeneous of degree `s - 1`. -/
theorem IsHomogeneous.lineDerivOp {T : 𝓓'((⊤ : Opens E), F)} (hT : T.IsHomogeneous s) (v : E) :
    (∂_{v} T).IsHomogeneous (s - 1) := fun r hr ↦ by
  rw [compCLMOfContinuousLinearEquiv_lineDerivOp, hT r hr,
    ContinuousLinearEquiv.smulLeft_symm_apply, Units.smul_def, Units.val_inv_eq_inv_val,
    Units.val_mk0, lineDerivOp_left_smul, lineDerivOp_smul, smul_smul, inv_mul_eq_div,
    ← Real.rpow_sub_one hr.ne']

/-- An iterated directional derivative of order `m` of a distribution homogeneous of degree `s` is
homogeneous of degree `s - m`. -/
theorem IsHomogeneous.iteratedLineDerivOp {T : 𝓓'((⊤ : Opens E), F)} (hT : T.IsHomogeneous s)
    {m : ℕ} (v : Fin m → E) : (∂^{v} T).IsHomogeneous (s - m) := by
  induction m with
  | zero => simpa using hT
  | succ m ih =>
    rw [iteratedLineDerivOp_succ_left]
    convert (ih (Fin.tail v)).lineDerivOp (v 0) using 1
    push_cast
    ring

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

/-- **The homogeneous distribution `‖x‖ ^ s`.** The function `‖x‖ ^ s` defines a distribution
homogeneous of degree `s`. On a space of dimension `d` it is locally integrable exactly when
`s > -d`; otherwise its distribution is zero. -/
theorem isHomogeneous_ofFun_norm_rpow [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] :
    (ofFun ⊤ (fun x : E ↦ ‖x‖ ^ s) μ n : 𝓓'^{n}((⊤ : Opens E), ℝ)).IsHomogeneous s := by
  by_cases hf : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ s) μ
  · refine isHomogeneous_ofFun hf fun r hr ↦ ae_of_all _ fun x ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x), smul_eq_mul]
  · rw [ofFun_eq_zero fun h ↦ hf (locallyIntegrableOn_univ.1 (by simpa using h))]
    exact isHomogeneous_zero

end Distribution
