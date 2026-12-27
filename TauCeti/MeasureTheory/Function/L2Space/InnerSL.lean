/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Covector fields of `Lᵖ` functions

A function `h` with values in an inner product space `E` gives the covector field `z ↦ ⟪h z, ·⟫`.
Since `innerSL` is an isometry, the two have the same `Lᵖ` seminorm
(`MeasureTheory.eLpNorm_innerSL_comp`), and for `h ∈ L²(μ, E)` a field `η` almost everywhere equal
to `z ↦ ⟪h z, ·⟫` is square integrable, with `∫ ‖η‖² = ‖h‖²`
(`MeasureTheory.Lp.integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq`). This is how an element
of `L²` orthogonal to the range of an operator is compared with a regular covector field
representing it.

Conversely, a covector field `η` gives the vector field `η♯ = (toDual 𝕜 E).symm ∘ η`. It is in
`Lᵖ` when `η` is continuous with compact support
(`Continuous.memLp_toDual_symm_of_hasCompactSupport`), and the covector field of the class of
`η♯` in `Lᵖ` is `η` almost everywhere (`MeasureTheory.MemLp.innerSL_toLp_toDual_symm_ae_eq`).
-/

public section

open scoped ENNReal

/-- The covector field `z ↦ ⟪h z, ·⟫` of a function `h` has the same `Lᵖ` seminorm as `h`. -/
@[simp]
theorem MeasureTheory.eLpNorm_innerSL_comp {α 𝕜 E : Type*} [MeasurableSpace α] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (h : α → E) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun z ↦ innerSL 𝕜 (h z)) p μ = eLpNorm h p μ := by
  simp only [← InnerProductSpace.toContinuousLinearMap_toDualMap,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.eLpNorm_comp]

namespace MeasureTheory.Lp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A covector field almost everywhere equal to `⟪h, ·⟫` for `h ∈ L²(μ, E)` is square integrable,
and the integral of its squared norm is the squared norm of `h`. -/
theorem integral_norm_sq_eq_and_integrable_of_innerSL_ae_eq {h : Lp E 2 μ}
    {η : α → E →L[𝕜] 𝕜} (hae : (fun z ↦ innerSL 𝕜 (h z)) =ᵐ[μ] η) :
    ∫ z, ‖η z‖ ^ 2 ∂μ = ‖h‖ ^ 2 ∧ Integrable (fun z ↦ ‖η z‖ ^ 2) μ := by
  have hn : (fun z ↦ ‖η z‖ ^ 2) =ᵐ[μ] fun z ↦ ‖h z‖ ^ 2 :=
    hae.mono fun z hz ↦ by
      simp only at hz ⊢
      rw [← hz, innerSL_apply_norm]
  have hm : MemLp (⇑h) ((2 : ℕ) : ℝ≥0∞) μ := by simpa using Lp.memLp h
  exact ⟨by rw [integral_congr_ae hn, Lp.integral_norm_sq_eq_norm_sq],
    (hm.integrable_norm_pow two_ne_zero).congr hn.symm⟩

end MeasureTheory.Lp

/-- The vector field `η♯` dual to a continuous covector field `η` with compact support is in `Lᵖ`
for a measure that is finite on compact sets. -/
theorem Continuous.memLp_toDual_symm_of_hasCompactSupport {α 𝕜 E : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {η : α → E →L[𝕜] 𝕜} (hη : Continuous η)
    (hηc : HasCompactSupport η) {p : ℝ≥0∞} :
    MeasureTheory.MemLp (fun z ↦ (InnerProductSpace.toDual 𝕜 E).symm (η z)) p μ :=
  ((InnerProductSpace.toDual 𝕜 E).symm.continuous.comp hη).memLp_of_hasCompactSupport
    (hηc.comp_left (map_zero _))

namespace MeasureTheory.MemLp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The covector field of the class in `Lᵖ` of the vector field `η♯` dual to a covector field `η`
is `η` almost everywhere. -/
theorem innerSL_toLp_toDual_symm_ae_eq {η : α → E →L[𝕜] 𝕜} {p : ℝ≥0∞}
    (h : MemLp (fun z ↦ (InnerProductSpace.toDual 𝕜 E).symm (η z)) p μ) :
    (fun z ↦ innerSL 𝕜 (h.toLp _ z)) =ᵐ[μ] η :=
  h.coeFn_toLp.mono fun z hz ↦ by simp only [hz, InnerProductSpace.innerSL_toDual_symm]

end MeasureTheory.MemLp
