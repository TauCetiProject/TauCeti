/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.Analysis.Distribution.TestFunction.Basic

/-!
# Extension by zero for `D^{1,p}_0(Ω)`

For open sets `Ω ⊆ Ω'`, `TauCeti.D1p0.extendByZeroₗᵢ` embeds `D^{1,p}_0(Ω)` isometrically into
`D^{1,p}_0(Ω')` by extending the gradient field by zero. Taking `Ω'` to be the whole space lets
us apply whole-space estimates to elements of `D^{1,p}_0(Ω)` without any boundary regularity.

As in `TauCeti.Wkp0.extendByZeroₗᵢ` and `TauCeti.WpForm0.extendByZeroₗᵢ`, we first include
test functions on the smaller open set into those on the larger one, then extend the isometry
by density.
-/

public section

noncomputable section

namespace TauCeti.D1p0

open _root_.MeasureTheory TopologicalSpace
open scoped Distributions ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
  {Ω Ω' : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

section

variable [IsFiniteMeasureOnCompacts μ] (h : Ω ≤ Ω')

/-- Isometric extension by zero from `D^{1,p}_0(Ω)` to a larger open set. -/
def extendByZeroₗᵢ : D1p0 μ Ω p →ₗᵢ[ℝ] D1p0 μ Ω' p :=
  ((ofTestFunctionₗ μ Ω' p).comp (TestFunction.monoCLM ℝ).toLinearMap).extendOfIsometry
    denseRange_ofTestFunctionₗ (fun φ ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, norm_ofTestFunctionₗ,
        TestFunction.coe_monoCLM_of_le le_rfl h])

/-- A test function extends to the same test function on the larger open set. -/
@[simp]
theorem extendByZeroₗᵢ_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    extendByZeroₗᵢ h (ofTestFunctionₗ μ Ω p φ) =
      ofTestFunctionₗ μ Ω' p (TestFunction.monoCLM ℝ φ) := by
  rw [extendByZeroₗᵢ, LinearMap.extendOfIsometry_eq]
  rfl

/-- The gradient field of the extension is the extension by zero of the gradient field. -/
@[simp]
theorem coe_extendByZeroₗᵢ (u : D1p0 μ Ω p) :
    (extendByZeroₗᵢ h u : Lp E p (μ.restrict Ω')) =
      extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (u : Lp E p (μ.restrict Ω)) := by
  refine (denseRange_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p)).induction_on u
    (isClosed_eq (continuous_subtypeVal.comp (extendByZeroₗᵢ h).continuous)
      (LinearIsometry.continuous _ |>.comp continuous_subtypeVal)) ?_
  intro φ
  rw [extendByZeroₗᵢ_ofTestFunctionₗ, coe_ofTestFunctionₗ, coe_ofTestFunctionₗ]
  refine (extendByZeroLpₗᵢ_eq_of_ae_eq ℝ _ _
    (ae_of_all _ (Function.support_subset_iff'.1 (support_gradient_testFunction_subset φ)))
    (gradientTestFunctionLp_apply_ae p φ) ?_).symm
  simpa only [TestFunction.coe_monoCLM_of_le le_rfl h] using
    gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω') p (TestFunction.monoCLM ℝ φ)

/-- Extending by zero to the original open set leaves the element unchanged. -/
@[simp]
theorem extendByZeroₗᵢ_self (u : D1p0 μ Ω p) : extendByZeroₗᵢ le_rfl u = u := by
  apply Subtype.ext
  simp only [coe_extendByZeroₗᵢ, extendByZeroLpₗᵢ_self]

/-- Successive extensions by zero agree with extension along the composite inclusion. -/
@[simp]
theorem extendByZeroₗᵢ_extendByZeroₗᵢ {Ω'' : Opens E} (h' : Ω' ≤ Ω'') (u : D1p0 μ Ω p) :
    extendByZeroₗᵢ h' (extendByZeroₗᵢ h u) = extendByZeroₗᵢ (h.trans h') u := by
  apply Subtype.ext
  simp only [coe_extendByZeroₗᵢ, extendByZeroLpₗᵢ_extendByZeroLpₗᵢ]

end

/-- The Sobolev representative of a zero extension is the zero extension of the representative. -/
@[simp]
theorem sobolevEmbeddingL_extendByZeroₗᵢ [μ.IsAddHaarMeasure] (hq : q ≠ ∞)
    (hexp : q⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (h : Ω ≤ Ω') (u : D1p0 μ Ω p) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    sobolevEmbeddingL hexp (extendByZeroₗᵢ h u) =
      extendByZeroLpₗᵢ ℝ μ Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr h)
        (sobolevEmbeddingL hexp u) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine (denseRange_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p)).induction_on u
    (isClosed_eq ((sobolevEmbeddingL hexp).continuous.comp (extendByZeroₗᵢ h).continuous)
      (LinearIsometry.continuous _ |>.comp (sobolevEmbeddingL hexp).continuous)) ?_
  intro φ
  rw [extendByZeroₗᵢ_ofTestFunctionₗ, sobolevEmbeddingL_ofTestFunctionₗ hq,
    sobolevEmbeddingL_ofTestFunctionₗ hq]
  refine (extendByZeroLpₗᵢ_eq_of_ae_eq ℝ _ _ (ae_of_all _ fun _ hx ↦ φ.zero_on_compl hx)
    (testFunctionLp_apply_ae q φ) ?_).symm
  simpa only [TestFunction.coe_monoCLM_of_le le_rfl h] using
    testFunctionLp_apply_ae (mu := μ) (Omega := Ω') q (TestFunction.monoCLM ℝ φ)

end TauCeti.D1p0
