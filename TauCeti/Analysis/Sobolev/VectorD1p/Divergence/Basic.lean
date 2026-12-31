/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
public import TauCeti.Analysis.Sobolev.VectorD1p.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.InnerProductSpace.Trace.PostComp
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The divergence of a one-form in `D^{1,p}`

Let `E` be a Euclidean space, `V` a real Banach space, and `a ∈ D^{1,p}(E; E →L[ℝ] V)`, a `V`-valued
one-form with `a ∈ L^q` and `∇a ∈ Lᵖ`. Its divergence `div a = ∑ᵢ ∂ᵢ a(eᵢ)`, the trace of the weak
derivative, is the function `TauCeti.VectorD1p.divergenceL a ∈ Lᵖ(E; V)`.

## Main declarations

* `TauCeti.VectorD1p.divergenceL`: the divergence, a continuous linear map to `Lᵖ(E; V)`.
* `TauCeti.VectorD1p.integral_smul_divergenceL`: it is the divergence in the sense of distributions.
* `TauCeti.VectorD1p.divergenceL_compVectorD1pL`: it commutes with a continuous linear map of the
  values.
* `TauCeti.VectorD1p.divergenceL_ofTestFunctionₗ`: the divergence of a test function.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal

namespace TauCeti

namespace VectorD1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

section FiniteMeasureOnCompacts

variable [IsFiniteMeasureOnCompacts μ]

variable (μ V q p) in
/-- **The divergence** `div a = ∑ᵢ ∂ᵢ a(eᵢ)` of a one-form `a ∈ D^{1,p}(E; E →L[ℝ] V)`, in
`Lᵖ(E; V)`: the trace of the weak derivative. -/
def divergenceL : VectorD1p μ ⊤ (E →L[ℝ] V) q p →L[ℝ] Lp V p μ :=
  ((traceL : (E →L[ℝ] E →L[ℝ] V) →L[ℝ] V).compLpL p μ).comp (weakFDerivTopL μ (E →L[ℝ] V) q p)

/-- The divergence of `a` is the trace composed with the weak derivative of `a`, in `Lᵖ(E; V)`. -/
theorem divergenceL_apply (a : VectorD1p μ ⊤ (E →L[ℝ] V) q p) :
    divergenceL μ V q p a = traceL.compLp (weakFDerivTopL μ (E →L[ℝ] V) q p a) := (rfl)

theorem coeFn_divergenceL (a : VectorD1p μ ⊤ (E →L[ℝ] V) q p) :
    divergenceL μ V q p a =ᵐ[μ] fun x ↦ traceL (weakFDerivTopL μ (E →L[ℝ] V) q p a x) :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- **`divergenceL a` is the divergence of `a` in the sense of distributions**:
`∫ ψ div a = -∫ a(∇ψ)` for every test function `ψ`. -/
theorem integral_smul_divergenceL (a : VectorD1p μ ⊤ (E →L[ℝ] V) q p)
    (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ψ x • divergenceL μ V q p a x ∂μ =
      -∫ x, valueTopL μ (E →L[ℝ] V) q p a x (gradient (ψ : E → ℝ) x) ∂μ := by
  rw [(hasWeakFDerivOn_top a).integral_apply_gradient_eq_neg_integral_smul_traceL ψ, neg_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_divergenceL a] with x hx
  rw [hx]

/-- The divergence commutes with a continuous linear map `L : V →L[ℝ] W` of the values. -/
@[simp]
theorem divergenceL_compVectorD1pL {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (L : V →L[ℝ] W) (a : VectorD1p μ ⊤ (E →L[ℝ] V) q p) :
    divergenceL μ W q p ((ContinuousLinearMap.compL ℝ E V W L).compVectorD1pL μ ⊤ q p a) =
      L.compLp (divergenceL μ V q p a) := by
  simp only [divergenceL_apply, ContinuousLinearMap.weakFDerivTopL_compVectorD1pL,
    ContinuousLinearMap.compLp_compLp]
  congr 1
  ext H
  simp

end FiniteMeasureOnCompacts

/-- The divergence of a test function `χ` is the class of the trace of its derivative. -/
@[simp]
theorem divergenceL_ofTestFunctionₗ [μ.IsAddHaarMeasure] (χ : 𝓓((⊤ : Opens E), E →L[ℝ] V)) :
    divergenceL μ V q p (ofTestFunctionₗ μ ⊤ (E →L[ℝ] V) q p χ) =
      TestFunction.ambientToLp ℝ p μ
        (TestFunction.postcompCLM traceL (TestFunction.fderivCLM ℝ ⊤ ⊤ χ)) := by
  simp only [divergenceL_apply, weakFDerivTopL_ofTestFunctionₗ,
    TestFunction.ambientToLp_eq_toLp_toSchwartzMapCLM, TestFunction.toSchwartzMapCLM_postcompCLM,
    SchwartzMap.toLp_postcompCLM]

end VectorD1p

end TauCeti
