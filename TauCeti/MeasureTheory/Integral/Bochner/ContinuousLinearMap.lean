/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Evaluating integrals of continuous bilinear and alternating maps

Integration of a curried continuous bilinear map commutes with evaluation in both arguments,
without a completeness assumption on the codomain
(`ContinuousLinearMap.integral_apply_apply`). Evaluation at a family of vectors passes under
the Bochner integral of continuous alternating maps with values in a complete space
(`ContinuousAlternatingMap.integral_apply`), as Mathlib's `ContinuousMultilinearMap.integral_apply`
does for multilinear maps.

A continuous linear map commutes with the average of an integrable function
(`ContinuousLinearMap.average_comp_comm`), as Mathlib's `ContinuousLinearMap.integral_comp_comm`
does with the integral.

Applying a continuous linear map `L` to a function multiplies the integral of its squared norm by
at most `‖L‖²` (`ContinuousLinearMap.integral_norm_apply_sq_le`), as for the energy of a map
composed with a linear change of coordinates.

The Bochner integral of an integrable function taking values almost everywhere in a closed
submodule `K` belongs to `K` (`MeasureTheory.integral_mem_of_isClosed`), proved by passing the
quotient projection `K.mkQL` under the integral.

For integrable real functions `f` and `g`, the integral of the complex function `f + g i` is
`∫ f + (∫ g) i` (`TauCeti.integral_ofReal_add_ofReal_mul_I`). Mathlib's `integral_re_add_im`
gives the same splitting starting from a complex-valued function.
-/

public section

open MeasureTheory

namespace ContinuousLinearMap

variable {X H₁ H₂ E 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X}
  [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The integral of an integrable family of curried continuous bilinear maps can be evaluated
in two directions by integrating its pointwise evaluation. -/
theorem integral_apply_apply {φ : X → H₁ →L[𝕜] H₂ →L[𝕜] E}
    (hφ : Integrable φ μ) (v : H₁) (w : H₂) :
    (∫ x, φ x ∂μ) v w = ∫ x, φ x v w ∂μ := by
  rw [integral_apply hφ v, integral_apply (hφ.apply_continuousLinearMap v) w]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {X E F 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A continuous linear map commutes with the average of an integrable function. -/
theorem average_comp_comm (L : E →L[𝕜] F) {f : X → E} (hf : Integrable f μ) :
    ⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ) :=
  L.integral_comp_comm hf.to_average

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {X 𝕜 F G : Type*} [MeasurableSpace X] {μ : Measure X} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Applying a continuous linear map `L` to a function `f` multiplies the integral of its squared
norm by at most `‖L‖²`: `∫ ‖L ∘ f‖² ≤ ‖L‖² ∫ ‖f‖²`. -/
theorem integral_norm_apply_sq_le (L : F →L[𝕜] G) {f : X → F}
    (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    ∫ x, ‖L (f x)‖ ^ 2 ∂μ ≤ ‖L‖ ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) (hf.const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (f x)) 2

end ContinuousLinearMap

namespace ContinuousAlternatingMap

variable {X E F ι 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [CompleteSpace F] [Fintype ι]

/-- Evaluation of continuous alternating maps with values in a complete space passes under the
Bochner integral. -/
theorem integral_apply {φ : X → E [⋀^ι]→L[𝕜] F} (hφ : Integrable φ μ) (v : ι → E) :
    (∫ x, φ x ∂μ) v = ∫ x, φ x v ∂μ :=
  (((ContinuousMultilinearMap.apply 𝕜 (fun _ : ι ↦ E) F v).comp
    (toContinuousMultilinearMapCLM 𝕜)).integral_comp_comm hφ).symm

end ContinuousAlternatingMap

namespace MeasureTheory

/-- The Bochner integral of an integrable function taking values almost everywhere in a closed
submodule `K` lies in `K`. -/
theorem integral_mem_of_isClosed {E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : Submodule 𝕜 E} (hK : _root_.IsClosed (K : Set E)) {f : α → E}
    (hf : Integrable f μ) (hmem : ∀ᵐ a ∂μ, f a ∈ K) :
    ∫ a, f a ∂μ ∈ K := by
  -- Bring `hK` into typeclass scope for `Submodule.Quotient.normedAddCommGroup` used by `K.mkQL`.
  have : _root_.IsClosed (K : Set E) := hK
  have hmk_eq_zero (x : E) : K.mkQL x = 0 ↔ x ∈ K := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [← hmk_eq_zero, ← K.mkQL.integral_comp_comm hf]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmem] with a ha
  exact (hmk_eq_zero (f a)).2 ha

end MeasureTheory

namespace TauCeti

/-- The integral of `f + g i` for integrable real functions `f` and `g` is
`∫ f + (∫ g) i`. -/
theorem integral_ofReal_add_ofReal_mul_I {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, ((f x : ℂ) + (g x : ℂ) * Complex.I) ∂μ =
      (∫ x, f x ∂μ : ℝ) + (∫ x, g x ∂μ : ℝ) * Complex.I := by
  have hf' : Integrable (fun x ↦ (f x : ℂ)) μ := hf.ofReal
  have hg' : Integrable (fun x ↦ (g x : ℂ) * Complex.I) μ := hg.ofReal.mul_const Complex.I
  rw [integral_add hf' hg']
  simp [integral_mul_const, integral_complex_ofReal]

end TauCeti
