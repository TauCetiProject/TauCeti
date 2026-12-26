/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model
public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm.Completion

/-!
# The Hilbert space completion of a reproducing model

Let `M(β, e)` be the reproducing model of a vacuum `e` (`TauCeti.ReproducingModel`). Besides its
`L¹` norm it carries the form `⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)`
(`TauCeti.ReproducingModel.innerSL`), which is hermitian (`TauCeti.ReproducingModel.conj_innerSL`)
and positive definite (`TauCeti.ReproducingModel.re_innerSL_self_pos`), so positive definite as a
sesquilinear form (`LinearMap.IsPosDef`). Its pairing space `LinearMap.PairingSpace` is `M(β, e)`
with the norm and inner product of the form in place of the `L¹` norm; a type synonym is needed
because the model already has the `L¹` norm as an instance. Its completion
`TauCeti.ReproducingModel.HilbertCompletion` is the completion of `M(β, e)` for `⟨·, ·⟩`, a Hilbert
space in which `M(β, e)` is a dense subspace.

The completion is the general construction `ContinuousLinearMap.HilbertCompletion` of
`TauCeti.Analysis.InnerProductSpace.SesquilinearForm.Completion` for the form `⟨·, ·⟩`, and the
general API applies: the embedding preserves `⟨·, ·⟩` and has dense range
(`ContinuousLinearMap.inner_toHilbertCompletion`,
`ContinuousLinearMap.denseRange_toHilbertCompletion`), bounded operators out of the completion are
determined on the model (`ContinuousLinearMap.ext_toHilbertCompletion`), and an operator of the
model preserving `⟨·, ·⟩`, or a linear map of the model into a Hilbert space turning `⟨·, ·⟩` into
the inner product, extends to a linear isometry of the completion
(`ContinuousLinearMap.hilbertCompletionIsometry`,
`ContinuousLinearMap.fromHilbertCompletionIsometry`).

## Main definitions

* `TauCeti.ReproducingModel.HilbertCompletion`: the completion of the model for `⟨·, ·⟩`.
* `TauCeti.ReproducingModel.toHilbertCompletion`: the embedding of the model into it, a bounded
  operator for the `L¹` norm of the model.

## Main results

* `TauCeti.ReproducingModel.norm_toHilbertCompletion_sq`: the squared norm of the completion on
  the model is `‖toHilbertCompletion v‖ ^ 2 = ∫ |v(x)|² dμ(x)`.
* `TauCeti.ReproducingModel.norm_toHilbertCompletion_le`: the embedding is bounded for the `L¹`
  norm of the model, `‖toHilbertCompletion v‖ ≤ ‖v‖`.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W]
  {β : HeisenbergDatum W} {μ : Measure W} {e : W → ℂ} [β.IsVacuum μ e]

namespace ReproducingModel

variable [SecondCountableTopology W]

variable (β μ e) in
/-- The *Hilbert space completion* of the reproducing model `M(β, e)` for the inner product
`⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)`: the completion `ContinuousLinearMap.HilbertCompletion` of the
form `TauCeti.ReproducingModel.innerSL`. -/
abbrev HilbertCompletion : Type _ :=
  (innerSL (β := β) (μ := μ) (e := e)).HilbertCompletion (conj_innerSL · ·) re_innerSL_self_pos

/-- The embedding of the reproducing model into its Hilbert space completion, the embedding
`ContinuousLinearMap.toHilbertCompletion` of the form `TauCeti.ReproducingModel.innerSL`. -/
abbrev toHilbertCompletion : ReproducingModel β μ e →L[ℂ] HilbertCompletion β μ e :=
  innerSL.toHilbertCompletion (conj_innerSL · ·) re_innerSL_self_pos

/-- The squared norm of the Hilbert space completion on the model is
`‖toHilbertCompletion v‖ ^ 2 = ∫ |v(x)|² dμ(x)`. -/
theorem norm_toHilbertCompletion_sq (v : ReproducingModel β μ e) :
    ‖toHilbertCompletion v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.inner_toHilbertCompletion,
    innerSL_self, RCLike.re_to_complex, Complex.ofReal_re]

/-- The embedding of the model into its Hilbert space completion is bounded for the `L¹` norm of
the model: `‖toHilbertCompletion v‖ ≤ ‖v‖`, since `|v x| ≤ ‖v‖` for every `x`. -/
theorem norm_toHilbertCompletion_le (v : ReproducingModel β μ e) :
    ‖toHilbertCompletion v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  calc ‖toHilbertCompletion v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := norm_toHilbertCompletion_sq v
    _ ≤ ∫ x, ‖v‖ * ‖v x‖ ∂μ :=
        integral_mono (integrable_norm_sq v) (v.integrable.norm.const_mul _) fun x ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (norm_apply_le v x) (norm_nonneg _)
    _ = ‖v‖ ^ 2 := by rw [integral_const_mul, ← norm_eq_integral_norm, sq]

end ReproducingModel

end TauCeti
