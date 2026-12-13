/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.HeisenbergModel.Model

/-!
# The Hilbert space completion of a reproducing model

Let `M(β, e)` be the reproducing model of a vacuum `e` (`TauCeti.ReproducingModel`). Besides its
`L¹` norm it carries the form `⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)`
(`TauCeti.ReproducingModel.innerSL`), which is positive definite
(`TauCeti.ReproducingModel.eq_zero_of_innerSL_self`). The type synonym
`TauCeti.ReproducingModel.PreHilbert` is `M(β, e)` with the norm and inner product of this form
in place of the `L¹` norm; a synonym is needed because the model already has the `L¹` norm as an
instance. Its completion `TauCeti.ReproducingModel.HilbertCompletion` is the completion of
`M(β, e)` for `⟨·, ·⟩`, a Hilbert space in which `M(β, e)` is a dense subspace.

## Main definitions

* `TauCeti.ReproducingModel.PreHilbert`: the model with the inner product `⟨·, ·⟩`.
* `TauCeti.ReproducingModel.toPreHilbert`: the identity of the model, as a linear equivalence
  onto the synonym.
* `TauCeti.ReproducingModel.HilbertCompletion`: the completion of the model for `⟨·, ·⟩`.
* `TauCeti.ReproducingModel.toHilbertCompletion`: the linear map of the model into it.

## Main results

* `TauCeti.ReproducingModel.inner_toPreHilbert`, `TauCeti.ReproducingModel.norm_toPreHilbert_sq`:
  the inner product is `⟨v, w⟩`, and the squared norm is `∫ |v(x)|² dμ(x)`.
* `TauCeti.ReproducingModel.inner_toHilbertCompletion`,
  `TauCeti.ReproducingModel.denseRange_toHilbertCompletion`: the model maps into its completion
  preserving `⟨·, ·⟩`, with dense range.
-/

public noncomputable section

open MeasureTheory UniformSpace
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W]
  {β : HeisenbergDatum W} {μ : Measure W} {e : W → ℂ} [β.IsVacuum μ e]

namespace ReproducingModel

variable (β μ e) in
/-- The reproducing model `M(β, e)` with the norm and inner product of the form
`⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)` in place of its `L¹` norm: a pre-Hilbert space. -/
@[expose] def PreHilbert : Type _ := ReproducingModel β μ e

instance : AddCommGroup (PreHilbert β μ e) :=
  inferInstanceAs (AddCommGroup (ReproducingModel β μ e))

instance : Module ℂ (PreHilbert β μ e) :=
  inferInstanceAs (Module ℂ (ReproducingModel β μ e))

/-- The identity of `M(β, e)`, as a linear equivalence onto the synonym carrying `⟨·, ·⟩`. -/
def toPreHilbert : ReproducingModel β μ e ≃ₗ[ℂ] PreHilbert β μ e :=
  LinearEquiv.refl ℂ _

variable [SecondCountableTopology W]

/-- The form `⟨·, ·⟩` as an inner product on the synonym: it is positive definite by
`TauCeti.ReproducingModel.eq_zero_of_innerSL_self`. -/
@[instance_reducible]
def preHilbertCore : InnerProductSpace.Core ℂ (PreHilbert β μ e) where
  inner v w := innerSL (toPreHilbert.symm v) (toPreHilbert.symm w)
  conj_inner_symm v w := conj_innerSL _ _
  re_inner_nonneg v := by
    rw [innerSL_self, RCLike.re_to_complex, Complex.ofReal_re]
    exact integral_nonneg fun _ ↦ by positivity
  add_left v w u := by simp
  smul_left v w c := by simp
  definite v h := toPreHilbert.symm.injective <| by
    rw [map_zero]
    exact eq_zero_of_innerSL_self h

/-- The norm `‖v‖ = (∫ |v(x)|² dμ(x))^{1/2}` of the pre-Hilbert space of the model. -/
instance : NormedAddCommGroup (PreHilbert β μ e) :=
  letI := preHilbertCore (β := β) (μ := μ) (e := e)
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- The inner product `⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)` of the pre-Hilbert space of the
model. -/
instance : InnerProductSpace ℂ (PreHilbert β μ e) :=
  InnerProductSpace.ofCore (preHilbertCore (β := β) (μ := μ) (e := e)).toCore

/-- The inner product of the pre-Hilbert space of the model is the form `⟨·, ·⟩`. -/
@[simp]
theorem inner_toPreHilbert (v w : ReproducingModel β μ e) :
    ⟪toPreHilbert v, toPreHilbert w⟫_ℂ = innerSL v w :=
  (rfl)

/-- The squared norm of the pre-Hilbert space of the model is `∫ |v(x)|² dμ(x)`. -/
theorem norm_toPreHilbert_sq (v : ReproducingModel β μ e) :
    ‖toPreHilbert v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toPreHilbert, innerSL_self, RCLike.re_to_complex,
    Complex.ofReal_re]

variable (β μ e) in
/-- The *Hilbert space completion* of the reproducing model `M(β, e)` for the inner product
`⟨v, w⟩ = ∫ conj (v x) * w x dμ(x)`. -/
abbrev HilbertCompletion : Type _ := Completion (PreHilbert β μ e)

/-- The linear map of the reproducing model into its Hilbert space completion. -/
def toHilbertCompletion : ReproducingModel β μ e →ₗ[ℂ] HilbertCompletion β μ e :=
  Completion.toComplₗᵢ.toLinearMap ∘ₗ toPreHilbert.toLinearMap

/-- `toHilbertCompletion v` is the image of `v` under the embedding into the completion. -/
theorem toHilbertCompletion_apply (v : ReproducingModel β μ e) :
    toHilbertCompletion v = (toPreHilbert v : HilbertCompletion β μ e) :=
  (rfl)

/-- The map into the Hilbert space completion preserves the inner product `⟨·, ·⟩`. -/
@[simp]
theorem inner_toHilbertCompletion (v w : ReproducingModel β μ e) :
    ⟪toHilbertCompletion v, toHilbertCompletion w⟫_ℂ = innerSL v w := by
  rw [toHilbertCompletion_apply, toHilbertCompletion_apply, Completion.inner_coe,
    inner_toPreHilbert]

/-- The reproducing model is dense in its Hilbert space completion. -/
theorem denseRange_toHilbertCompletion :
    DenseRange (toHilbertCompletion (β := β) (μ := μ) (e := e)) := by
  simpa only [DenseRange, toHilbertCompletion, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearIsometry.coe_toLinearMap, Completion.coe_toComplₗᵢ,
    toPreHilbert.surjective.range_comp] using Completion.denseRange_coe

end ReproducingModel

end TauCeti
