/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.HeisenbergModel.Model
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend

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
* `TauCeti.ReproducingModel.toHilbertCompletionCLM`: the embedding as a bounded operator for the
  `L¹` norm of the model.
* `TauCeti.ReproducingModel.completionIsometry`: the linear isometry of the completion that
  extends an operator of the model preserving `⟨·, ·⟩`.
* `TauCeti.ReproducingModel.extendIsometry`: the linear isometry of the completion into a Hilbert
  space that extends a linear map of the model turning `⟨·, ·⟩` into the inner product.

## Main results

* `TauCeti.ReproducingModel.inner_toPreHilbert`, `TauCeti.ReproducingModel.norm_toPreHilbert_sq`:
  the inner product is `⟨v, w⟩`, and the squared norm is `∫ |v(x)|² dμ(x)`.
* `TauCeti.ReproducingModel.inner_toHilbertCompletion`,
  `TauCeti.ReproducingModel.denseRange_toHilbertCompletion`: the model maps into its completion
  preserving `⟨·, ·⟩`, with dense range.
* `TauCeti.ReproducingModel.norm_toHilbertCompletion_le`,
  `TauCeti.ReproducingModel.continuous_toHilbertCompletion`: the embedding is bounded for the `L¹`
  norm of the model, `‖toHilbertCompletion v‖ ≤ ‖v‖`, hence continuous.
* `TauCeti.ReproducingModel.ext_toHilbertCompletion`,
  `TauCeti.ReproducingModel.completionIsometry_toHilbertCompletion`: bounded operators out of the
  completion are determined on the model, and `completionIsometry T` sends
  `toHilbertCompletion v` to `toHilbertCompletion (T v)`.
* `TauCeti.ReproducingModel.extendIsometry_toHilbertCompletion`: `extendIsometry T` sends
  `toHilbertCompletion v` to `T v`.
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

/-- The embedding of the model into its Hilbert space completion is bounded for the `L¹` norm of
the model: `‖toHilbertCompletion v‖ ≤ ‖v‖`, since `|v x| ≤ ‖v‖` for every `x`. -/
theorem norm_toHilbertCompletion_le (v : ReproducingModel β μ e) :
    ‖toHilbertCompletion v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  calc ‖toHilbertCompletion v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
        rw [toHilbertCompletion_apply, Completion.norm_coe, norm_toPreHilbert_sq]
    _ ≤ ∫ x, ‖v‖ * ‖v x‖ ∂μ :=
        integral_mono (integrable_norm_sq v) (v.integrable.norm.const_mul _) fun x ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (norm_apply_le v x) (norm_nonneg _)
    _ = ‖v‖ ^ 2 := by rw [integral_const_mul, ← norm_eq_integral_norm, sq]

variable (β μ e) in
/-- The embedding of the model into its Hilbert space completion, as a bounded operator of norm
at most `1` for the `L¹` norm of the model
(`TauCeti.ReproducingModel.norm_toHilbertCompletion_le`). -/
def toHilbertCompletionCLM : ReproducingModel β μ e →L[ℂ] HilbertCompletion β μ e :=
  toHilbertCompletion.mkContinuous 1 fun v ↦ by simpa using norm_toHilbertCompletion_le v

/-- `toHilbertCompletionCLM β μ e` acts as `toHilbertCompletion`. -/
@[simp]
theorem toHilbertCompletionCLM_apply (v : ReproducingModel β μ e) :
    toHilbertCompletionCLM β μ e v = toHilbertCompletion v :=
  (rfl)

/-- The embedding of the model into its Hilbert space completion is continuous for the `L¹` norm
of the model. -/
@[fun_prop]
theorem continuous_toHilbertCompletion :
    Continuous (toHilbertCompletion : ReproducingModel β μ e → HilbertCompletion β μ e) :=
  (toHilbertCompletionCLM β μ e).continuous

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

/-- Two bounded operators out of the Hilbert space completion that agree on the image of the model
are equal. -/
theorem ext_toHilbertCompletion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A B : HilbertCompletion β μ e →L[ℂ] X}
    (h : ∀ v : ReproducingModel β μ e, A (toHilbertCompletion v) = B (toHilbertCompletion v)) :
    A = B :=
  DFunLike.coe_injective <| denseRange_toHilbertCompletion.equalizer A.continuous B.continuous
    (funext h)

section Extend

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- The extension to the Hilbert space completion of a linear map `T` of the model into a Hilbert
space `X` with `⟪T v, T w⟫ = ⟨v, w⟩`: the linear isometry of the completion into `X` sending
`toHilbertCompletion v` to `T v` (`TauCeti.ReproducingModel.extendIsometry_toHilbertCompletion`).
-/
def extendIsometry (T : ReproducingModel β μ e →ₗ[ℂ] X)
    (hT : ∀ v w, ⟪T v, T w⟫_ℂ = innerSL v w) : HilbertCompletion β μ e →ₗᵢ[ℂ] X :=
  ((T ∘ₗ toPreHilbert.symm.toLinearMap).isometryOfInner fun v w ↦ by
      obtain ⟨v, rfl⟩ := toPreHilbert.surjective v
      obtain ⟨w, rfl⟩ := toPreHilbert.surjective w
      simpa using hT v w).fromCompletion

/-- The extension of a linear map `T` with `⟪T v, T w⟫ = ⟨v, w⟩` sends `toHilbertCompletion v` to
`T v`. -/
@[simp]
theorem extendIsometry_toHilbertCompletion (T : ReproducingModel β μ e →ₗ[ℂ] X)
    (hT : ∀ v w, ⟪T v, T w⟫_ℂ = innerSL v w) (v : ReproducingModel β μ e) :
    extendIsometry T hT (toHilbertCompletion v) = T v := by
  rw [toHilbertCompletion_apply, extendIsometry, LinearIsometry.fromCompletion_apply_coe]
  simp

end Extend

/-- The extension to the Hilbert space completion of a linear operator `T` of the model that
preserves `⟨·, ·⟩`: the linear isometry of the completion sending `toHilbertCompletion v` to
`toHilbertCompletion (T v)` (`TauCeti.ReproducingModel.completionIsometry_toHilbertCompletion`). -/
def completionIsometry (T : ReproducingModel β μ e →ₗ[ℂ] ReproducingModel β μ e)
    (hT : ∀ v w, innerSL (T v) (T w) = innerSL v w) :
    HilbertCompletion β μ e →ₗᵢ[ℂ] HilbertCompletion β μ e :=
  extendIsometry (toHilbertCompletion ∘ₗ T) fun v w ↦ by simpa using hT v w

/-- The extension of an operator `T` that preserves `⟨·, ·⟩` sends `toHilbertCompletion v` to
`toHilbertCompletion (T v)`. -/
@[simp]
theorem completionIsometry_toHilbertCompletion
    (T : ReproducingModel β μ e →ₗ[ℂ] ReproducingModel β μ e)
    (hT : ∀ v w, innerSL (T v) (T w) = innerSL v w) (v : ReproducingModel β μ e) :
    completionIsometry T hT (toHilbertCompletion v) = toHilbertCompletion (T v) := by
  simp [completionIsometry]

end ReproducingModel

end TauCeti
