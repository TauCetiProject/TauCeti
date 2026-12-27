/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.TensorExtension.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The action of a scalar operator on finite sums of elementary tensors

Let `T : Lᵖ(μ) → L^q(ν)` be a linear map between scalar Lebesgue spaces and let `X` be a normed
space. Write `φ ⊗ x` for the class of `s ↦ φ(s) x`. On finite sums of elementary tensors the
formula

`T_X (∑ φᵢ ⊗ xᵢ) = ∑ (T φᵢ) ⊗ xᵢ`

always makes sense: the value does not depend on the representation of the class `∑ φᵢ ⊗ xᵢ`, for
all exponents `0 ≤ p, q ≤ ∞`, all measures, and also when no bounded operator
`Lᵖ(μ; X) → L^q(ν; X)` satisfies it. This file constructs this action
(`LinearMap.tensorRangeMap`) on the range of `MeasureTheory.Lp.tensorToLp`, which is the span of
the elementary tensors (`MeasureTheory.Lp.range_tensorToLp`).

* `LinearMap.coe_tensorRangeMap_toSpanSingleton_compLp`: `T_X (φ ⊗ x) = (T φ) ⊗ x`, and
  `LinearMap.eq_subtype_comp_tensorRangeMap_iff`: this determines the action.
* `LinearMap.tensorRangeMap_id`, `LinearMap.tensorRangeMap_comp`: functoriality in `T`.
* `LinearMap.coe_tensorRangeMap_compLp`: naturality in the fibre, for bounded operators `X → Y`
  acting pointwise, and `LinearMap.compLp_tensorRangeMap`: `l ∘ T_X f = T (l ∘ f)` for scalar
  tests `l`.
* `ContinuousLinearMap.HasTensorExtension.tensorExtension_eq_tensorRangeMap`: a tensor extension
  of a bounded operator `T` restricts to this action. For `p < ∞` and a Banach space `X`, a tensor
  extension exists exactly when the action is continuous for the norms of `Lᵖ(μ; X)` and
  `L^q(ν; X)` (`ContinuousLinearMap.hasTensorExtension_iff_continuous_tensorRangeMap`).

## Implementation notes

The map `MeasureTheory.Lp.tensorToLp` from the algebraic tensor product `Lᵖ(μ) ⊗ X` to
`Lᵖ(μ; X)` is injective (`MeasureTheory.Lp.tensorToLp_injective`), so `T ⊗ id` descends to its
range.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal TensorProduct

namespace LinearMap

variable {𝕜 S R X Y : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p q : ℝ≥0∞}

variable (X) in
/-- The action of a linear map `T : Lᵖ(μ) → L^q(ν)` on finite sums of elementary tensors in
`Lᵖ(μ; X)`: it sends the class of `s ↦ ∑ φᵢ(s) xᵢ` to the class of `t ↦ ∑ (T φᵢ)(t) xᵢ`. No bound
for the norms of `Lᵖ(μ; X)` and `L^q(ν; X)` is claimed. -/
def tensorRangeMap (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν) :
    range (Lp.tensorToLp 𝕜 X p μ) →ₗ[𝕜] range (Lp.tensorToLp 𝕜 X q ν) :=
  (Lp.tensorToLp 𝕜 X q ν).rangeRestrict ∘ₗ T.rTensor X ∘ₗ
    (LinearEquiv.ofInjective (Lp.tensorToLp 𝕜 X p μ) Lp.tensorToLp_injective).symm.toLinearMap

variable (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν)

/-- The action of `T` sends the image of `t ∈ Lᵖ(μ) ⊗ X` to the image of
`(T ⊗ id) t ∈ L^q(ν) ⊗ X`. -/
@[simp]
theorem tensorRangeMap_rangeRestrict (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    T.tensorRangeMap X ((Lp.tensorToLp 𝕜 X p μ).rangeRestrict t) =
      (Lp.tensorToLp 𝕜 X q ν).rangeRestrict (T.rTensor X t) := by
  have h : (LinearEquiv.ofInjective (Lp.tensorToLp 𝕜 X p μ) Lp.tensorToLp_injective).symm
      ((Lp.tensorToLp 𝕜 X p μ).rangeRestrict t) = t :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (LinearEquiv.ofInjective_apply _ t).symm)
  simp only [tensorRangeMap, comp_apply, LinearEquiv.coe_toLinearMap, h]

/-- **The tensor identity.** The action of `T` sends the class of `s ↦ φ(s) x` to the class of
`t ↦ (T φ)(t) x`. -/
@[simp]
theorem coe_tensorRangeMap_toSpanSingleton_compLp (φ : Lp 𝕜 p μ) (x : X) :
    (T.tensorRangeMap X ⟨(ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp φ,
      Lp.toSpanSingleton_compLp_mem_range_tensorToLp φ x⟩ : Lp X q ν) =
        (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (T φ) := by
  have hφ : (⟨_, Lp.toSpanSingleton_compLp_mem_range_tensorToLp φ x⟩ :
      range (Lp.tensorToLp 𝕜 X p μ)) = (Lp.tensorToLp 𝕜 X p μ).rangeRestrict (φ ⊗ₜ x) :=
    Subtype.ext (Lp.tensorToLp_tmul φ x).symm
  rw [hφ, tensorRangeMap_rangeRestrict, rTensor_tmul]
  exact Lp.tensorToLp_tmul (T φ) x

/-- **Uniqueness.** A linear map on the finite sums of elementary tensors is the action of `T`
exactly when it sends the class of `s ↦ φ(s) x` to the class of `t ↦ (T φ)(t) x` for all `φ` and
`x`. -/
theorem eq_subtype_comp_tensorRangeMap_iff
    (U : range (Lp.tensorToLp 𝕜 X p μ) →ₗ[𝕜] Lp X q ν) :
    U = (range (Lp.tensorToLp 𝕜 X q ν)).subtype ∘ₗ T.tensorRangeMap X ↔
      ∀ (φ : Lp 𝕜 p μ) (x : X),
        U ⟨(ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp φ,
          Lp.toSpanSingleton_compLp_mem_range_tensorToLp φ x⟩ =
          (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (T φ) := by
  refine ⟨?_, fun hU ↦ ?_⟩
  · rintro rfl φ x
    exact T.coe_tensorRangeMap_toSpanSingleton_compLp φ x
  rw [← cancel_right (Lp.tensorToLp 𝕜 X p μ).surjective_rangeRestrict]
  refine TensorProduct.ext' fun φ x ↦
    (congrArg U (Subtype.ext (Lp.tensorToLp_tmul φ x))).trans ((hU φ x).trans ?_)
  simp

variable (𝕜 X p μ) in
/-- The identity of `Lᵖ(μ)` acts as the identity. -/
@[simp]
theorem tensorRangeMap_id :
    (LinearMap.id : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 p μ).tensorRangeMap X = LinearMap.id := by
  ext1 f
  obtain ⟨t, rfl⟩ := (Lp.tensorToLp 𝕜 X p μ).surjective_rangeRestrict f
  rw [tensorRangeMap_rangeRestrict, rTensor_id, id_apply, id_apply]

/-- **Functoriality.** The action of a composite is the composite of the actions. -/
theorem tensorRangeMap_comp {S' : Type*} [MeasurableSpace S'] {μ' : Measure S'} {p' : ℝ≥0∞}
    (T₁ : Lp 𝕜 p' μ' →ₗ[𝕜] Lp 𝕜 p μ) :
    (T ∘ₗ T₁).tensorRangeMap X = T.tensorRangeMap X ∘ₗ T₁.tensorRangeMap X := by
  ext1 f
  obtain ⟨t, rfl⟩ := (Lp.tensorToLp 𝕜 X p' μ').surjective_rangeRestrict f
  simp only [comp_apply, tensorRangeMap_rangeRestrict, rTensor_comp]

/-- **Naturality in the fibre.** The action of `T` commutes with every bounded operator
`J : X → Y` acting pointwise. -/
theorem coe_tensorRangeMap_compLp (J : X →L[𝕜] Y) (f : range (Lp.tensorToLp 𝕜 X p μ)) :
    (T.tensorRangeMap Y ⟨J.compLp (f : Lp X p μ), J.compLp_mem_range_tensorToLp f.property⟩ :
      Lp Y q ν) = J.compLp (T.tensorRangeMap X f : Lp X q ν) := by
  obtain ⟨t, rfl⟩ := (Lp.tensorToLp 𝕜 X p μ).surjective_rangeRestrict f
  have h : (⟨J.compLp ((Lp.tensorToLp 𝕜 X p μ).rangeRestrict t : Lp X p μ),
      J.compLp_mem_range_tensorToLp (Subtype.property _)⟩ : range (Lp.tensorToLp 𝕜 Y p μ)) =
        (Lp.tensorToLp 𝕜 Y p μ).rangeRestrict ((J : X →ₗ[𝕜] Y).lTensor _ t) :=
    Subtype.ext (J.compLp_tensorToLp t)
  rw [h, tensorRangeMap_rangeRestrict, tensorRangeMap_rangeRestrict, ← lTensor_rTensor_comm]
  exact (J.compLp_tensorToLp _).symm

/-- The action of `T` commutes with scalar tests: `l ∘ T_X f = T (l ∘ f)` for `l ∈ X*`. -/
@[simp]
theorem compLp_tensorRangeMap (l : StrongDual 𝕜 X)
    (f : range (Lp.tensorToLp 𝕜 X p μ)) :
    l.compLp (T.tensorRangeMap X f : Lp X q ν) = T (l.compLp (f : Lp X p μ)) := by
  obtain ⟨t, rfl⟩ := (Lp.tensorToLp 𝕜 X p μ).surjective_rangeRestrict f
  rw [tensorRangeMap_rangeRestrict]
  exact l.compLp_tensorToLp_rTensor T t

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 S R X : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}

/-- A tensor extension of `T` restricts to the action of `T` on finite sums of elementary
tensors, also at `p = ∞`. -/
theorem HasTensorExtension.tensorExtension_eq_tensorRangeMap (h : T.HasTensorExtension X)
    (f : LinearMap.range (Lp.tensorToLp 𝕜 X p μ)) :
    T.tensorExtension X f = (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).tensorRangeMap X f := by
  obtain ⟨t, rfl⟩ := (Lp.tensorToLp 𝕜 X p μ).surjective_rangeRestrict f
  simp [h]

/-- If `T` has a tensor extension to `X`, then its action on finite sums of elementary tensors is
continuous. -/
theorem HasTensorExtension.continuous_tensorRangeMap (h : T.HasTensorExtension X) :
    Continuous ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).tensorRangeMap X) :=
  continuous_induced_rng.2 <| ((T.tensorExtension X).continuous.comp continuous_subtypeVal).congr
    h.tensorExtension_eq_tensorRangeMap

/-- For `p < ∞` and a Banach space `X`, a bounded operator `T` has a tensor extension to `X`
exactly when its action on finite sums of elementary tensors is continuous for the norms of
`Lᵖ(μ; X)` and `L^q(ν; X)`. -/
theorem hasTensorExtension_iff_continuous_tensorRangeMap [CompleteSpace X] (hp : p ≠ ∞) :
    T.HasTensorExtension X ↔
      Continuous ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).tensorRangeMap X) := by
  refine ⟨HasTensorExtension.continuous_tensorRangeMap, fun hT ↦ ?_⟩
  let U : LinearMap.range (Lp.tensorToLp 𝕜 X p μ) →L[𝕜] LinearMap.range (Lp.tensorToLp 𝕜 X q ν) :=
    ⟨(T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).tensorRangeMap X, hT⟩
  refine hasTensorExtension_of_norm_le (C := ‖U‖) hp fun t ↦ ?_
  have h := U.le_opNorm ((Lp.tensorToLp 𝕜 X p μ).rangeRestrict t)
  simpa [U] using h

end ContinuousLinearMap
