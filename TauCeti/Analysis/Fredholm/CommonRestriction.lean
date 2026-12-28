/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Regularity

/-!
# Fredholm operators with a common restriction

Let `T₁ : E₁ → F₁` be a Fredholm operator and `T₂ : E₂ → F₂` a bounded operator between Banach
spaces with closed range. Neither pair of spaces need contain the other: an example is a first-order
elliptic operator on a noncompact manifold with cylindrical ends, acting on `W^{1,2}` and on
`W^{1,p}`. Suppose instead that both operators restrict to one linear map `T₀ : E₀ → F₀`, where `E₀`
includes in `E₁` and in `E₂` and `F₀` is included in `F₁` and in `F₂` as a dense subspace, and that
both have the *regularity property* over it: if `Tₖ x` lies in `F₀`, then `x` lies in `E₀`. Then
`T₂` is Fredholm and has the same index as `T₁`.

By the regularity property the kernels of `T₁`, `T₀` and `T₂` agree, and the inclusion of `F₀`
induces injective maps from the cokernel of `T₀` to those of `T₁` and `T₂`. The first is onto since
the range of `T₁` is closed of finite codimension and `F₀` is dense. So the cokernel of `T₀` is
finite-dimensional. Its image in the cokernel of `T₂`, a normed space since the range of `T₂` is
closed, is finite-dimensional and dense, hence everything.

When `T₀` is itself an operator between Banach spaces, with `E₀` a space of higher regularity, this
is `ContinuousLinearMap.IsFredholm.of_regularity`.

## Main results

* `ContinuousLinearMap.range_sup_range_eq_top_of_isClosed_range`: if an operator with closed range
  restricts to a map with finite-dimensional cokernel whose codomain is included densely, its range
  and that dense subspace span the target.
* `ContinuousLinearMap.IsFredholm.isFredholm_and_index_eq_of_regularity`: `T₂` is Fredholm and has
  the same index as `T₁`.

## References

* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Annali della
  Scuola Normale Superiore di Pisa 12 (1985), 409-447: the index of an elliptic operator on a
  manifold with cylindrical ends does not depend on the exponent.
-/

public section

namespace ContinuousLinearMap

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
variable {E₀ E₁ E₂ F₀ F₁ F₂ : Type*}
variable [AddCommGroup E₀] [Module 𝕜 E₀] [AddCommGroup F₀] [Module 𝕜 F₀]
variable [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
variable [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
variable {T₀ : E₀ →ₗ[𝕜] F₀} {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
variable {i₁ : E₀ →ₗ[𝕜] E₁} {j₁ : F₀ →ₗ[𝕜] F₁} {i₂ : E₀ →ₗ[𝕜] E₂} {j₂ : F₀ →ₗ[𝕜] F₂}

/-- The cokernel of a restriction of a Fredholm operator with the regularity property, to a subspace
whose image is dense, is finite-dimensional. -/
private theorem finiteDimensional_coker_of_regularity (hT₁ : IsFredholm T₁)
    (hcomm₁ : ∀ x, T₁ (i₁ x) = j₁ (T₀ x)) (hj₁ : Function.Injective j₁) (hjd₁ : DenseRange j₁)
    (hreg₁ : ∀ x y, T₁ x = j₁ y → ∃ x₀, i₁ x₀ = x) :
    FiniteDimensional 𝕜 (F₀ ⧸ LinearMap.range T₀) :=
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have : FiniteDimensional 𝕜 (F₁ ⧸ LinearMap.range (T₁ : E₁ →ₗ[𝕜] F₁)) := hT₁.finite_coker
  (LinearMap.cokerEquivOfRegularity hcomm₁ hj₁ hreg₁
    (hT₁.range_sup_range_eq_top hjd₁)).symm.finiteDimensional

omit [IsRCLikeNormedField 𝕜] in
/-- **The range of an operator with closed range and a dense subspace span the target**, when the
operator restricts to a map with finite-dimensional cokernel. Let `T₂ : E₂ → F₂` have closed range
and restrict along `i₂` and `j₂` to `T₀ : E₀ → F₀`, where `j₂` has dense range and the range of `T₀`
has finite codimension. Then the ranges of `T₂` and of `j₂` span `F₂`. This is the closed-range
counterpart of `ContinuousLinearMap.IsFredholm.range_sup_range_eq_top`. -/
theorem range_sup_range_eq_top_of_isClosed_range [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 (F₀ ⧸ LinearMap.range T₀)]
    (hcomm₂ : ∀ x, T₂ (i₂ x) = j₂ (T₀ x)) (hjd₂ : DenseRange j₂)
    (hcl : IsClosed (LinearMap.range (T₂ : E₂ →ₗ[𝕜] F₂) : Set F₂)) :
    LinearMap.range (T₂ : E₂ →ₗ[𝕜] F₂) ⊔ LinearMap.range j₂ = ⊤ := by
  set R := LinearMap.range (T₂ : E₂ →ₗ[𝕜] F₂)
  have : IsClosed (R : Set F₂) := hcl
  let φ : F₀ →ₗ[𝕜] F₂ ⧸ R := R.mkQ ∘ₗ j₂
  have hφ : LinearMap.range T₀ ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero R).2 ⟨i₂ x, hcomm₂ x⟩
  have hfin : FiniteDimensional 𝕜 (LinearMap.range φ) := by
    rw [← Submodule.range_liftQ _ φ hφ]
    infer_instance
  have hdense : DenseRange φ :=
    (Submodule.mkQ_surjective R).denseRange.comp hjd₂ R.mkQL.continuous
  have htop : LinearMap.range φ = ⊤ := by
    refine SetLike.coe_injective ?_
    rw [← (LinearMap.range φ).isClosed_of_finiteDimensional.closure_eq, LinearMap.coe_range]
    simpa using hdense.closure_range
  rw [LinearMap.range_comp, Submodule.map_mkQ_eq_top] at htop
  exact htop

/-- **Fredholm operators with a common restriction.** Let `T₁` be Fredholm and `T₂` an operator
between Banach spaces with closed range. If both restrict to one linear map `T₀ : E₀ → F₀` along
injective maps, with `F₀` dense in both codomains, and `Tₖ x ∈ F₀` only for `x ∈ E₀`, then `T₂` is
Fredholm and has the same index as `T₁`. -/
theorem IsFredholm.isFredholm_and_index_eq_of_regularity [CompleteSpace E₂] [CompleteSpace F₂]
    (hT₁ : IsFredholm T₁) (hcl : IsClosed (LinearMap.range (T₂ : E₂ →ₗ[𝕜] F₂) : Set F₂))
    (hcomm₁ : ∀ x, T₁ (i₁ x) = j₁ (T₀ x)) (hi₁ : Function.Injective i₁)
    (hj₁ : Function.Injective j₁) (hjd₁ : DenseRange j₁)
    (hreg₁ : ∀ x y, T₁ x = j₁ y → ∃ x₀, i₁ x₀ = x)
    (hcomm₂ : ∀ x, T₂ (i₂ x) = j₂ (T₀ x)) (hi₂ : Function.Injective i₂)
    (hj₂ : Function.Injective j₂) (hjd₂ : DenseRange j₂)
    (hreg₂ : ∀ x y, T₂ x = j₂ y → ∃ x₀, i₂ x₀ = x) :
    IsFredholm T₂ ∧ T₂.index = T₁.index := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have := finiteDimensional_coker_of_regularity hT₁ hcomm₁ hj₁ hjd₁ hreg₁
  have := hT₁.finite_ker
  have hsup := range_sup_range_eq_top_of_isClosed_range hcomm₂ hjd₂ hcl
  refine ⟨.of_finite_ker_coker T₂
    ((LinearMap.kerEquivOfRegularity hcomm₁ hi₁ hj₁ hreg₁).symm.trans
      (LinearMap.kerEquivOfRegularity hcomm₂ hi₂ hj₂ hreg₂)).finiteDimensional
    (LinearMap.cokerEquivOfRegularity hcomm₂ hj₂ hreg₂ hsup).finiteDimensional, ?_⟩
  rw [index_def, index_def, ← LinearMap.index_eq_of_regularity hcomm₁ hi₁ hj₁ hreg₁
    (hT₁.range_sup_range_eq_top hjd₁), LinearMap.index_eq_of_regularity hcomm₂ hi₂ hj₂ hreg₂ hsup]

end ContinuousLinearMap
