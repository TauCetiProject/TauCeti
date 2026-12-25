/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.TensorProduct
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.TensorProduct.LTensor
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.TensorKer

/-!
# The equivariant index of an operator twisted by a finite-dimensional representation

Let `T : π →ⁱL ρ` be an equivariant Fredholm operator between strongly continuous representations
of a topological monoid `G` on inner product spaces `E` and `F`, and let `σ` be a continuous
representation of `G` on a finite-dimensional inner product space `X`. Twisting `T` by `σ` gives the
equivariant operator `1 ⊗ T : σ ⊗ π →ⁱL σ ⊗ ρ` (`ContIntertwiningMap.lTensor`), which is again
Fredholm (`ContinuousLinearMap.IsFredholm.lTensor`). Its equivariant index is the product of the
class of `σ` and the equivariant index of `T` in the representation ring:

`ind_G (1 ⊗ T) = [σ] * ind_G T`

(`ContIntertwiningMap.equivariantIndex_lTensor`). So twisting by finite-dimensional representations
makes the equivariant index `R(G)`-linear, the module structure by which the equivariant index of
an elliptic operator is a homomorphism of `R(G)`-modules.

Since `X` is a vector space, tensoring with it is exact, so the kernel of `1 ⊗ T` is `X ⊗ ker T`
(`LinearMap.tensorKerEquiv`) and its cokernel is `X ⊗ coker T` (`LinearMap.lTensor.equiv`). Both
identifications are equivariant, and the class of a representation identified with a tensor product
is the product of the classes (`ContRepresentation.contRepRing_of_eq_of_mul_of`).

## Main statements

* `ContIntertwiningMap.equivariantIndex_lTensor`: `ind_G (1 ⊗ T) = [σ] * ind_G T`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, for the `R(G)`-module structure of the equivariant index.
-/

public section

open ContRepresentation TauCeti
open scoped TensorProduct

namespace ContIntertwiningMap

variable {𝕜 G X E F : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G] [NormedAddCommGroup X]
  [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {π : ContRepresentation 𝕜 G E}
  {ρ : ContRepresentation 𝕜 G F}

omit [TopologicalSpace G] in
/-- Twisting an equivariant Fredholm operator by a representation on a finite-dimensional space
gives an equivariant Fredholm operator. -/
theorem isFredholm_lTensor (σ : ContRepresentation 𝕜 G X) {T : π →ⁱL ρ}
    (hT : T.toContinuousLinearMap.IsFredholm) :
    (T.lTensor σ).toContinuousLinearMap.IsFredholm := by
  rw [toContinuousLinearMap_lTensor]
  exact hT.lTensor X

/-- **The equivariant index of a twisted operator.** Twisting an equivariant Fredholm operator `T`
by a continuous representation `σ` on a finite-dimensional inner product space multiplies its
equivariant index by the class of `σ`: `ind_G (1 ⊗ T) = [σ] * ind_G T`. -/
theorem equivariantIndex_lTensor (σ : ContRepresentation 𝕜 G X) (T : π →ⁱL ρ)
    (hT : T.toContinuousLinearMap.IsFredholm) (hσ : Continuous σ)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    (T.lTensor σ).equivariantIndex (isFredholm_lTensor σ hT)
        (continuous_tprod_apply (fun _ ↦ hσ.clm_apply continuous_const) hπ)
        (continuous_tprod_apply (fun _ ↦ hσ.clm_apply continuous_const) hρ) =
      SplitK0.of (ContFDRep.ofContRepresentation σ hσ) * T.equivariantIndex hT hπ hρ := by
  have hT' := isFredholm_lTensor σ hT
  have := hT.finite_ker
  have := hT.isClosed_range
  have := hT.finite_coker
  have := hT'.finite_ker
  have := hT'.isClosed_range
  have := hT'.finite_coker
  rw [equivariantIndex_def, equivariantIndex_def, mul_sub]
  congr 1
  · -- The kernel of `1 ⊗ T` is `X ⊗ ker T`, since `X` is flat.
    refine contRepRing_of_eq_of_mul_of hσ _ _
      ((LinearMap.tensorKerEquiv 𝕜 X T.toLinearMap).trans (LinearEquiv.ofEq _ _ ?_)) ?_
    · rw [toContinuousLinearMap_lTensor]
      ext
      simp
    · intro g x v
      ext
      simp [ContRepresentation.tprod_apply]
  · -- The cokernel of `1 ⊗ T` is `X ⊗ coker T`, since tensoring is right exact.
    have hexact := LinearMap.exact_map_mkQ_range T.toLinearMap
    have hmkQ := Submodule.mkQ_surjective (LinearMap.range T.toLinearMap)
    have hrange : LinearMap.range (T.toLinearMap.lTensor X) =
        (T.lTensor σ).toContinuousLinearMap.range := by
      rw [toContinuousLinearMap_lTensor]
      ext
      simp
    let e := (_root_.lTensor.equiv X hexact hmkQ).symm.trans (Submodule.quotEquivOfEq _ _ hrange)
    have he (x : X) (w : F) :
        e (x ⊗ₜ Submodule.Quotient.mk w) = Submodule.Quotient.mk (x ⊗ₜ w) := by
      have h : (_root_.lTensor.equiv X hexact hmkQ).symm (x ⊗ₜ Submodule.Quotient.mk w) =
          Submodule.Quotient.mk (x ⊗ₜ w) := by
        rw [LinearEquiv.symm_apply_eq, LinearMap.lTensor.equiv_mk, LinearMap.lTensor_tmul,
          Submodule.mkQ_apply]
      simp only [e, LinearEquiv.trans_apply, h, Submodule.quotEquivOfEq_mk]
    refine contRepRing_of_eq_of_mul_of hσ _ _ e fun g x w ↦ ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp [he, ContRepresentation.tprod_apply]

end ContIntertwiningMap
