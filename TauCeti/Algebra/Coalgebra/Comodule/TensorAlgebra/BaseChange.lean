/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.TensorAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.BaseChange

/-!
# Point actions on tensor algebras and scalar extension

Let `M` be a comodule over a bialgebra `H`, and let `g` be an `A`-point of `H`. There are two ways
to let `g` act on tensors after extending scalars to `A`: through the comodule
`TensorAlgebra R M` and its point action on `A ⊗[R] TensorAlgebra R M`, or through the
`A`-algebra endomorphism of `TensorAlgebra A (A ⊗[R] M)` that applies the point action of `g` on
`A ⊗[R] M` to every generator. The base-change isomorphism `TensorAlgebra.baseChangeEquiv`
intertwines the two actions.

Consequently a tensor `t` over `R` is fixed by `g` in the comodule `TensorAlgebra R M` exactly when
its image in `TensorAlgebra A (A ⊗[R] M)` is fixed by the tensor-algebra map of `g`. This turns
scheme-theoretic stabilizers of tensors, computed with comodules, into stabilizers for the
functorial action on tensors over every coefficient algebra, including nonreduced ones. No
flatness, freeness or finiteness assumption is needed.

## Main declarations

* `TauCeti.TensorAlgebra.baseChangeEquiv_endOfPoint`: the base-change isomorphism intertwines the
  two point actions.
* `TauCeti.Comodule.endOfPoint_tensorAlgebra_one_tmul_eq_iff`: a point fixes a tensor over `R` in
  the comodule exactly when the tensor-algebra map of its action fixes the image of the tensor.

## References

This adapts `TauCeti.Algebra.Coalgebra.Comodule.ExteriorAlgebra.BaseChange` to the tensor algebra.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R H M A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M] [CommSemiring A] [Algebra R A]

attribute [local instance] Comodule.tensorAlgebra

/-- Scalar extension of tensor algebras intertwines the point action on the tensor-algebra
comodule with the tensor-algebra map of the point action on generators. -/
theorem TensorAlgebra.baseChangeEquiv_endOfPoint (g : H →ₐ[R] A)
    (x : A ⊗[R] TensorAlgebra R M) :
    TensorAlgebra.baseChangeEquiv R M A
        (Comodule.endOfPoint (TensorAlgebra R M) g x) =
      TensorAlgebra.lift A
        (TensorAlgebra.ι A ∘ₗ Comodule.endOfPoint M g)
        (TensorAlgebra.baseChangeEquiv R M A x) := by
  rw [← Comodule.tensorAlgebraEndOfPoint_apply]
  suffices h : (TensorAlgebra.baseChangeEquiv R M A).toAlgHom.comp
      (Comodule.tensorAlgebraEndOfPoint g) =
        (TensorAlgebra.lift A
          (TensorAlgebra.ι A ∘ₗ Comodule.endOfPoint M g)).comp
          (TensorAlgebra.baseChangeEquiv R M A).toAlgHom from
    AlgHom.congr_fun h x
  ext m
  -- On generators, the comodule action is the scalar extension of the action on `M`.
  have hι := LinearMap.congr_fun
    (Comodule.baseChange_comp_endOfPoint (Comodule.Hom.tensorAlgebraι R H M) g) (1 ⊗ₜ[R] m)
  simp only [LinearMap.comp_apply, Comodule.Hom.tensorAlgebraι_toLinearMap,
    LinearMap.baseChange_tmul] at hι
  simp only [AlgHom.comp_toLinearMap, AlgHom.toLinearMap_restrictScalars,
    AlgEquiv.toAlgHom_toLinearMap, LinearMap.restrictScalars_comp,
    Algebra.TensorProduct.toLinearMap_includeRight, TensorProduct.AlgebraTensorModule.mk_apply,
    LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
    AlgEquiv.coe_toLinearEquiv, AlgHom.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply, Comodule.tensorAlgebraEndOfPoint_apply, ← hι, Comodule.endOfPoint_tmul,
    one_smul, TensorAlgebra.baseChangeEquiv_tmul_ι, TensorAlgebra.lift_ι_apply]
  rw [← TensorAlgebra.baseChangeEquiv_symm_ι, AlgEquiv.apply_symm_apply]

/-- A point fixes the scalar extension `1 ⊗ t` of a tensor `t` over `R` in the tensor-algebra
comodule exactly when the tensor-algebra map of its action on `A ⊗[R] M` fixes the image of `t`
in `TensorAlgebra A (A ⊗[R] M)` under the map induced by `m ↦ 1 ⊗ m`. -/
theorem Comodule.endOfPoint_tensorAlgebra_one_tmul_eq_iff (g : H →ₐ[R] A)
    (t : TensorAlgebra R M) :
    endOfPoint (TensorAlgebra R M) g (1 ⊗ₜ[R] t) = 1 ⊗ₜ[R] t ↔
      TensorAlgebra.lift A (TensorAlgebra.ι A ∘ₗ endOfPoint M g)
          (TensorAlgebra.lift R
            (((TensorAlgebra.ι A).restrictScalars R).comp
              (TensorProduct.mk R A M 1)) t) =
        TensorAlgebra.lift R
          (((TensorAlgebra.ι A).restrictScalars R).comp (TensorProduct.mk R A M 1)) t := by
  rw [← (TensorAlgebra.baseChangeEquiv R M A).injective.eq_iff,
    TensorAlgebra.baseChangeEquiv_endOfPoint, TensorAlgebra.baseChangeEquiv_one_tmul]

end TauCeti
