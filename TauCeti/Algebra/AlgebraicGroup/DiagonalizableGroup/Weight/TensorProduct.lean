/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict

/-!
# Weight spaces of tensor products

Let `π : C → R[X]` be a bialgebra morphism for a monoid `X`. If `C` is the coordinate ring of an
affine group and `X` is a commutative group, corestriction along `π` restricts a representation of
that group to the diagonalizable group `D(X)`. This file shows that the weight spaces of
`TauCeti.DiagonalizableGroup.weightSpace` are compatible with tensor products: weights add on tensor
products, and each weight space of `V ⊗ W` is the sum of the images of the tensor products of weight
spaces whose weights combine to it.

## Main results

* `TauCeti.DiagonalizableGroup.tmul_mem_weightSpace_tensor`: the tensor product of an `x`-weight
  vector and a `y`-weight vector is an `x * y`-weight vector of the tensor-product comodule.
* `TauCeti.DiagonalizableGroup.weightSpace_tensor_eq_top`: if `V` has only the weight `x` and `W`
  has only the weight `y`, then `V ⊗ W` has only the weight `x * y`.
* `TauCeti.DiagonalizableGroup.weightSpace_tensor_eq_iSup_mul`: the `x`-weight space of `V ⊗ W` is
  the sum of the spans of pure tensors of weights `y` and `z` with `y * z = x`.
* `TauCeti.DiagonalizableGroup.weightSpace_tensor_eq_iSup`: for a group `X`, it is the sum over `y`
  of the spans of pure tensors of weights `y` and `y⁻¹ * x`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
* `TauCeti.Comodule.weightSpace_tensor_eq_iSup_mul` and
  `TauCeti.Comodule.weightSpace_tensor_eq_iSup` are the formal precedents for the two formulas of
  the same names here, which extend them from comodules over `R[X]` to comodules over `C`.
-/

public section

open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

variable {R : Type*} [CommSemiring R] {X : Type*} {C : Type*}
variable [Semiring C] [Bialgebra R C]
variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V]
variable {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R C W]

attribute [local instance] Comodule.tensor

/-- **Weights add on tensor products.** For a bialgebra morphism `π : C → R[X]`, the tensor
product of an `x`-weight vector `v` and a `y`-weight vector `w` is an `x * y`-weight vector of the
diagonal tensor-product comodule. -/
theorem tmul_mem_weightSpace_tensor [Monoid X] (π : C →ₐc[R] MonoidAlgebra R X) {x y : X} {v : V}
    {w : W} (hv : v ∈ weightSpace V π.toCoalgHom x) (hw : w ∈ weightSpace W π.toCoalgHom y) :
    v ⊗ₜ[R] w ∈ weightSpace (V ⊗[R] W) π.toCoalgHom (x * y) := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
  let : Comodule R (MonoidAlgebra R X) W := Comodule.Corestrict π.toCoalgHom
  rw [weightSpace_eq_comoduleWeightSpace] at hv hw ⊢
  rw [π.corestrict_tensor]
  exact Comodule.tmul_mem_weightSpace_tensor hv hw

/-- If `V` has only the weight `x` and `W` has only the weight `y`, then `V ⊗ W` has only the weight
`x * y`. -/
theorem weightSpace_tensor_eq_top [Monoid X] {π : C →ₐc[R] MonoidAlgebra R X} {x y : X}
    (hV : weightSpace V π.toCoalgHom x = ⊤) (hW : weightSpace W π.toCoalgHom y = ⊤) :
    weightSpace (V ⊗[R] W) π.toCoalgHom (x * y) = ⊤ :=
  Submodule.eq_top_iff'.mpr fun z ↦ z.inductionOn
    (fun _ _ ↦ tmul_mem_weightSpace_tensor π (hV ▸ Submodule.mem_top) (hW ▸ Submodule.mem_top))
    fun _ _ ↦ Submodule.add_mem _

variable (V W)

/-- **The weight spaces of a tensor product.** The `x`-weight space of `V ⊗ W` is the sum of the
submodules spanned by pure tensors of weights `y` and `z` with `y * z = x`. -/
theorem weightSpace_tensor_eq_iSup_mul [Monoid X] (π : C →ₐc[R] MonoidAlgebra R X) (x : X) :
    weightSpace (V ⊗[R] W) π.toCoalgHom x =
      ⨆ (y : X) (z : X) (_ : y * z = x), Submodule.map₂ (TensorProduct.mk R V W)
        (weightSpace V π.toCoalgHom y) (weightSpace W π.toCoalgHom z) := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π.toCoalgHom
  let : Comodule R (MonoidAlgebra R X) W := Comodule.Corestrict π.toCoalgHom
  simp_rw [weightSpace_eq_comoduleWeightSpace]
  rw [π.corestrict_tensor]
  exact Comodule.weightSpace_tensor_eq_iSup_mul R X V W x

/-- For a group `X`, the `x`-weight space of `V ⊗ W` is the sum over `y` of the submodules spanned
by pure tensors of weights `y` and `y⁻¹ * x`. -/
theorem weightSpace_tensor_eq_iSup [Group X] (π : C →ₐc[R] MonoidAlgebra R X) (x : X) :
    weightSpace (V ⊗[R] W) π.toCoalgHom x =
      ⨆ y : X, Submodule.map₂ (TensorProduct.mk R V W)
        (weightSpace V π.toCoalgHom y) (weightSpace W π.toCoalgHom (y⁻¹ * x)) := by
  simp only [weightSpace_tensor_eq_iSup_mul, ← eq_inv_mul_iff_mul_eq, iSup_iSup_eq_left]

end TauCeti.DiagonalizableGroup
