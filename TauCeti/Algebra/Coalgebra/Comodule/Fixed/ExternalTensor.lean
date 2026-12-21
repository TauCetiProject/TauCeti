/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.TensorProduct.Intersection
import TauCeti.RingTheory.Flat.Extensions

/-!
# Invariants of an external tensor product

Let `G` and `H` be affine monoid schemes over a commutative ring `k`, and let `M` and `N` be flat
representations of `G` and of `H`. The product `G × H` acts on `M ⊗ N`. This file proves that the
invariants are the tensor product of the invariants: `(M ⊗ N)^(G × H) = M^G ⊗ N^H`, if the quotient
`M ⧸ M^G` is flat. Over a field this hypothesis always holds. Over a Dedekind domain it holds if `G`
is flat, because `M ⧸ M^G` is then a submodule of the flat module `M ⊗ k[G]`.

In the language of comodules, `G` and `H` are given by bialgebras `B` and `C`, and `G × H` by the
tensor product `B ⊗ C`. No finiteness, commutativity or reductivity is necessary.

As a geometric consequence, let `M` and `N` be commutative comodule algebras, and let `X = Spec M`
and `Y = Spec N`. Then the affine quotient of `X × Y` by `G × H` is the product of the affine
quotients of `X` by `G` and of `Y` by `H`.

## Main results

* `TauCeti.Comodule.toSubmodule_fixedSubcomodule_externalTensor`: the invariants of an external
  tensor product.
* `TauCeti.Comodule.fixedExternalTensorEquiv`: the same statement as a linear equivalence.
* `TauCeti.Comodule.finrank_fixedSubcomodule_externalTensor`: over a field, `Module.finrank` of the
  invariants is multiplicative.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.3.
-/

public section

open scoped TensorProduct
open TensorProduct

namespace TauCeti.Comodule

section CommRing

variable {k B C M N : Type*} [CommRing k] [Semiring B] [Bialgebra k B] [Semiring C] [Bialgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k B M]
variable [AddCommGroup N] [Module k N] [Comodule k C N]

/-- The difference of the coaction and the trivial coaction. Its kernel is the fixed submodule. -/
private noncomputable def defect (k B M : Type*) [CommRing k] [Semiring B] [Bialgebra k B]
    [AddCommGroup M] [Module k M] [Comodule k B M] : M →ₗ[k] M ⊗[k] B :=
  coact (R := k) (C := B) (M := M) - (TensorProduct.mk k M B).flip 1

private theorem ker_defect :
    LinearMap.ker (defect k B M) = (fixedSubcomodule k B M).toSubmodule := by
  ext m
  simp [defect, sub_eq_zero]

private theorem rTensor_defect_eq_zero {v : M ⊗[k] N}
    (hv : externalCoact (R := k) (B := B) (C := C) v = v ⊗ₜ 1) :
    (defect k B M).rTensor N v = 0 := by
  rw [defect, LinearMap.rTensor_sub, LinearMap.sub_apply,
    rTensor_coact_eq_lTensor_counit_externalCoact (C := C), hv, sub_eq_zero]
  clear hv
  induction v with
  | add v v' h h' => simp only [add_tmul, map_add, h, h']
  | tmul m n => simp [Algebra.TensorProduct.one_def]

private theorem lTensor_defect_eq_zero {v : M ⊗[k] N}
    (hv : externalCoact (R := k) (B := B) (C := C) v = v ⊗ₜ 1) :
    (defect k C N).lTensor M v = 0 := by
  rw [defect, LinearMap.lTensor_sub, LinearMap.sub_apply,
    lTensor_coact_eq_lTensor_counit_externalCoact (B := B), hv, sub_eq_zero]
  clear hv
  induction v with
  | add v v' h h' => simp only [add_tmul, map_add, h, h']
  | tmul m n => simp [Algebra.TensorProduct.one_def]

attribute [local instance] externalTensor

variable [Module.Flat k M] [Module.Flat k N]
  [Module.Flat k (M ⧸ (fixedSubcomodule k B M).toSubmodule)]

/-- **Invariants of an external tensor product.** Let `M`, `N` and the quotient of `M` by its
invariants be flat. A vector of `M ⊗ N` is invariant under a product of two affine monoids if and
only if it lies in the image of the tensor product of the two modules of invariants. -/
theorem toSubmodule_fixedSubcomodule_externalTensor :
    (fixedSubcomodule k (B ⊗[k] C) (M ⊗[k] N)).toSubmodule =
      LinearMap.range (TensorProduct.mapIncl (fixedSubcomodule k B M).toSubmodule
        (fixedSubcomodule k C N).toSubmodule) := by
  apply le_antisymm
  · intro v hv
    have hv' : externalCoact (R := k) (B := B) (C := C) v = v ⊗ₜ 1 := by simpa using hv
    have : Module.Flat k (M ⧸ LinearMap.ker (defect k B M)) := by rwa [ker_defect]
    rw [← ker_defect, ← ker_defect, mapIncl, ← LinearMap.ker_rTensor_inf_ker_lTensor]
    exact ⟨rTensor_defect_eq_zero hv', lTensor_defect_eq_zero hv'⟩
  · rw [TensorProduct.range_mapIncl, Submodule.map₂_le]
    intro m hm n hn
    have hm' := mem_fixedSubcomodule.mp hm
    have hn' := mem_fixedSubcomodule.mp hn
    simp_all [Algebra.TensorProduct.one_def]

/-- The tensor product of the two modules of invariants is the module of invariants of the external
tensor product, if `M`, `N` and the quotient of `M` by its invariants are flat. -/
noncomputable def fixedExternalTensorEquiv :
    (fixedSubcomodule k B M).toSubmodule ⊗[k] (fixedSubcomodule k C N).toSubmodule ≃ₗ[k]
      (fixedSubcomodule k (B ⊗[k] C) (M ⊗[k] N)).toSubmodule :=
  have : Module.Flat k (fixedSubcomodule k B M).toSubmodule :=
    Submodule.flat_of_flat_quotient _
  (LinearEquiv.ofInjective _ (Module.Flat.tensorProduct_mapIncl_injective_of_left _ _)).trans
    (LinearEquiv.ofEq _ _ toSubmodule_fixedSubcomodule_externalTensor.symm)

/-- The equivalence is the canonical map of the tensor product of the two submodules. -/
@[simp]
theorem coe_fixedExternalTensorEquiv_apply
    (z : (fixedSubcomodule k B M).toSubmodule ⊗[k] (fixedSubcomodule k C N).toSubmodule) :
    (fixedExternalTensorEquiv z : M ⊗[k] N) = TensorProduct.mapIncl _ _ z := by
  simp [fixedExternalTensorEquiv]

end CommRing

section Field

variable {k B C M N : Type*} [Field k] [Semiring B] [Bialgebra k B] [Semiring C] [Bialgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k B M]
variable [AddCommGroup N] [Module k N] [Comodule k C N]

attribute [local instance] externalTensor

/-- Over a field, `Module.finrank` of the invariants is multiplicative for external tensor
products. -/
theorem finrank_fixedSubcomodule_externalTensor :
    Module.finrank k (fixedSubcomodule k (B ⊗[k] C) (M ⊗[k] N)).toSubmodule =
      Module.finrank k (fixedSubcomodule k B M).toSubmodule *
        Module.finrank k (fixedSubcomodule k C N).toSubmodule := by
  rw [← fixedExternalTensorEquiv.finrank_eq, Module.finrank_tensorProduct]

end Field

end TauCeti.Comodule
