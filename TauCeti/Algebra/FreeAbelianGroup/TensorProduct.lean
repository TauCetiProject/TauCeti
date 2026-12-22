/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The free abelian group on a product

The free abelian group on `α × β` is the tensor product over `ℤ` of the free abelian groups on
`α` and `β`: `FreeAddCommGroup.prodEquivTensor α β` sends the generator of `(a, b)` to
`of a ⊗ₜ of b`. It is built from `FreeAddCommGroup.equivFinsupp` and `finsuppTensorFinsupp'`.

## Main results

* `FreeAddCommGroup.prodEquivTensor`: `FreeAddCommGroup (α × β) ≃+
  FreeAddCommGroup α ⊗[ℤ] FreeAddCommGroup β`.
* `FreeAddCommGroup.prodEquivTensor_of`, `FreeAddCommGroup.prodEquivTensor_symm_tmul`: its values
  on generators and on pure tensors of generators.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Etale/RelativeChains.lean` (`New.Variety.freeAb.prod`); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
* https://github.com/TauCetiProject/TauCeti/pull/50061 (weiwensangsang): the equivalence is adapted
  from the objectwise isomorphism of that PR, stated here for arbitrary types.
-/

public section

open TensorProduct

namespace FreeAddCommGroup

variable (α β : Type*)

/-- The free abelian group on `α × β` is `FreeAddCommGroup α ⊗[ℤ] FreeAddCommGroup β`. -/
noncomputable def prodEquivTensor :
    FreeAddCommGroup (α × β) ≃+ FreeAddCommGroup α ⊗[ℤ] FreeAddCommGroup β :=
  (equivFinsupp (α × β)).trans
    ((finsuppTensorFinsupp' ℤ α β).symm.toAddEquiv.trans
      (TensorProduct.congr (equivFinsupp α).symm.toIntLinearEquiv
        (equivFinsupp β).symm.toIntLinearEquiv).toAddEquiv)

variable {α β}

/-- `FreeAddCommGroup.prodEquivTensor` sends the generator of `(a, b)` to `of a ⊗ₜ of b`. -/
@[simp]
theorem prodEquivTensor_of (q : α × β) :
    prodEquivTensor α β (of q) = of q.1 ⊗ₜ[ℤ] of q.2 := by
  simp [prodEquivTensor, toFinsupp_of, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

/-- The inverse of `FreeAddCommGroup.prodEquivTensor` sends `of a ⊗ₜ of b` to the generator of
`(a, b)`. -/
@[simp]
theorem prodEquivTensor_symm_tmul (a : α) (b : β) :
    (prodEquivTensor α β).symm (of a ⊗ₜ[ℤ] of b) = of (a, b) :=
  (AddEquiv.symm_apply_eq _).mpr (prodEquivTensor_of (a, b)).symm

end FreeAddCommGroup
