/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of the tensor algebra

For an `R`-algebra `S`, extending scalars commutes with forming the tensor algebra:

```text
S ⊗[R] TensorAlgebra R M ≃ₐ[S] TensorAlgebra S (S ⊗[R] M),   s ⊗ ι m ↦ s • ι (1 ⊗ m).
```

The forward map is induced by the universal properties of the tensor product of algebras and of
the tensor algebra over `R`; its inverse is the tensor-algebra lift of the scalar extension of
`ι`. No flatness or freeness assumption is needed, and `R` and `S` may be semirings.

Under this equivalence a tensor `t` over `R` corresponds to its image under the `R`-algebra map
`TensorAlgebra.baseChange : TensorAlgebra R M → TensorAlgebra S (S ⊗[R] M)` induced by `m ↦ 1 ⊗ m`
(`TensorAlgebra.baseChangeEquiv_one_tmul`). This is how a tensor chosen over a ground field is
compared, after extension of scalars, with tensors over a coefficient algebra; for instance when a
group scheme is cut out as the stabilizer of finitely many tensors over every coefficient algebra.

## Main declarations

* `TensorAlgebra.baseChangeEquiv`: the base-change isomorphism of tensor algebras.
* `TensorAlgebra.baseChange`: the `R`-algebra map `TensorAlgebra R M → TensorAlgebra S (S ⊗[R] M)`
  induced by `m ↦ 1 ⊗ m`.
* `TensorAlgebra.baseChangeEquiv_tmul_ι` and `TensorAlgebra.baseChangeEquiv_symm_ι`: its values on
  generators.
* `TensorAlgebra.baseChangeEquiv_tmul` and `TensorAlgebra.baseChangeEquiv_one_tmul`: its values on
  pure tensors, through `TensorAlgebra.baseChange`.

## References

This is the tensor-algebra analogue of Mathlib's `ExteriorAlgebra.baseChangeEquiv`, whose
construction it follows.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TensorAlgebra

variable (R M S : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommSemiring S] [Algebra R S]

/-- The `R`-algebra map `TensorAlgebra R M → TensorAlgebra S (S ⊗[R] M)` induced by `m ↦ 1 ⊗ m`.
It is the restriction of `TensorAlgebra.baseChangeEquiv` to tensors over `R`
(`TensorAlgebra.baseChangeEquiv_one_tmul`). -/
def baseChange : TensorAlgebra R M →ₐ[R] TensorAlgebra S (S ⊗[R] M) :=
  lift R (((ι S).restrictScalars R).comp (TensorProduct.mk R S M 1))

variable {R M S} in
/-- `TensorAlgebra.baseChange` sends a generator `ι m` to `ι (1 ⊗ m)`. -/
@[simp]
theorem baseChange_ι (m : M) : baseChange R M S (ι R m) = ι S (1 ⊗ₜ[R] m) := by
  simp [baseChange]

/-- The forward map of `TensorAlgebra.baseChangeEquiv`. -/
private def baseChangeForward : S ⊗[R] TensorAlgebra R M →ₐ[S] TensorAlgebra S (S ⊗[R] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (baseChange R M S)
    fun s _ ↦ by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left s _

/-- The inverse map of `TensorAlgebra.baseChangeEquiv`: the tensor-algebra lift of the scalar
extension of `ι`. -/
private def baseChangeBackward : TensorAlgebra S (S ⊗[R] M) →ₐ[S] S ⊗[R] TensorAlgebra R M :=
  lift S ((ι R).baseChange S)

private theorem baseChangeBackward_comp_forward :
    (baseChangeBackward R M S).comp (baseChangeForward R M S) = AlgHom.id S _ := by
  ext m
  simp [baseChangeForward, baseChangeBackward]

private theorem baseChangeForward_comp_backward :
    (baseChangeForward R M S).comp (baseChangeBackward R M S) = AlgHom.id S _ := by
  ext m
  simp [baseChangeForward, baseChangeBackward]

/-- Extension of scalars commutes with the tensor algebra:
`S ⊗[R] TensorAlgebra R M ≃ₐ[S] TensorAlgebra S (S ⊗[R] M)`. -/
def baseChangeEquiv : S ⊗[R] TensorAlgebra R M ≃ₐ[S] TensorAlgebra S (S ⊗[R] M) :=
  AlgEquiv.ofAlgHom (baseChangeForward R M S) (baseChangeBackward R M S)
    (baseChangeForward_comp_backward R M S) (baseChangeBackward_comp_forward R M S)

variable {R M S}

/-- `TensorAlgebra.baseChangeEquiv` sends `s ⊗ ι m` to `ι (s ⊗ m)`. -/
@[simp]
theorem baseChangeEquiv_tmul_ι (s : S) (m : M) :
    baseChangeEquiv R M S (s ⊗ₜ[R] ι R m) = ι S (s ⊗ₜ[R] m) := by
  rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  simp [baseChangeEquiv, baseChangeForward]

/-- The inverse of `TensorAlgebra.baseChangeEquiv` sends `ι (s ⊗ m)` to `s ⊗ ι m`. -/
@[simp]
theorem baseChangeEquiv_symm_ι (x : S ⊗[R] M) :
    (baseChangeEquiv R M S).symm (ι S x) = (ι R).baseChange S x := by
  simp [baseChangeEquiv, baseChangeBackward]

/-- `TensorAlgebra.baseChangeEquiv` sends `s ⊗ x` to `s • TensorAlgebra.baseChange R M S x`. -/
theorem baseChangeEquiv_tmul (s : S) (x : TensorAlgebra R M) :
    baseChangeEquiv R M S (s ⊗ₜ[R] x) = s • baseChange R M S x := by
  simp [baseChangeEquiv, baseChangeForward, Algebra.smul_def]

/-- On a tensor over the base ring, `TensorAlgebra.baseChangeEquiv` is the `R`-algebra map
`TensorAlgebra.baseChange` induced by `m ↦ 1 ⊗ m`. -/
@[simp]
theorem baseChangeEquiv_one_tmul (x : TensorAlgebra R M) :
    baseChangeEquiv R M S (1 ⊗ₜ[R] x) = baseChange R M S x := by
  rw [baseChangeEquiv_tmul, one_smul]

end TensorAlgebra
