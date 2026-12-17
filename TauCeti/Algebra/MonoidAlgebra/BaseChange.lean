/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Base change of monoid algebras over an arbitrary monoid

For a commutative `R`-algebra `S` and a monoid `G`, the monoid algebra `S[G]` is the tensor product
of `S` and `R[G]` over `R` through the products `s * p`, where `p` is read in `S[G]` along the
coefficient map. For a commutative monoid, Mathlib's `MonoidAlgebra.scalarTensorEquiv` gives the
same identification as an equivalence of algebras.

## Main results

* `MonoidAlgebra.isTensorProduct_mul_mapAlgHom`, with its additive version: `S[G]` is the tensor
  product of `S` and `R[G]` through `s ⊗ p ↦ s * p`.
-/

public section

namespace MonoidAlgebra

variable (R S G : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [Monoid G]

/-- For a monoid `G`, `S[G]` is the tensor product of `S` and `R[G]` over `R` through the products
`s * p`, with `p` read in `S[G]`. -/
@[to_additive (dont_translate := R S) isTensorProduct_mul_mapAlgHom
/-- For an additive monoid `G`, `S[G]` is the tensor product of `S` and `R[G]` over `R` through the
products `s * p`, with `p` read in `S[G]`. -/]
theorem isTensorProduct_mul_mapAlgHom :
    IsTensorProduct ((LinearMap.mul R (MonoidAlgebra S G)).compl₁₂
      ((Algebra.linearMap S (MonoidAlgebra S G)).restrictScalars R)
      (mapAlgHom G (Algebra.ofId R S)).toLinearMap) := by
  classical
  refine .of_equiv (TensorProduct.congr (.refl R S) (coeffLinearEquiv R) ≪≫ₗ
    TensorProduct.finsuppScalarRight R R S G ≪≫ₗ (coeffLinearEquiv R).symm) fun s p ↦ ?_
  ext g
  simp [coeff_single_one_mul, Algebra.smul_def, mul_comm]

end MonoidAlgebra
