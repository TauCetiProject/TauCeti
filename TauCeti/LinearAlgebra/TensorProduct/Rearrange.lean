/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Rearranging iterated tensor products over several semirings

Let `R → S` be a surjective map of commutative semirings, `L` an `R`-module and `M`, `A` two
`S`-modules. Tensor products of `S`-modules over `R` and over `S` agree, so
`(L ⊗[R] M) ⊗[R] A = A ⊗[S] ((S ⊗[R] L) ⊗[S] M)`.

* `TensorProduct.rearrangeOfSurjective`: this isomorphism of `R`-modules.
* `TensorProduct.rearrangeOfSurjective_tmul`: it sends `(l ⊗ m) ⊗ a` to `a ⊗ ((1 ⊗ l) ⊗ m)`, and
  `TensorProduct.rearrangeOfSurjective_symm_tmul`: its inverse sends `a ⊗ ((1 ⊗ l) ⊗ m)` to
  `(l ⊗ m) ⊗ a`.

Let `A` and `B` be commutative `R`-algebras and `C` a possibly noncommutative algebra over both. The
extensions of scalars of an `R`-module `M` to `C` through `A` and through `B` agree.

* `TensorProduct.AlgebraTensorModule.baseChangeBaseChangeComm`: the isomorphism
  `C ⊗[A] (A ⊗[R] M) ≃ C ⊗[B] (B ⊗[R] M)` of `C`-modules.
* `TensorProduct.AlgebraTensorModule.baseChangeBaseChangeComm_tmul`: it sends `c ⊗ (a ⊗ m)` to
  `(a • c) ⊗ (1 ⊗ m)`, and `TensorProduct.AlgebraTensorModule.baseChangeBaseChangeComm_symm`: its
  inverse is the same isomorphism with `A` and `B` exchanged.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  (hs : Function.Surjective (algebraMap R S))
  (L M A : Type*) [AddCommMonoid L] [Module R L]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommMonoid A] [Module R A] [Module S A] [IsScalarTower R S A]

/-- For a surjection `R → S`, an `R`-module `L` and `S`-modules `M` and `A`, the isomorphism
`(L ⊗[R] M) ⊗[R] A ≃ A ⊗[S] ((S ⊗[R] L) ⊗[S] M)` that sends `(l ⊗ m) ⊗ a` to
`a ⊗ ((1 ⊗ l) ⊗ m)`. -/
noncomputable def rearrangeOfSurjective :
    (L ⊗[R] M) ⊗[R] A ≃ₗ[R] A ⊗[S] ((S ⊗[R] L) ⊗[S] M) :=
  have : CompatibleSMul R S (S ⊗[R] L) M := .of_algebraMap_surjective _ _ hs
  TensorProduct.comm _ _ _ ≪≫ₗ
    ((AlgebraTensorModule.cancelBaseChange R S S A (L ⊗[R] M)).symm.restrictScalars R) ≪≫ₗ
    (AlgebraTensorModule.congr (LinearEquiv.refl S A)
      ((AlgebraTensorModule.assoc R R S S L M).symm ≪≫ₗ
        (equivOfCompatibleSMul R S S (S ⊗[R] L) M).symm)).restrictScalars R

/-- `rearrangeOfSurjective` sends `(l ⊗ m) ⊗ a` to `a ⊗ ((1 ⊗ l) ⊗ m)`. -/
@[simp]
theorem rearrangeOfSurjective_tmul (l : L) (m : M) (a : A) :
    rearrangeOfSurjective hs L M A ((l ⊗ₜ m) ⊗ₜ a) = a ⊗ₜ[S] ((1 ⊗ₜ[R] l) ⊗ₜ[S] m) :=
  -- Every factor of the composite is given on pure tensors by its defining formula.
  (rfl)

/-- The inverse of `rearrangeOfSurjective` sends `a ⊗ ((1 ⊗ l) ⊗ m)` to `(l ⊗ m) ⊗ a`. -/
@[simp]
theorem rearrangeOfSurjective_symm_tmul (l : L) (m : M) (a : A) :
    (rearrangeOfSurjective hs L M A).symm (a ⊗ₜ[S] ((1 ⊗ₜ[R] l) ⊗ₜ[S] m)) = (l ⊗ₜ m) ⊗ₜ a :=
  (LinearEquiv.symm_apply_eq _).2 (rearrangeOfSurjective_tmul hs L M A l m a).symm

namespace AlgebraTensorModule

variable (R A B C M : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B] [Semiring C] [Algebra R C] [Algebra A C] [IsScalarTower R A C] [Algebra B C]
  [IsScalarTower R B C] [AddCommMonoid M] [Module R M]

/-- The extensions of scalars of an `R`-module `M` to `C` through the `R`-algebras `A` and `B`
agree. -/
noncomputable def baseChangeBaseChangeComm : C ⊗[A] (A ⊗[R] M) ≃ₗ[C] C ⊗[B] (B ⊗[R] M) :=
  cancelBaseChange R A C C M ≪≫ₗ (cancelBaseChange R B C C M).symm

variable {R A B C M}

/-- `baseChangeBaseChangeComm` sends `c ⊗ (a ⊗ m)` to `(a • c) ⊗ (1 ⊗ m)`. -/
@[simp]
theorem baseChangeBaseChangeComm_tmul (c : C) (a : A) (m : M) :
    baseChangeBaseChangeComm R A B C M (c ⊗ₜ[A] (a ⊗ₜ[R] m)) = (a • c) ⊗ₜ[B] (1 ⊗ₜ[R] m) := by
  simp [baseChangeBaseChangeComm]

/-- The inverse of `baseChangeBaseChangeComm` is the same isomorphism with `A` and `B`
exchanged. -/
@[simp]
theorem baseChangeBaseChangeComm_symm :
    (baseChangeBaseChangeComm R A B C M).symm = baseChangeBaseChangeComm R B A C M :=
  LinearEquiv.ext fun x ↦ by simp [baseChangeBaseChangeComm]

end AlgebraTensorModule

end TensorProduct
