/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.LinearAlgebra.PiTensorProduct.BaseChange

/-!
# Extension of scalars of multilinear maps

Let `A` be a commutative algebra over a commutative semiring `R`. An `R`-multilinear map `f` on
finitely many modules `M i` with values in an `A`-module `N` extends uniquely to an `A`-multilinear
map on the modules `A ⊗[R] M i`, with value `(∏ i, a i) • f m` at `(a i ⊗ₜ m i)_i`. For one factor
it is `LinearMap.liftBaseChange`.

## Main declarations

* `MultilinearMap.liftBaseChange A f`: the extension of scalars of `f`, with its value on pure
  tensors `MultilinearMap.liftBaseChange_tmul`.
* `MultilinearMap.ext_one_tmul`: an `A`-multilinear map on the modules `A ⊗[R] M i` is determined by
  its values at the tuples `(1 ⊗ₜ m i)_i`.
* `MultilinearMap.liftBaseChange_compLinearMap`, `MultilinearMap.liftBaseChange_domDomCongr`:
  compatibility with linear maps of the factors and with permutations of the factors.
-/

public section

noncomputable section

open TensorProduct

namespace MultilinearMap

universe v

variable {ι R : Type*} [CommSemiring R] (A : Type*) [CommSemiring A] [Algebra R A]
  {M : ι → Type v} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {N : Type*} [AddCommMonoid N]
  [Module R N] [Module A N] [IsScalarTower R A N]

variable {A} in
omit [Module R N] [IsScalarTower R A N] in
/-- An `A`-multilinear map on extensions of scalars `A ⊗[R] M i` is determined by its values at the
tuples `(1 ⊗ₜ m i)_i`. -/
theorem ext_one_tmul [Finite ι] {f g : (Π i, A ⊗[R] M i) →ₘₗ[A] N}
    (h : ∀ m : ∀ i, M i, f (fun i ↦ 1 ⊗ₜ m i) = g fun i ↦ 1 ⊗ₜ m i) : f = g := by
  let _ : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A N := .of_algebraMap_smul fun _ _ ↦ rfl
  have key : PiTensorProduct.lift f ∘ₗ (PiTensorProduct.baseChangeEquiv R A M).toLinearMap =
      PiTensorProduct.lift g ∘ₗ (PiTensorProduct.baseChangeEquiv R A M).toLinearMap := by
    ext m
    simpa using h m
  ext x
  simpa using LinearMap.congr_fun key
    ((PiTensorProduct.baseChangeEquiv R A M).symm (PiTensorProduct.tprod A x))

section Finite

variable [Finite ι] (f : (Π i, M i) →ₘₗ[R] N)

/-- **Extension of scalars.** The `A`-multilinear extension of an `R`-multilinear map `f` on modules
`M i` with values in an `A`-module to the modules `A ⊗[R] M i`, with value `(∏ i, a i) • f m` at
`(a i ⊗ₜ m i)_i`. -/
def liftBaseChange : (Π i, A ⊗[R] M i) →ₘₗ[A] N :=
  ((PiTensorProduct.lift f).liftBaseChange A ∘ₗ
    (PiTensorProduct.baseChangeEquiv R A M).symm.toLinearMap).compMultilinearMap
      (PiTensorProduct.tprod A)

/-- The value of the extension of scalars of `f` at pure tensors. -/
@[simp]
theorem liftBaseChange_tmul [Fintype ι] (a : ι → A) (m : ∀ i, M i) :
    f.liftBaseChange A (fun i ↦ a i ⊗ₜ m i) = (∏ i, a i) • f m := by
  simp [liftBaseChange]

/-- The extension of scalars of `f` extends `f`. -/
theorem liftBaseChange_one_tmul (m : ∀ i, M i) :
    f.liftBaseChange A (fun i ↦ 1 ⊗ₜ m i) = f m := by
  cases nonempty_fintype ι
  simp

/-- Extension of scalars commutes with composition with linear maps of the factors. -/
theorem liftBaseChange_compLinearMap {M' : ι → Type*} [∀ i, AddCommMonoid (M' i)]
    [∀ i, Module R (M' i)] (g : ∀ i, M' i →ₗ[R] M i) :
    (f.compLinearMap g).liftBaseChange A =
      (f.liftBaseChange A).compLinearMap fun i ↦ (g i).baseChange A :=
  ext_one_tmul fun m ↦ by
    simp only [compLinearMap_apply, LinearMap.baseChange_tmul, liftBaseChange_one_tmul]

/-- Extension of scalars commutes with permutations of the factors. -/
theorem liftBaseChange_domDomCongr {ι' M : Type*} [AddCommMonoid M] [Module R M] [Finite ι']
    (f : (ι → M) →ₘₗ[R] N) (e : ι ≃ ι') :
    (f.domDomCongr e).liftBaseChange A = (f.liftBaseChange A).domDomCongr e :=
  ext_one_tmul fun m ↦ by
    simp only [domDomCongr_apply, liftBaseChange_one_tmul]

end Finite

end MultilinearMap
