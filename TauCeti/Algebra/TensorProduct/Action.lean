/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.Determinant.SMul

/-!
# The action of a base-changed algebra on a base-changed module

Let `A` be an algebra and `S` a commutative algebra over a commutative ring `R`, and let `M` be an
`A`-module. The algebra `S ⊗[R] A` acts on `S ⊗[R] M` by `S`-linear endomorphisms, with
`(s ⊗ a) (t ⊗ m) = s t ⊗ a m`. The action is recorded as an algebra homomorphism, not as a module
instance. It extends the action of `A` on `S ⊗[R] M` through `M`
(`TauCeti.baseChangeToModuleEnd`).

The file also contains the comparison `T ⊗[R] A ≃ T ⊗[S] B` for a tower `R → S → T` and a base
change `B` of `A` from `R` to `S`. For an order `O` in a rational algebra `E` it identifies
`ℝ ⊗[ℤ] O` with `ℝ ⊗[ℚ] E`.

## Main definitions

* `TauCeti.baseChangeLsmul R S A M`: the action `S ⊗[R] A →ₐ[S] End_S (S ⊗[R] M)`.
* `TauCeti.baseChangeEquivOfIsPushout R S T B`: the algebra isomorphism `T ⊗[R] A ≃ₐ[T] T ⊗[S] B`.

## Main results

* `TauCeti.baseChange_baseChangeLsmul`: the base change of an `A`-linear map commutes with the
  action of `S ⊗[R] A`.
* `TauCeti.commute_baseChangeLsmul`: an endomorphism commuting with the action of `A` commutes with
  the action of `S ⊗[R] A`.
-/

public section

open scoped TensorProduct

namespace TauCeti

section Action

variable (R S A M : Type*) [CommRing R] [CommRing S] [Algebra R S] [Semiring A]
  [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The action of `S ⊗[R] A` on `S ⊗[R] M` for an `A`-module `M`:
`(s ⊗ a) (t ⊗ m) = s t ⊗ a m`. -/
noncomputable def baseChangeLsmul : S ⊗[R] A →ₐ[S] Module.End S (S ⊗[R] M) :=
  (Module.endTensorEndAlgHom (R := R) (S := S) (A := S) (M := S) (N := M)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul S S S) (Algebra.lsmul R R M))

@[simp]
theorem baseChangeLsmul_tmul_tmul (s t : S) (a : A) (m : M) :
    baseChangeLsmul R S A M (s ⊗ₜ a) (t ⊗ₜ m) = (s * t) ⊗ₜ (a • m) := by
  simp [baseChangeLsmul, Module.endTensorEndAlgHom_apply]

/-- The element `1 ⊗ a` acts by the base change of multiplication by `a`, that is, by
`TauCeti.baseChangeToModuleEnd`. -/
theorem baseChangeLsmul_one_tmul (a : A) :
    baseChangeLsmul R S A M (1 ⊗ₜ a) = baseChangeToModuleEnd R S A M a := by
  ext
  simp

variable {R S A M}

/-- The base change of an `A`-linear map commutes with the actions of `S ⊗[R] A`. -/
theorem baseChange_baseChangeLsmul {N : Type*} [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (f : M →ₗ[A] N) (z : S ⊗[R] A) (u : S ⊗[R] M) :
    (f.restrictScalars R).baseChange S (baseChangeLsmul R S A M z u) =
      baseChangeLsmul R S A N z ((f.restrictScalars R).baseChange S u) := by
  induction z with
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul s a =>
    induction u with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul t m => simp

/-- An `S`-linear endomorphism of `S ⊗[R] M` that commutes with multiplication by every element of
`A` commutes with the action of `S ⊗[R] A`. -/
theorem commute_baseChangeLsmul {T : Module.End S (S ⊗[R] M)}
    (hT : ∀ a : A, Commute T (baseChangeToModuleEnd R S A M a)) (z : S ⊗[R] A) :
    Commute T (baseChangeLsmul R S A M z) := by
  induction z with
  | add z w hz hw => exact map_add (baseChangeLsmul R S A M) z w ▸ hz.add_right hw
  | tmul s a =>
    rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
      baseChangeLsmul_one_tmul]
    exact (hT a).smul_right s

end Action

section Pushout

variable (R S T B : Type*) {A : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
  [CommSemiring A] [CommSemiring B] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  [Algebra R A] [Algebra S B] [Algebra A B] [Algebra R B] [IsScalarTower R S B]
  [IsScalarTower R A B] [Algebra.IsPushout R S A B]

/-- If `B` is the base change of `A` from `R` to `S`, then `T ⊗[R] A ≃ T ⊗[S] B` for every
`S`-algebra `T`, by `t ⊗ a ↦ t ⊗ a`. -/
noncomputable def baseChangeEquivOfIsPushout : T ⊗[R] A ≃ₐ[T] T ⊗[S] B :=
  (Algebra.TensorProduct.cancelBaseChange R S T T A).symm.trans
    (Algebra.TensorProduct.congr .refl (Algebra.IsPushout.equiv R S A B))

@[simp]
theorem baseChangeEquivOfIsPushout_tmul (t : T) (a : A) :
    baseChangeEquivOfIsPushout R S T B (t ⊗ₜ a) = t ⊗ₜ algebraMap A B a := by
  simp [baseChangeEquivOfIsPushout, Algebra.IsPushout.equiv_tmul]

@[simp]
theorem baseChangeEquivOfIsPushout_symm_tmul (t : T) (a : A) :
    (baseChangeEquivOfIsPushout R S T B).symm (t ⊗ₜ algebraMap A B a) = t ⊗ₜ a := by
  rw [AlgEquiv.symm_apply_eq, baseChangeEquivOfIsPushout_tmul]

end Pushout

end TauCeti
