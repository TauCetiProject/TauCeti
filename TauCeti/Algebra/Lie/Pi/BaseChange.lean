/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Extension of scalars of a finite product of Lie algebras

The tensor product isomorphism for finite products respects brackets.
In particular, the complexification of a finite product of real Lie
algebras is the product of their complexifications, as needed for the
infinite places in the factored presentation of automorphic representations.
-/

public noncomputable section

open scoped TensorProduct

namespace LieAlgebra.Pi

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] {ι : Type*}
  (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]

/-- Each coordinate of the tensor product comparison is the scalar
extension of a projection. This holds even for infinite products. -/
theorem piRightHom_apply (x : A ⊗[R] (∀ i, L i)) (i : ι) :
    TensorProduct.piRightHom R A A L x i = (LieHom.proj (R := R) (L := L) i).baseChange A x := by
  have h := LieHom.coe_baseChange A (LieHom.proj (R := R) (L := L) i)
  have hp : (LieHom.proj (R := R) (L := L) i : (∀ i, L i) →ₗ[R] L i) = LinearMap.proj i :=
    LinearMap.ext fun _ ↦ LieHom.proj_apply _ _
  rw [hp] at h
  exact (TensorProduct.piRightHom_apply_eq_lTensor_proj A x i).trans (LinearMap.congr_fun h x).symm

/-- Extension of scalars commutes with finite products of Lie algebras. -/
def baseChangeEquiv [Finite ι] : A ⊗[R] (∀ i, L i) ≃ₗ⁅A⁆ ∀ i, A ⊗[R] L i := by
  classical
  let := Fintype.ofFinite ι
  have h (X Y : A ⊗[R] (∀ i, L i)) :
      TensorProduct.piRight R A A L ⁅X, Y⁆ =
        ⁅TensorProduct.piRight R A A L X, TensorProduct.piRight R A A L Y⁆ := by
    funext i
    simp only [bracket_apply, TensorProduct.piRight_apply, piRightHom_apply, LieHom.map_lie]
  exact { TensorProduct.piRight R A A L with map_lie' := h _ _ }

theorem toLinearEquiv_baseChangeEquiv [Fintype ι] [DecidableEq ι] :
    (baseChangeEquiv R A L).toLinearEquiv = TensorProduct.piRight R A A L := by
  apply LinearEquiv.ext
  intro x
  rfl

variable [Finite ι]

@[simp]
theorem baseChangeEquiv_apply (x : A ⊗[R] (∀ i, L i)) (i : ι) :
    baseChangeEquiv R A L x i = (LieHom.proj (R := R) (L := L) i).baseChange A x :=
  piRightHom_apply R A L x i

@[simp]
theorem baseChangeEquiv_tmul (a : A) (x : ∀ i, L i) :
    baseChangeEquiv R A L (a ⊗ₜ[R] x) = fun i ↦ a ⊗ₜ[R] x i := (rfl)

@[simp]
theorem baseChangeEquiv_symm_apply_tmul (a : A) (x : ∀ i, L i) :
    (baseChangeEquiv R A L).symm (fun i ↦ a ⊗ₜ[R] x i) = a ⊗ₜ[R] x := by
  rw [← baseChangeEquiv_tmul, LieEquiv.symm_apply_apply]

/-- Inclusion of a single factor under the inverse comparison is the scalar extension
of the corresponding Lie algebra inclusion. -/
theorem baseChangeEquiv_symm_single [DecidableEq ι] (i : ι) (y : A ⊗[R] L i) :
    (baseChangeEquiv R A L).symm (Pi.single i y) = (LieHom.single R L i).baseChange A y := by
  let := Fintype.ofFinite ι
  rw [LieEquiv.symm_apply_eq]
  have hs : (LieHom.single R L i : L i →ₗ[R] ∀ j, L j) = LinearMap.single R L i :=
    LinearMap.ext fun x ↦ LieHom.single_apply i x
  have h := LieHom.coe_baseChange A (LieHom.single R L i)
  rw [hs] at h
  change Pi.single i y = (baseChangeEquiv R A L).toLinearEquiv
    (((LieHom.single R L i).baseChange A : _ →ₗ[A] _) y)
  rw [toLinearEquiv_baseChangeEquiv, h]
  exact (LinearMap.congr_fun
    (TensorProduct.piRight_comp_baseChange_single (R := R) (M := L) A i) y).symm

@[simp]
theorem baseChangeEquiv_symm_single_tmul [DecidableEq ι] (i : ι) (a : A) (x : L i) :
    (baseChangeEquiv R A L).symm (Pi.single i (a ⊗ₜ[R] x)) = a ⊗ₜ[R] Pi.single i x := by
  rw [baseChangeEquiv_symm_single, LieHom.baseChange_tmul, LieHom.single_apply]

end LieAlgebra.Pi
