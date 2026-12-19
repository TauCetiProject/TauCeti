/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.MvPolynomial.Lift

/-!
# Affine coordinates after scalar extension

A basis of a finite free module identifies its scalar extension with the points of
affine space. The variables of the polynomial ring record the coordinates in that basis.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace Module.Basis

variable {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (b : Module.Basis ι R A)
variable (S : Type*) [CommSemiring S] [Algebra R S]

/-- Affine space in the basis `b`, written with the scalar extension on the left. -/
def affinePointsEquiv [Finite ι] : (MvPolynomial ι R →ₐ[R] S) ≃ S ⊗[R] A :=
  (aevalEquiv ι R S).symm.trans (Algebra.TensorProduct.basis S b).equivFun.symm.toEquiv

variable {S}

/-- Evaluating the variables gives the coordinates of the corresponding tensor. -/
@[simp]
theorem affinePointsEquiv_apply [Fintype ι] (f : MvPolynomial ι R →ₐ[R] S) :
    affinePointsEquiv b S f = ∑ i, f (X i) ⊗ₜ[R] b i := by
  simp [affinePointsEquiv, Module.Basis.equivFun_symm_apply, TensorProduct.smul_tmul']

/-- The inverse point map evaluates the variables at the basis coefficients of the tensor. -/
@[simp]
theorem affinePointsEquiv_symm_apply_X [Finite ι] (x : S ⊗[R] A) (i : ι) :
    (b.affinePointsEquiv S).symm x (X i) = (Algebra.TensorProduct.basis S b).repr x i := by
  simp [affinePointsEquiv, Module.Basis.equivFun_apply]

end Module.Basis
