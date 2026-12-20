/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pi
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Detecting maps by a single tensor

For a right-linearly independent family `v`, applying `1 ⊗ f` to the tensor with
coordinates `v` recovers all entries of the matrix of `f` by uniqueness of the
coefficients in each row. This is the linear algebra behind the one-relation
representations used for Dowbor–Ringel–Simson, *Hereditary artinian rings of
finite representation type*, Proposition 1, p. 233.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Module k A]
  {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [SMulCommClass k Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  {P Q : Type*} [Fintype P] [LinearMap.CompatibleSMul (P → A) (Q → A) k A]

/-- A tensor with independent coordinates detects maps from a finite free left module
to any product of copies of the regular module. -/
theorem injective_lTensor_piRight_symm_of_linearIndependent
    {v : P → M} (hv : LinearIndependent Aᵐᵒᵖ v) :
    Function.Injective (fun f : (P → A) →ₗ[A] (Q → A) ↦
      lTensor k M f ((piRight k A M P).symm v)) := by
  classical
  intro f g h
  have he (i : P) : f (Pi.single i 1) = g (Pi.single i 1) := by
    funext j
    -- Project onto one coordinate before using the finite free tensor isomorphism.
    let e : (Q → A) →ₗ[k] (Unit → A) := LinearMap.pi fun _ ↦ LinearMap.proj j
    let proj := map (A := A) (LinearMap.id : M →ₗ[k] M) e
      (fun _ _ ↦ rfl) (fun _ _ ↦ by ext; rfl)
    have H := congrArg (fun t ↦ piRight k A M Unit (proj t) ()) h
    simp only [piRight_symm_apply, map_sum, lTensor_tmul, proj, map_tmul,
      LinearMap.id_apply, piRight_tmul, Finset.sum_apply] at H
    exact op_injective (Fintype.linearIndependent_iffₛ.mp hv
      (fun a ↦ op (f (Pi.single a 1) j)) (fun a ↦ op (g (Pi.single a 1) j)) H i)
  apply LinearMap.pi_ext
  intro i x
  have hx : (Pi.single i x : P → A) = x • Pi.single i (1 : A) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hx, map_smul, map_smul, he]

end TauCeti.BalancedTensorProduct
