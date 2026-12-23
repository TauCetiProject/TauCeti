/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinates in a finite free scalar extension

A scalar basis gives coordinates on the extension of any module, including nonfree ones.
-/

public section

open CategoryTheory Module TensorProduct
open scoped ModuleCat.RestrictedAction ChangeOfRings

namespace ModuleCat.ExtendScalars

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : ModuleCat R)
    {ι : Type*} [DecidableEq ι]
    (b : Basis ι R ((restrictScalars f).obj (ModuleCat.of S S)))

section
variable [Finite ι]

/-- Coordinates of a scalar extension in a finite basis of the scalar ring. -/
noncomputable def basisCoordinates :
     ((restrictScalars f).obj ((extendScalars f).obj M)) ≃ₗ[R] (ι → M) :=
  (TensorProduct.equivFinsuppOfBasisLeft b).trans (Finsupp.linearEquivFunOnFinite R M ι)

/-- A pure tensor has coordinates obtained by scaling the vector. -/
@[simp] theorem basisCoordinates_tmul (s : S) (x : M) (i : ι) :
    basisCoordinates f M b (s ⊗ₜ[R, f] x) i = b.repr s i • x :=
  TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply b s x i

/-- A vector in the `i`th factor maps to the tensor with the `i`th basis element. -/
@[simp] theorem basisCoordinates_symm_single (x : M) (i : ι) :
    (basisCoordinates f M b).symm (Pi.single i x) = b i ⊗ₜ[R, f] x := by
  unfold basisCoordinates
  -- The restricted scalar extension and the tensor product share the same elements.
  erw [LinearEquiv.symm_trans_apply, Finsupp.linearEquivFunOnFinite_symm_single,
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_single_index]
  · rfl
  · simp

end

/-- The inverse coordinate map sums the basis tensors. -/
@[simp] theorem basisCoordinates_symm_apply [Fintype ι] (x : ι → M) :
    (basisCoordinates f M b).symm x = ∑ i, b i ⊗ₜ[R, f] x i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ basisCoordinates_symm_single f M b (x i) i

/-- Reconstruction of an element from its coordinates. -/
theorem basisCoordinates_sum [Fintype ι] (x : (extendScalars f).obj M) :
    ∑ i, (b i ⊗ₜ[R, f] (basisCoordinates f M b x i)) = x :=
  (basisCoordinates_symm_apply f M b _).symm.trans ((basisCoordinates f M b).symm_apply_apply x)

end ModuleCat.ExtendScalars
