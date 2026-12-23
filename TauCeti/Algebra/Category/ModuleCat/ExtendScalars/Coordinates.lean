/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Coordinates in a finite free scalar extension

A basis of the scalar ring over the base ring identifies the underlying base module
of a scalar extension with a product of copies of the original module. No freeness
assumption on the module being extended is needed.
-/

public section

open CategoryTheory Module TensorProduct
open scoped ModuleCat.RestrictedAction ChangeOfRings

namespace ModuleCat.ExtendScalars

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : ModuleCat R)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι R ((restrictScalars f).obj (ModuleCat.of S S)))

private noncomputable def decomp {V : Type*} [AddCommGroup V] [Module R V]
    (e : Basis ι R V) : V ⊗[R] M ≃ₗ[R] (ι → M) :=
  (TensorProduct.comm R V M).trans
    ((TensorProduct.congr (LinearEquiv.refl R M) e.equivFun).trans (piScalarRight R R M ι))

private theorem decomp_tmul {V : Type*} [AddCommGroup V] [Module R V]
    (e : Basis ι R V) (s : V) (x : M) (i : ι) :
    decomp M e (s ⊗ₜ[R] x) i = e.repr s i • x := by
  rw [decomp, LinearEquiv.trans_apply, TensorProduct.comm_tmul, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, piScalarRight_apply, piScalarRightHom_tmul]
  exact congrArg (· • x) (congrFun (e.equivFun_apply s) i)

/-- Coordinates of a scalar extension in a finite basis of the scalar ring. -/
noncomputable def basisCoordinates :
     ((restrictScalars f).obj ((extendScalars f).obj M)) ≃ₗ[R] (ι → M) :=
  decomp M b

/-- A pure tensor has coordinates obtained by scaling the vector. -/
@[simp] theorem basisCoordinates_tmul (s : S) (x : M) (i : ι) :
    basisCoordinates f M b (s ⊗ₜ[R, f] x) i = b.repr s i • x :=
  decomp_tmul M b s x i

/-- A vector in the `i`th factor maps to the tensor with the `i`th basis element. -/
@[simp] theorem basisCoordinates_symm_single (x : M) (i : ι) :
    (basisCoordinates f M b).symm (Pi.single i x) = b i ⊗ₜ[R, f] x := by
  apply (basisCoordinates f M b).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  erw [basisCoordinates_tmul, Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  split <;> simp_all

/-- Reconstruction of an element from its coordinates. -/
theorem basisCoordinates_sum (x : (extendScalars f).obj M) :
    ∑ i, (b i ⊗ₜ[R, f] (basisCoordinates f M b x i)) = x := by
  simp_rw [← basisCoordinates_symm_single]
  erw [← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]

end ModuleCat.ExtendScalars
