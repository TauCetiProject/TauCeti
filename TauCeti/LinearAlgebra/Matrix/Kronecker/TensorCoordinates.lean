/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.StdBasis

/-!
# Pure tensors in Kronecker coordinates

A Kronecker product acts on a pure tensor by acting in each factor separately, and pairings of
pure tensors factor accordingly. Via the tensor product of the standard coordinate bases,
products of spanning families give a spanning family in the tensor coordinates.
-/

public section

open Module
open scoped Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] {a b : ι → Type*}

/-- A Kronecker product acts on a pure tensor by acting in each coordinate factor. -/
theorem kroneckerPi_mulVec_prod {R : Type*} [CommSemiring R] [DecidableEq ι] [∀ i, Fintype (b i)]
    (A : ∀ i, Matrix (a i) (b i) R) (v : ∀ i, b i → R) :
    kroneckerPi A *ᵥ (fun j ↦ ∏ i, v i (j i)) = fun j ↦ ∏ i, (A i *ᵥ v i) (j i) := by
  classical
  funext j
  simp only [mulVec, dotProduct, kroneckerPi_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The pairing of two pure tensors for a Kronecker product of matrices is the product of
    the factor pairings. -/
theorem prod_dotProduct_kroneckerPi_mulVec_prod {R : Type*} [CommSemiring R] [DecidableEq ι]
    [∀ i, Fintype (a i)] [∀ i, Fintype (b i)] (A : ∀ i, Matrix (a i) (b i) R)
    (u : ∀ i, a i → R) (v : ∀ i, b i → R) :
    (fun j ↦ ∏ i, u i (j i)) ⬝ᵥ (kroneckerPi A *ᵥ (fun j ↦ ∏ i, v i (j i))) =
      ∏ i, u i ⬝ᵥ (A i *ᵥ v i) := by
  classical
  rw [kroneckerPi_mulVec_prod]
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib]

end Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] {a : ι → Type*}

/-- Products of the coordinates of factorwise spanning families span the tensor coordinate
space. The index of a generator chooses one vector independently in each factor. -/
theorem span_range_prod_coordinates_eq_top {R : Type*} [CommSemiring R]
    [∀ i, Finite (a i)] {γ : ι → Type*} (v : ∀ i, γ i → (a i → R))
    (hv : ∀ i, Submodule.span R (Set.range (v i)) = ⊤) :
    Submodule.span R
      (Set.range fun t : ∀ i, γ i ↦ fun j : ∀ i, a i ↦ ∏ i, v i (t i) (j i)) = ⊤ := by
  classical
  let : ∀ i, Fintype (a i) := fun i ↦ Fintype.ofFinite (a i)
  let B := Basis.piTensorProduct (fun i ↦ Pi.basisFun R (a i))
  let e := B.equivFun
  have h (t : ∀ i, γ i) : e (PiTensorProduct.tprod R (fun i ↦ v i (t i))) =
      fun j ↦ ∏ i, v i (t i) (j i) := by
    funext j
    simp only [e, B, Module.Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply,
      Pi.basisFun_repr]
  have he := congrArg (Submodule.map e.toLinearMap) (PiTensorProduct.submodule_span_eq_top hv)
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def, LinearEquiv.coe_coe, h,
    Submodule.map_top, LinearEquiv.range] using he

end TauCeti
