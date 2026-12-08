/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.StdBasis

/-!
# Pure tensors in Kronecker coordinates

Via the tensor product of the standard coordinate bases, products of spanning families give
a spanning family in the tensor coordinates. A Kronecker product of matrices acts on a pure tensor
`fun p ↦ ξ p.1 * η p.2` factorwise (`TauCeti.kronecker_mulVec_pureTensor`).
-/

public section

open Module
open scoped Matrix Kronecker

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
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def, LinearEquiv.coe_toLinearMap,
    h, Submodule.map_top, LinearEquiv.range] using he

/-- A Kronecker product of matrices sends the pure tensor of `ξ` and `η` to the pure tensor of
their images. -/
theorem kronecker_mulVec_pureTensor {R l m l' m' : Type*} [CommSemiring R] [Fintype m]
    [Fintype m'] (A : Matrix l m R) (B : Matrix l' m' R) (ξ : m → R) (η : m' → R) :
    (A ⊗ₖ B) *ᵥ (fun p ↦ ξ p.1 * η p.2) = fun p ↦ (A *ᵥ ξ) p.1 * (B *ᵥ η) p.2 := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end TauCeti
