/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# The entries of an invertible matrix and of its inverse

For `g ∈ GL_ι(A)` this file defines the tuple `Matrix.GeneralLinearGroup.entriesAndInv g` of the
entries of `g` followed by the entries of `g⁻¹`. Up to zeros and the order of the coordinates, these
are the entries of the block matrix `diag(g, (g⁻¹)ᵀ)`, the direct sum of the standard representation
and its dual.

## Main definitions

* `Matrix.GeneralLinearGroup.entriesAndInv`: the entries of an invertible matrix and of its inverse.

## Main results

* `Matrix.GeneralLinearGroup.sum_mul_inv_apply_self`: the diagonal entries of `g * g⁻¹` are `1`, in
  terms of the entries of `g` and `g⁻¹`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [Semiring A]

/-- The diagonal entries of `g * g⁻¹` are `1`. -/
theorem sum_mul_inv_apply_self (g : GL ι A) (i : ι) :
    ∑ k, (g : Matrix ι ι A) i k * (↑g⁻¹ : Matrix ι ι A) k i = 1 := by
  rw [← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]

/-- The entries of an invertible matrix, followed by the entries of its inverse. -/
def entriesAndInv (g : GL ι A) : (ι × ι) ⊕ (ι × ι) → A :=
  Sum.elim (fun p ↦ (g : Matrix ι ι A) p.1 p.2) fun p ↦ (↑g⁻¹ : Matrix ι ι A) p.1 p.2

@[simp]
theorem entriesAndInv_inl (g : GL ι A) (p : ι × ι) :
    g.entriesAndInv (.inl p) = (g : Matrix ι ι A) p.1 p.2 := (rfl)

@[simp]
theorem entriesAndInv_inr (g : GL ι A) (p : ι × ι) :
    g.entriesAndInv (.inr p) = (↑g⁻¹ : Matrix ι ι A) p.1 p.2 := (rfl)

/-- Inverting the matrix exchanges the two halves of the tuple of entries. -/
theorem entriesAndInv_inv (g : GL ι A) :
    g⁻¹.entriesAndInv = g.entriesAndInv ∘ Equiv.sumComm (ι × ι) (ι × ι) := by
  ext (p | p)
  · rfl
  · simp only [entriesAndInv_inr, inv_inv, Function.comp_apply, Equiv.sumComm_apply, Sum.swap_inr,
      entriesAndInv_inl]

/-- The tuple of entries is natural in the ring. -/
theorem entriesAndInv_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : GL ι R) :
    (map f g).entriesAndInv = f ∘ g.entriesAndInv := by
  ext (p | p)
  · rw [entriesAndInv_inl, GeneralLinearGroup.map_apply, Function.comp_apply, entriesAndInv_inl]
  · rw [entriesAndInv_inr, ← map_inv, GeneralLinearGroup.map_apply, Function.comp_apply,
      entriesAndInv_inr]

@[fun_prop]
theorem continuous_entriesAndInv [TopologicalSpace A] :
    Continuous (entriesAndInv : GL ι A → (ι × ι) ⊕ (ι × ι) → A) :=
  continuous_pi fun
    | .inl p => Units.continuous_val.matrix_elem p.1 p.2
    | .inr p => Units.continuous_coe_inv.matrix_elem p.1 p.2

end Matrix.GeneralLinearGroup
