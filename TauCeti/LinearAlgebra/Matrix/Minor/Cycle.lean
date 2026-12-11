/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.GroupTheory.Perm.Cycle.Subsets
import TauCeti.LinearAlgebra.Matrix.Permanent.CharTwo
import TauCeti.LinearAlgebra.Matrix.Permanent.Basic

/-!
# Complementary principal minors and single cycles

Over a ring of characteristic two, sum the products of complementary principal minors over
all subsets containing a distinguished vertex. Only permutations that are transitive on the
whole index type survive. A permutation with several orbits occurs once for each invariant
subset containing the distinguished vertex, and those subsets cancel in pairs.

This is the cycle cancellation in J. W. Moon, *Topics on Tournaments* (1968), proof of
Theorem 14, pp. 28–31. It applies to arbitrary matrices, including matrices with nonzero
diagonal; singleton orbits are included.
-/

public section

open Finset Equiv

namespace Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CharP R 2]

open Classical in
/-- In characteristic two, complementary principal minors enumerate the permutations
preserving their index sets, with the usual matrix-entry weights. -/
theorem principalMinor_mul_compl_eq_sum_perm (A : Matrix V V R) (s : Finset V) :
    A.principalMinor s * A.principalMinor sᶜ =
      ∑ σ : Perm V with ∀ x, σ x ∈ s ↔ x ∈ s, ∏ x, A (σ x) x := by
  let e : {x // ¬x ∈ s} ≃ (sᶜ : Finset V) :=
    Equiv.subtypeEquivRight fun x => (mem_compl (s := s) (a := x)).symm
  rw [principalMinor_def, principalMinor_def, det_eq_permanent_of_charTwo,
    det_eq_permanent_of_charTwo]
  have he : (A.submatrix (Subtype.val : {x // ¬x ∈ s} → V)
      (Subtype.val : {x // ¬x ∈ s} → V)).permanent =
      (A.submatrix (Subtype.val : (sᶜ : Finset V) → V)
        (Subtype.val : (sᶜ : Finset V) → V)).permanent := by
    -- Composing the subtype inclusions with `e` preserves their underlying vertices, so
    -- reindexing the complement matrix along `e` gives the matrix on `¬x ∈ s` definitionally.
    exact permanent_submatrix_equiv
      (A.submatrix (Subtype.val : (sᶜ : Finset V) → V) Subtype.val) e e
  rw [← he]
  exact permanent_submatrix_mul_compl_eq_sum_perm A (· ∈ s)

open Classical in
/-- **Complementary principal-minor cycle expansion.** In characteristic two, the sum
over subsets containing a distinguished vertex retains exactly the transitive permutations.
No zero-diagonal assumption is required, and on a singleton the identity contributes. -/
theorem sum_principalMinor_mul_compl_eq_sum_isCycleOn (A : Matrix V V R) (v : V) :
    (∑ s : Finset V with v ∈ s, A.principalMinor s * A.principalMinor sᶜ) =
      ∑ σ : Perm V with σ.IsCycleOn Set.univ, ∏ x, A (σ x) x := by
  classical
  simp_rw [principalMinor_mul_compl_eq_sum_perm, sum_filter]
  have hswap (s : Finset V) :
      (if v ∈ s then ∑ σ : Perm V,
        if ∀ x, σ x ∈ s ↔ x ∈ s then ∏ x, A (σ x) x else 0 else 0) =
      ∑ σ : Perm V, if v ∈ s then
        (if ∀ x, σ x ∈ s ↔ x ∈ s then ∏ x, A (σ x) x else 0) else 0 := by
    simp only [sum_ite_irrel, sum_const_zero]
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [← ite_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    σ.natCast_card_filter_invariant_eq_ite_isCycleOn (R := R) v]
  split_ifs <;> simp

end Matrix
