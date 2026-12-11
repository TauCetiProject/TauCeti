/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ProjectiveTuple

import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import TauCeti.NumberTheory.Height.Kronecker

/-!
# Coefficient height of the forms for large unit-equation solutions

The local systems for the large-height regime use only coordinate forms and the sum of the
coordinates. The tuple of determinants obtained by choosing distinct forms from this set has
absolute projective height one. This gives the coefficient-height input to the parametric
subspace cover, uniformly over the number field of the solutions.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in
  a multiplicative group*, Annals of Mathematics 155 (2002), §§9–10.
* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace Theorem*,
  Annals of Mathematics 177 (2013), (2.12) and Theorem 2.1.
-/

public section

namespace TauCeti

open Matrix

/-- If each form in `A` is a coordinate form or the sum of the coordinates, the tuple
of determinants indexed by the selections of `n` distinct forms from `A` has absolute
projective height one. This includes the empty determinant tuple. -/
theorem absoluteProjectiveTupleHeight_det_eq_one_of_coordinate_or_sum
    {F : Type*} [Field F] [CharZero F] {n : ℕ} (A : Finset (Fin n → F))
    (hA : ∀ a ∈ A, a = 1 ∨ ∃ i, a = Pi.single i 1) :
    absoluteProjectiveTupleHeight (fun e : Fin n ↪ A ↦ (of fun i ↦ (e i).val).det) = 1 := by
  classical
  let sumRow : Matrix Unit (Fin n) F := of fun _ _ ↦ 1
  have hsumRow : sumRow.IsTotallyUnimodular := by
    intro k f g hf _
    have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
    interval_cases k
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp [sumRow]⟩
  let M := fromRows sumRow (1 : Matrix (Fin n) (Fin n) F)
  have hM : M.IsTotallyUnimodular := hsumRow.fromRows_one
  have hrow (a : A) : ∃ j, M j = a.val := by
    rcases hA a.val a.property with h | ⟨i, h⟩
    · exact ⟨Sum.inl (), funext fun j ↦ by simp [M, sumRow, h]⟩
    · exact ⟨Sum.inr i, funext fun j ↦ by simp [M, one_eq_pi_single, h]⟩
  choose row hrow using hrow
  apply absoluteProjectiveTupleHeight_eq_one_of_forall_eq_zero_or_isOfFinOrder
  intro e
  have he : M.submatrix (row ∘ e) id = of (fun i ↦ (e i).val) :=
    Matrix.ext fun i j ↦ congrFun (hrow (e i)) j
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff M).mp hM n (row ∘ e) id
  rw [← he, ← hs]
  have hneg : IsOfFinOrder (-1 : F) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, Nat.zero_lt_two, by simp⟩
  cases s <;> simp [hneg]

end TauCeti
