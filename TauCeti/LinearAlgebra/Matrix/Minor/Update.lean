/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Minor
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Principal minors after replacing a column

Replacing a column outside a principal submatrix leaves its determinant unchanged.
Replacing a column inside it is the corresponding column replacement in the submatrix.
These identities allow determinant expansions by columns to be used on principal minors.
-/

public section

namespace Matrix

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- Replacing a column outside a principal minor does not change that minor. -/
@[simp]
theorem principalMinor_updateCol_of_notMem (A : Matrix V V R) (s : Finset V)
    {k : V} (hk : k ∉ s) (v : V → R) :
    (A.updateCol k v).principalMinor s = A.principalMinor s := by
  rw [principalMinor_def, principalMinor_def]
  congr 1
  ext i j
  exact updateCol_ne (fun h => hk (h ▸ j.property))

/-- Replacing a column inside a principal minor amounts to replacing that column in the
principal submatrix. -/
theorem principalMinor_updateCol_of_mem (A : Matrix V V R) (s : Finset V)
    {k : V} (hk : k ∈ s) (v : V → R) :
    (A.updateCol k v).principalMinor s =
      ((A.submatrix (Subtype.val : s → V) Subtype.val).updateCol ⟨k, hk⟩
        (fun i => v i)).det := by
  rw [principalMinor_def]
  congr 1
  ext i j
  simp [updateCol_apply, Subtype.ext_iff]

/-- Splitting the column-replacement convolution according to whether the replaced column
belongs to `s` leaves one unchanged minor in each summand. -/
theorem sum_principalMinor_updateCol_mul_compl [Fintype V] (A : Matrix V V R)
    (s : Finset V) (v : V → R) :
    (∑ k, (A.updateCol k v).principalMinor s * (A.updateCol k v).principalMinor sᶜ) =
      (∑ k ∈ s, (A.updateCol k v).principalMinor s) * A.principalMinor sᶜ +
        A.principalMinor s * ∑ k ∈ sᶜ, (A.updateCol k v).principalMinor sᶜ := by
  rw [← Finset.sum_add_sum_compl s, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by simp [hk]
  · exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_compl.1 hk]

end Matrix
