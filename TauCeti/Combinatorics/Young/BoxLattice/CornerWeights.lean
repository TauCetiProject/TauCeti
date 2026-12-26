/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.BoxLattice.Basic

import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.BigOperators.Fin

/-!
# Corner weights in Young's lattice

In an `m × n` rectangle, `TauCeti.YoungBox.cornerWeight` gives a box of content `k` (column
minus row) the weight `(n - k)(m + k)`. Over a ring this vanishes at the boundary contents
`n` and `-m`. For a single row of length `v < n`, the next box has weight `(n - v)(1 + v)`,
the raising coefficient in `TauCeti.exists_isProctorStructure_fin`.

`TauCeti.YoungBox.sum_addable_sub_sum_removable` computes the total weight of the addable
boxes minus that of the removable boxes as `mn - 2|λ|` over any ring, even without associative
multiplication. Over `ℚ`, let `U` add a box with this weight and `D` remove a box with coefficient
one. The difference gives the diagonal of `D * U - U * D`, the negative of the Proctor
commutator.

## References

* R. A. Proctor, *Solution of two difficult combinatorial problems with linear algebra*,
  Amer. Math. Monthly 89 (1982), 721–734, for the raising and lowering method on rectangles.
-/

public section

namespace TauCeti.YoungBox

section

variable {K : Type*} [NatCast K] [Sub K] [Add K] [Mul K]

/-- The raising weight of a box of content `k` in an `m × n` rectangle. -/
def cornerWeight (m n : ℕ) (k : K) : K := (n - k) * (m + k)

theorem cornerWeight_def (m n : ℕ) (k : K) :
    cornerWeight m n k = (n - k) * (m + k) := (rfl)

end

section

variable {K : Type*} [NonAssocRing K]

@[simp]
theorem cornerWeight_zero (m n : ℕ) :
    cornerWeight m n (0 : K) = (m : K) * n := by
  rw [cornerWeight_def, sub_zero, add_zero, Nat.cast_comm]

-- Match the boundary contents before simplification expands casts of successor dimensions.
@[simp↓]
theorem cornerWeight_natCast_self (m n : ℕ) :
    cornerWeight m n (n : K) = 0 := by
  rw [cornerWeight_def, sub_self, zero_mul]

@[simp↓]
theorem cornerWeight_neg_natCast_self (m n : ℕ) :
    cornerWeight m n (-(m : K)) = 0 := by
  rw [cornerWeight_def, add_neg_cancel, mul_zero]

@[simp]
theorem cornerWeight_ofNat_self (m n : ℕ) [n.AtLeastTwo] :
    cornerWeight m ofNat(n) (ofNat(n) : K) = 0 := by
  rw [← Nat.cast_ofNat (R := K), cornerWeight_natCast_self]

@[simp]
theorem cornerWeight_neg_ofNat_self (m n : ℕ) [m.AtLeastTwo] :
    cornerWeight ofNat(m) n (-(ofNat(m) : K)) = 0 := by
  rw [← Nat.cast_ofNat (R := K), cornerWeight_neg_natCast_self]

@[simp]
theorem cornerWeight_one_self (m : ℕ) : cornerWeight m 1 (1 : K) = 0 := by
  rw [← Nat.cast_one (R := K), cornerWeight_natCast_self]

@[simp]
theorem cornerWeight_neg_one_self (n : ℕ) : cornerWeight 1 n (-1 : K) = 0 := by
  rw [← Nat.cast_one (R := K), cornerWeight_neg_natCast_self]

end

variable {m n : ℕ}

-- Without the corner restrictions, each row contributes the corresponding difference
-- for the empty diagram minus twice its length. The empty diagram differences telescope.
private theorem sum_cornerWeight_sub {K : Type*} [NonAssocRing K] (n : ℕ) (v : Fin m → K) :
    (∑ i : Fin m, cornerWeight m n (v i - i.val)) -
    (∑ i : Fin m, cornerWeight m n (v i - i.val - 1)) =
      (m : K) * n - 2 * ∑ i, v i := by
  let f (i : Fin (m + 1)) := cornerWeight m n (-(i.val : K))
  have h : (∑ i : Fin m, (f i.castSucc - f i.succ)) = (m : K) * n := by
    rw [Fin.sum_univ_castSucc_sub_succ]
    simp [f]
  rw [← h, Finset.mul_sum]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [f, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ, cornerWeight_def]
  noncomm_ring

/-- The addable weight minus the removable weight is the area of the rectangle minus
twice the number of boxes. With rows indexed from zero, a row of length `v` at index `i`
has candidate contents `v - i` for addition and `v - i - 1` for removal. -/
theorem sum_addable_sub_sum_removable (l : YoungBox m n) (K : Type*) [NonAssocRing K] :
    (∑ i : Fin m, if l.IsAddable i then
      cornerWeight m n (((l.val i).val : K) - i.val) else 0) -
    (∑ i : Fin m, if l.IsRemovable i then
      cornerWeight m n (((l.val i).val : K) - i.val - 1) else 0) =
    (m : K) * n - 2 * grade ℕ l := by
  -- Compare the weights omitted from the two unrestricted sums.
  rw [grade_eq_sum, Nat.cast_sum, ← sum_cornerWeight_sub, sub_eq_sub_iff_sub_eq_sub]
  simp only [← Finset.sum_sub_distrib]
  cases m with
  | zero => simp
  | succ m =>
    conv_lhs => rw [Fin.sum_univ_succ, add_comm]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    apply congrArg₂ (· + ·)
    · -- Equal adjacent lengths give the same omitted box content on both sides.
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [isAddable_succ_iff, isRemovable_castSucc_iff]
      rcases (l.property i.castSucc_lt_succ.le).lt_or_eq with h | h
      · simp [h]
      · simp [h, sub_add_eq_sub_sub]
    · -- The first row can be blocked only at width n, the last only at length zero.
      simp only [isAddable_zero_iff, isRemovable_last_iff]
      trans 0
      · rw [sub_eq_zero, ite_eq_left_iff]
        intro h
        simp [(l.val 0).is_le.antisymm (not_lt.mp h)]
      · symm
        rw [sub_eq_zero, ite_eq_left_iff]
        intro h
        simp only [Nat.eq_zero_of_not_pos h, Nat.cast_zero, Fin.val_last, zero_sub]
        rw [← neg_add', ← Nat.cast_succ, cornerWeight_neg_natCast_self]

end TauCeti.YoungBox
