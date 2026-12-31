/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Cancellation of permutation lengths

If every inversion of `v⁻¹` is an inversion of `u`, multiplying `u` by `v` cancels
exactly `length v` inversions. This is the inversion-set criterion for the corresponding
weak-order relation. It is useful when a shuffle exchanges two blocks whose images under
`u` are in reverse order, as in tableau straightening.

Such a permutation `v` arises by sorting: if `m` and `r` are nonincreasing, then the stable sort of
the vector `i ↦ r (u i) + m i` into nonincreasing order has this property
(`Equiv.Perm.permCoxeterSystem_length_mul_sortDesc_add_length`).

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 3.1.
-/

public section

namespace Equiv.Perm

open TauCeti TauCeti.BraidGroup

variable {n : ℕ}

private theorem inversions_cancel_transposition {u v : Perm (Fin n)}
    (h : ∀ a b, a < b → v⁻¹ b < v⁻¹ a → u b < u a)
    {i : Fin (n - 1)} (hi : v⁻¹ (strandSucc i) < v⁻¹ (strand i)) :
    ∀ a b, a < b →
      (transposition i * v)⁻¹ b < (transposition i * v)⁻¹ a →
        (u * transposition i) b < (u * transposition i) a := by
  intro a b hab hv
  simp only [mul_inv_rev, Equiv.Perm.inv_def, symm_transposition, mul_apply] at hv ⊢
  rcases lt_or_gt_of_ne ((transposition i).injective.ne hab.ne) with hs | hs
  · exact h _ _ hs hv
  · obtain ⟨rfl, rfl⟩ := eq_strand_of_transposition_lt hab hs
    simp only [transposition_apply_strand, transposition_apply_strandSucc] at hv
    exact (hi.not_gt hv).elim

/-- If every inversion of `v⁻¹` is an inversion of `u`, right multiplication by `v`
cancels exactly the Coxeter length of `v`. -/
theorem permCoxeterSystem_length_mul_add_length_of_inversions (u v : Perm (Fin n))
    (h : ∀ a b, a < b → v⁻¹ b < v⁻¹ a → u b < u a) :
    (permCoxeterSystem n).length (u * v) + (permCoxeterSystem n).length v =
      (permCoxeterSystem n).length u := by
  induction hv : (permCoxeterSystem n).length v using Nat.strong_induction_on
      generalizing u v with
  | ind k ih =>
    by_cases hv1 : v = 1
    · simp_all
    obtain ⟨i, hi⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one hv1
    have hiv : v⁻¹ (strandSucc i) < v⁻¹ (strand i) :=
      isLeftDescent_permCoxeterSystem_iff.mp hi
    have hiu : (permCoxeterSystem n).IsRightDescent u i :=
      isRightDescent_permCoxeterSystem_iff.mpr (h _ _ (Fin.lt_def.mpr (by simp)) hiv)
    have hvlen := (permCoxeterSystem n).isLeftDescent_iff.mp hi
    have hulen := (permCoxeterSystem n).isRightDescent_iff.mp hiu
    rw [permCoxeterSystem_simple] at hvlen hulen
    have he := ih ((permCoxeterSystem n).length (transposition i * v))
      (by omega) (u * transposition i) (transposition i * v)
      (inversions_cancel_transposition h hiv) rfl
    simp only [mul_assoc, ← mul_assoc (transposition i), transposition_mul_self, one_mul] at he
    omega

/-- Let `m` and `r` be nonincreasing. Right multiplication of `z` by the stable permutation that
sorts the vector `i ↦ r (z i) + m i` into nonincreasing order cancels exactly the Coxeter length of
this permutation, since all inversions of its inverse are inversions of `z`. -/
theorem permCoxeterSystem_length_mul_sortDesc_add_length {α : Type*} [LinearOrder α] [Add α]
    [AddLeftMono α] [AddRightMono α] {m r : Fin n → α} (hm : Antitone m) (hr : Antitone r)
    (z : Perm (Fin n)) :
    (permCoxeterSystem n).length (z * Tuple.sortDesc fun i ↦ r (z i) + m i) +
        (permCoxeterSystem n).length (Tuple.sortDesc fun i ↦ r (z i) + m i) =
      (permCoxeterSystem n).length z := by
  refine permCoxeterSystem_length_mul_add_length_of_inversions _ _ fun i j hij h ↦ ?_
  set β : Fin n → α := fun i ↦ r (z i) + m i
  by_contra! hz
  -- both entries of `β` agree, so the stable sort keeps their order
  have hle : β i ≤ β j := by simpa using Tuple.antitone_sortDesc β h.le
  have hge : β j ≤ β i := add_le_add (hr hz) (hm hij.le)
  exact hij.not_ge ((Tuple.isStable_iff_imp β _).1 (Tuple.isStable_sortDesc β) (hge.antisymm hle)
    h.le)

end Equiv.Perm
