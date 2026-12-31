/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
import Mathlib.Logic.Equiv.Fintype

/-!
# Majorization by a two-valued vector

A vector whose coordinates take only two values `c < d` is determined up to a permutation of the
coordinates by its sum. If such a vector `y` majorizes `x` (`TauCeti.Majorizes x y`), then the
coordinates of `x` lie between `c` and `d`; so if none of them lies strictly between `c` and `d`,
then `x` is a permutation of `y`.

For integer vectors and `d = c + 1` the last condition always holds. These `y` are the minuscule
cocharacters of `GL_n`, and the statement says that they are minimal for the dominance order.

## Main statements

* `TauCeti.exists_perm_eq_comp_of_sum_eq`: two vectors with values in `{c, d}` and the same sum are
  permutations of each other.
* `TauCeti.Majorizes.exists_perm_eq_comp`: a vector majorized by a vector with values in `{c, d}`,
  and with no coordinate strictly between `c` and `d`, is a permutation of it.

## References

* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed. (2011), Chapter 1.
-/

public section

open Finset

namespace TauCeti

variable {ι M : Type*} [Fintype ι] [AddCommMonoid M] {x y : ι → M} {c d : M}

/-- **Two-valued vectors with the same sum are permutations of each other**: if `x` and `y` both
take values in the same pair `{c, d}` of elements of a cancellative torsion-free commutative monoid
and have the same sum, then `x` is a permutation of `y`. -/
theorem exists_perm_eq_comp_of_sum_eq [IsCancelAdd M] [IsAddTorsionFree M]
    (hx : ∀ i, x i = c ∨ x i = d) (hy : ∀ i, y i = c ∨ y i = d)
    (h : ∑ i, x i = ∑ i, y i) : ∃ τ : Equiv.Perm ι, x = y ∘ τ := by
  classical
  rcases eq_or_ne d c with rfl | hcd
  · exact ⟨1, funext fun i ↦ ((hx i).elim id id).trans ((hy i).elim id id).symm⟩
  have hsum {z : ι → M} (hz : ∀ i, z i = c ∨ z i = d) :
      ∑ i, z i = #{i | z i = d} • d + #{i | z i ≠ d} • c := by
    rw [← sum_filter_add_sum_filter_not univ (z · = d) z]
    exact congrArg₂ _ (sum_eq_card_nsmul fun i hi ↦ (mem_filter.1 hi).2)
      (sum_eq_card_nsmul fun i hi ↦ (hz i).resolve_right (mem_filter.1 hi).2)
  -- `a • d + b • c = a' • d + b' • c` with `a + b = a' + b'` and `a ≤ a'` gives `a = a'`.
  have hle {a b a' b' : ℕ} (hab : a + b = a' + b') (h : a • d + b • c = a' • d + b' • c) :
      a' ≤ a := by
    by_contra! hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain rfl : b = m + 1 + b' := by lia
    rw [add_assoc a, add_nsmul c, add_nsmul d, add_assoc, add_left_cancel_iff,
      add_right_cancel_iff] at h
    exact hcd ((AddCommute.all c d).eq_of_nsmul_eq_nsmul m.succ_ne_zero h).symm
  have hcount (z : ι → M) : #{i | z i = d} + #{i | z i ≠ d} = Fintype.card ι :=
    card_filter_add_card_filter_not _
  rw [hsum hx, hsum hy] at h
  have hn := (hcount x).trans (hcount y).symm
  let e : {i // x i = d} ≃ {i // y i = d} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hle hn.symm h.symm).antisymm (hle hn h))
  refine ⟨e.extendSubtype, funext fun i ↦ ?_⟩
  by_cases hi : x i = d
  · exact hi.trans (e.extendSubtype_mem i hi).symm
  · exact ((hx i).resolve_right hi).trans ((hy _).resolve_right (e.extendSubtype_not_mem i hi)).symm

/-- **A vector majorized by a two-valued vector.** Let `y` take only the values `c ≤ d`, and let `y`
majorize `x`. If no coordinate of `x` lies strictly between `c` and `d`, then `x` is a permutation
of `y`. In particular, an integer vector majorized by a vector with values in `{m, m + 1}` is a
permutation of it. -/
theorem Majorizes.exists_perm_eq_comp [LinearOrder M] [IsOrderedCancelAddMonoid M]
    (h : Majorizes x y) (hcd : c ≤ d) (hy : ∀ i, y i = c ∨ y i = d) (hx : ∀ i, x i ≤ c ∨ d ≤ x i) :
    ∃ τ : Equiv.Perm ι, x = y ∘ τ := by
  have hc := h.le_apply (c := c) fun j ↦ (hy j).elim ge_of_eq fun hj ↦ hcd.trans_eq hj.symm
  have hd := h.apply_le (c := d) fun j ↦ (hy j).elim (fun hj ↦ hj.trans_le hcd) le_of_eq
  exact exists_perm_eq_comp_of_sum_eq
    (fun i ↦ (hx i).imp (·.antisymm (hc i)) ((hd i).antisymm ·)) hy h.sum

end TauCeti
