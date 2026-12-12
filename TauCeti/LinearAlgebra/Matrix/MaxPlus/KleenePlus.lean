/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Walk
public import TauCeti.Combinatorics.Quiver.Path.LoopErasure

/-!
# The max-plus Kleene plus

The Kleene plus of a square max-plus matrix is the entrywise maximum of its first `n` positive
powers, where `n` is the number of indices. If every closed walk has nonpositive weight, this
finite maximum is the greatest weight among all positive-length walks. Its diagonal entries
are the greatest weights of nonempty closed walks, and its max-plus square is bounded by itself.

Loop erasure supplies the uniform length bound without assuming irreducibility or that all
matrix entries are finite.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, §2.3.2 and §3.7.
-/

public section

namespace Matrix

open Finset

variable {n R : Type*} [Fintype n] [DecidableEq n]

section Defs

variable [Add R] [Zero R] [LinearOrder R]

/-- The Kleene plus is the entrywise maximum of the first `card n` positive max-plus powers.
The maximum over no powers is `⊥`. -/
def kleenePlus (A : Matrix n n (WithBot R)) : Matrix n n (WithBot R) :=
  of fun i j ↦ (Icc 1 (Fintype.card n)).sup fun k ↦ mpPow A k i j

theorem kleenePlus_apply (A : Matrix n n (WithBot R)) (i j : n) :
    kleenePlus A i j = (Icc 1 (Fintype.card n)).sup fun k ↦ mpPow A k i j :=
  (rfl)

/-- Each of the first `card n` positive powers is bounded by the Kleene plus. -/
theorem mpPow_le_kleenePlus_of_le_card (A : Matrix n n (WithBot R))
    {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card n) (i j : n) :
    mpPow A k i j ≤ kleenePlus A i j := by
  rw [kleenePlus_apply]
  exact le_sup (f := fun k ↦ mpPow A k i j) (mem_Icc.mpr ⟨hk, hkn⟩)

/-- Each Kleene-plus entry is attained by a positive power with exponent at most `card n`. -/
theorem exists_mpPow_eq_kleenePlus (A : Matrix n n (WithBot R)) (i j : n) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card n ∧ A.mpPow k i j = A.kleenePlus i j := by
  have : Nonempty n := ⟨i⟩
  have hn : (Icc 1 (Fintype.card n)).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩⟩
  obtain ⟨k, hk, heq⟩ := (Icc 1 (Fintype.card n)).exists_mem_eq_sup hn (fun k ↦ A.mpPow k i j)
  exact ⟨k, (mem_Icc.mp hk).1, (mem_Icc.mp hk).2, heq.symm.trans (A.kleenePlus_apply i j).symm⟩

/-- A Kleene-plus entry is finite exactly when some positive power has a finite entry there. -/
theorem kleenePlus_apply_ne_bot_iff (A : Matrix n n (WithBot R)) (i j : n) :
    A.kleenePlus i j ≠ ⊥ ↔ ∃ k, 0 < k ∧ A.mpPow k i j ≠ ⊥ := by
  constructor
  · intro h
    obtain ⟨k, hk, -, heq⟩ := A.exists_mpPow_eq_kleenePlus i j
    exact ⟨k, hk, heq.trans_ne h⟩
  · rintro ⟨k, hk, hfin⟩
    let := toQuiver A.mpPattern
    have hpos := (A.mpPow_ne_bot_iff_pow_mpPattern_pos k i j).mp hfin
    obtain ⟨⟨p, hp⟩⟩ := (pow_apply_pos_iff_nonempty_path A.mpPattern_apply_nonneg k i j).mp hpos
    obtain ⟨q, hq, hqn⟩ := p.exists_pos_length_le_card (hp ▸ hk)
    have hqpos :=
      (pow_apply_pos_iff_nonempty_path A.mpPattern_apply_nonneg q.length i j).mpr ⟨⟨q, rfl⟩⟩
    exact ne_bot_of_le_ne_bot ((A.mpPow_ne_bot_iff_pow_mpPattern_pos q.length i j).mpr hqpos)
      (A.mpPow_le_kleenePlus_of_le_card hq hqn i j)

/-- Every Kleene-plus entry of a matrix with irreducible finite-entry pattern is finite. -/
theorem kleenePlus_apply_ne_bot_of_isIrreducible (A : Matrix n n (WithBot R))
    (hA : A.mpPattern.IsIrreducible) (i j : n) : A.kleenePlus i j ≠ ⊥ :=
  (A.kleenePlus_apply_ne_bot_iff i j).mpr ((A.isIrreducible_mpPattern_iff.mp hA) i j)

/-- Diagonal entries of the Kleene plus are nonpositive if every closed walk has nonpositive
weight. Together with attainment, these are the greatest weights of nonempty closed walks. -/
theorem kleenePlus_apply_self_nonpos (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (i : n) : kleenePlus A i i ≤ 0 := by
  rw [kleenePlus_apply]
  apply Finset.sup_le
  intro k hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hk).1)
  exact hA l i

end Defs

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [IsOrderedAddMonoid R] in
/-- Every matrix entry is bounded by its Kleene-plus entry. -/
theorem self_le_kleenePlus (A : Matrix n n (WithBot R)) (i j : n) :
    A i j ≤ kleenePlus A i j := by
  have : Nonempty n := ⟨i⟩
  simpa using A.mpPow_le_kleenePlus_of_le_card (k := 1) Nat.one_pos Fintype.card_pos i j

/-- If every closed walk has nonpositive weight, every positive power is bounded by the
Kleene plus. No irreducibility hypothesis is needed. -/
theorem mpPow_le_kleenePlus (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) {k : ℕ} (hk : 0 < k) (i j : n) :
    mpPow A k i j ≤ kleenePlus A i j := by
  by_cases h : mpPow A k i j = ⊥
  · simp [h]
  let := toQuiver A.mpPattern
  obtain ⟨p, hp, hw⟩ := A.exists_path_length_eq_addWeight_eq_mpPow
    (fun x y hxy ↦ ⟨PLift.up ((A.mpPattern_apply_pos_iff x y).mpr hxy)⟩) h
  have hclosed (i : n) (q : Quiver.Path i i) : q.addWeight (fun {i j} _ ↦ A i j) ≤ 0 := by
    cases hlen : q.length with
    | zero =>
      have := A.addWeight_le_mpPow q
      simpa [hlen] using this
    | succ l => exact (A.addWeight_le_mpPow q).trans (by simpa [hlen] using hA l i)
  obtain ⟨q, hq, hqn, hpq⟩ := p.exists_pos_length_le_card_addWeight_ge
    (fun {i j} _ ↦ A i j) hclosed (by simpa [hp] using hk)
  exact hw ▸ hpq.trans ((A.addWeight_le_mpPow q).trans
    (A.mpPow_le_kleenePlus_of_le_card hq hqn i j))

/-- The Kleene plus bounds the weight of every positive-length walk, when closed walks have
nonpositive weight. -/
theorem walkWeight_le_kleenePlus (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) {k : ℕ} (hk : 0 < k)
    (w : Fin (k + 1) → n) :
    A.walkWeight w ≤ kleenePlus A (w 0) (w (Fin.last k)) := by
  apply le_trans _ (A.mpPow_le_kleenePlus hA hk _ _)
  rw [mpPow_apply]
  exact le_sup (by simp)

/-- The Kleene plus is the least entrywise upper bound of all positive powers when every
closed walk has nonpositive weight. -/
theorem kleenePlus_le_iff (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (B : Matrix n n (WithBot R)) :
    (∀ i j, kleenePlus A i j ≤ B i j) ↔ ∀ k, 0 < k → ∀ i j, mpPow A k i j ≤ B i j := by
  constructor
  · exact fun h k hk i j ↦ (A.mpPow_le_kleenePlus hA hk i j).trans (h i j)
  · intro h i j
    rw [kleenePlus_apply]
    exact Finset.sup_le fun k hk ↦ h k (mem_Icc.mp hk).1 i j

/-- Every Kleene-plus entry is attained by a positive-length walk of length at most the
number of vertices, including when its weight is `⊥`. No sign condition is needed. -/
theorem exists_walkWeight_eq_kleenePlus (A : Matrix n n (WithBot R))
    (i j : n) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card n ∧ ∃ w : Fin (k + 1) → n,
      w 0 = i ∧ w (Fin.last k) = j ∧ A.walkWeight w = kleenePlus A i j := by
  obtain ⟨k, hk, hkn, heq⟩ := A.exists_mpPow_eq_kleenePlus i j
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let s := univ.filter fun w : Fin (k + 2) → n ↦ w 0 = i ∧ w (Fin.last (k + 1)) = j
  have hs : s.Nonempty := ⟨Fin.cons i (fun _ ↦ j), by simp [s]⟩
  obtain ⟨w, hw, hweight⟩ := s.exists_mem_eq_sup hs A.walkWeight
  exact ⟨k + 1, hk, hkn, w, (mem_filter.mp hw).2.1,
    (mem_filter.mp hw).2.2, by
      rw [← heq, mpPow_apply]
      exact hweight.symm⟩

/-- The Kleene-plus entry is the greatest weight of all positive-length walks between its
indices, provided closed walks have nonpositive weight. -/
theorem isGreatest_walkWeight_kleenePlus (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (i j : n) :
    IsGreatest {x | ∃ k, 0 < k ∧ ∃ w : Fin (k + 1) → n,
      w 0 = i ∧ w (Fin.last k) = j ∧ A.walkWeight w = x} (kleenePlus A i j) := by
  obtain ⟨k, hk, _, w, hw0, hwk, hw⟩ := A.exists_walkWeight_eq_kleenePlus i j
  refine ⟨⟨k, hk, w, hw0, hwk, hw⟩, ?_⟩
  rintro x ⟨l, hl, v, hv0, hvl, rfl⟩
  simpa [hv0, hvl] using A.walkWeight_le_kleenePlus hA hl v

/-- If every closed walk has nonpositive weight, the max-plus square of the Kleene plus is
bounded by the Kleene plus. -/
theorem mpMul_kleenePlus_self_le (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (i j : n) :
    mpMul (kleenePlus A) (kleenePlus A) i j ≤ kleenePlus A i j := by
  rw [mpMul_apply]
  apply Finset.sup_le
  intro l _
  simp only [kleenePlus_apply, WithBot.finset_sup_add, WithBot.add_finset_sup]
  apply Finset.sup_le
  intro k hk
  apply Finset.sup_le
  intro m _
  apply le_trans (le_sup (mem_univ l))
  rw [← mpMul_apply, ← mpPow_add]
  exact A.mpPow_le_kleenePlus hA (by have := (mem_Icc.mp hk).1; omega) i j

/-- If every closed walk has nonpositive weight, the Kleene plus satisfies the triangle
inequality: a positive walk from `l` to `i` followed by one from `i` to `j` is a positive walk
from `l` to `j`. -/
theorem kleenePlus_add_kleenePlus_le (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (l i j : n) :
    kleenePlus A l i + kleenePlus A i j ≤ kleenePlus A l j :=
  (le_sup (f := fun m ↦ kleenePlus A l m + kleenePlus A m j) (mem_univ i)).trans
    ((mpMul_apply _ _ l j).symm.trans_le (A.mpMul_kleenePlus_self_le hA l j))

/-- When every closed walk has nonpositive weight, the Kleene plus satisfies the positive-walk
recursion: a positive walk is either one arrow or an arrow followed by a positive walk. -/
theorem mpMul_kleenePlus_sup_self (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (i j : n) :
    mpMul A (kleenePlus A) i j ⊔ A i j = kleenePlus A i j := by
  apply le_antisymm
  · exact sup_le ((mpMul_mono (fun i j ↦ A.self_le_kleenePlus i j)
      (fun _ _ ↦ le_rfl) i j).trans (A.mpMul_kleenePlus_self_le hA i j))
      (A.self_le_kleenePlus i j)
  · rw [kleenePlus_apply]
    apply Finset.sup_le
    intro k hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hk).1)
    cases l with
    | zero => simp
    | succ l =>
      apply le_trans _ le_sup_left
      rw [mpPow_succ']
      exact mpMul_mono (fun _ _ ↦ le_rfl)
        (fun i j ↦ A.mpPow_le_kleenePlus hA (Nat.succ_pos l) i j) i j

/-- If every closed walk has nonpositive weight, an arc `u → v` followed by a positive walk from
`v` to `r` weighs at most the Kleene-plus entry from `u` to `r`. -/
theorem apply_add_kleenePlus_le (A : Matrix n n (WithBot R))
    (hA : ∀ k i, mpPow A (k + 1) i i ≤ 0) (u v r : n) :
    A u v + kleenePlus A v r ≤ kleenePlus A u r :=
  (le_sup (f := fun m ↦ A u m + kleenePlus A m r) (mem_univ v)).trans
    ((mpMul_apply _ _ u r).symm.trans_le
      (le_sup_left.trans_eq (A.mpMul_kleenePlus_sup_self hA u r)))

end Matrix
