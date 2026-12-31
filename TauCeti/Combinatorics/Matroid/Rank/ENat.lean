/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# The rank function and its natural-number truncation

This file bounds the natural number `(M.eRk X).toNat`, which serves as the rank of `X` in
rank-generating invariants of finite matroids such as the Tutte polynomial, and characterises the
independent and the spanning sets through it. It also records that a matroid of nonzero rank has a
nonempty ground set, and describes the loopless matroids of rank zero.

## Main declarations

* `Matroid.ground_nonempty_of_eRank_ne_zero`: a matroid of nonzero rank has a nonempty ground set.
* `Matroid.toNat_eRk_le_card`: the rank of a finite set is at most its cardinality.
* `Matroid.toNat_eRk_mono`: in a matroid of finite rank, the rank read as a natural number is
  monotone.
* `Matroid.toNat_eRk_le_toNat_eRank`: in a matroid of finite rank, the rank of a set is at most
  the rank of the matroid.
* `Matroid.toNat_eRk_le_toNat_eRk_add_card_sdiff`: adding the elements of a finite set `B` outside
  a finite set `A` raises the rank by at most their number, `r(B) ≤ r(A) + |B \ A|`.
* `Matroid.toNat_eRk_dual_add_toNat_eRank`: the rank in the dual of a finite subset `X` of the
  ground set satisfies `r✶(X) + r(E) = r(E \ X) + |X|`, in natural numbers.
* `Matroid.indep_iff_toNat_eRk_eq_card`: a finite set is independent exactly when its rank is its
  cardinality.
* `Matroid.spanning_iff_toNat_eRk_eq_toNat_eRank`: in a matroid of finite rank, a subset of the
  ground set is spanning exactly when its rank is the rank of the matroid.
* `Matroid.toNat_eRank_pos_iff`, `Matroid.le_toNat_eRank_iff`, `Matroid.toNat_eRank_le_iff`: in a
  matroid of finite rank, comparisons of the rank with a natural number hold in `ℕ∞` exactly when
  they hold for the rank read as a natural number.
* `Matroid.eRank_eq_zero_iff_eq_emptyOn`: a loopless matroid has rank zero exactly when its ground
  set is empty.
-/

public section

namespace Matroid

variable {α : Type*} (M : Matroid α)

/-- A matroid of nonzero rank has a nonempty ground set. -/
lemma ground_nonempty_of_eRank_ne_zero (h : M.eRank ≠ 0) : M.E.Nonempty :=
  Set.ne_empty_iff_nonempty.1 fun hE ↦ h (by simp [ground_eq_empty_iff.1 hE])

/-- The rank of a finite set is at most its cardinality. -/
lemma toNat_eRk_le_card (A : Finset α) : (M.eRk A).toNat ≤ A.card := by
  have h := M.eRk_le_encard A
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  simpa using ENat.toNat_le_toNat h (ENat.natCast_ne_top _)

/-- In a matroid of finite rank, a subset has at most the rank of the larger set, as natural
numbers. -/
lemma toNat_eRk_mono [M.RankFinite] {X Y : Set α} (h : X ⊆ Y) :
    (M.eRk X).toNat ≤ (M.eRk Y).toNat :=
  ENat.toNat_le_toNat (M.eRk_mono h) (eRk_ne_top_iff.2 (M.isRkFinite_set Y))

/-- In a matroid of finite rank, the rank of a set is at most the rank of the matroid. -/
lemma toNat_eRk_le_toNat_eRank [M.RankFinite] (X : Set α) : (M.eRk X).toNat ≤ M.eRank.toNat :=
  ENat.toNat_le_toNat (M.eRk_le_eRank X) (M.eRank_ne_top_iff.2 inferInstance)

/-- The rank of a finite set `B` is at most the rank of a finite set `A` plus the number of
elements of `B` outside `A`, that is, `r(B) ≤ r(A) + |B \ A|`. -/
lemma toNat_eRk_le_toNat_eRk_add_card_sdiff [DecidableEq α] (A B : Finset α) :
    (M.eRk B).toNat ≤ (M.eRk A).toNat + (B \ A).card := by
  have h : M.eRk B ≤ M.eRk A + (B \ A).card := by
    calc M.eRk B ≤ M.eRk (A ∪ (B \ A : Finset α)) := M.eRk_mono (by simp)
      _ ≤ _ := by
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact M.eRk_union_le_eRk_add_encard _ _
  have hA : M.eRk A ≠ ⊤ := ((M.eRk_le_encard A).trans_lt A.finite_toSet.encard_lt_top).ne
  rw [← ENat.toNat_natCast (B \ A).card, ← ENat.toNat_add hA (ENat.natCast_ne_top _)]
  exact ENat.toNat_le_toNat h (by simp [hA])

/-- In a matroid of finite rank, the rank in the dual `M✶` of a finite subset `X` of the ground
set satisfies `r✶(X) + r(E) = r(E \ X) + |X|`, in natural numbers. -/
lemma toNat_eRk_dual_add_toNat_eRank [M.RankFinite] {X : Set α} (hX : X.Finite)
    (hXE : X ⊆ M.E := by aesop_mat) :
    (M✶.eRk X).toNat + M.eRank.toNat = (M.eRk (M.E \ X)).toNat + X.ncard := by
  have hr : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.2 inferInstance
  have hd : M✶.eRk X ≠ ⊤ := ((M✶.eRk_le_encard X).trans_lt hX.encard_lt_top).ne
  rw [Set.ncard_def, ← ENat.toNat_add hd hr, ← ENat.toNat_add (M.isRkFinite_set _).eRk_lt_top.ne
    hX.encard_lt_top.ne, M.eRk_dual_add_eRank X]

/-- A finite set is independent exactly when its natural-number rank is its cardinality. -/
lemma indep_iff_toNat_eRk_eq_card (A : Finset α) : M.Indep A ↔ (M.eRk A).toNat = A.card := by
  have hA : M.eRk A ≠ ⊤ := ((M.eRk_le_encard A).trans_lt A.finite_toSet.encard_lt_top).ne
  rw [indep_iff_eRk_eq_encard_of_finite A.finite_toSet, Set.encard_coe_eq_coe_finsetCard,
    ← ENat.natCast_toNat hA, Nat.cast_inj, ENat.toNat_natCast]

/-- In a matroid of finite rank, a subset of the ground set is spanning exactly when its
natural-number rank is the rank of the matroid. -/
lemma spanning_iff_toNat_eRk_eq_toNat_eRank [M.RankFinite] {X : Set α}
    (hX : X ⊆ M.E := by aesop_mat) : M.Spanning X ↔ (M.eRk X).toNat = M.eRank.toNat := by
  have hr : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.2 inferInstance
  rw [spanning_iff_eRk_le hX, (M.eRk_le_eRank X).ge_iff_eq]
  refine ⟨congrArg ENat.toNat, fun h ↦ ?_⟩
  rw [← ENat.natCast_toNat (M.isRkFinite_set X).eRk_lt_top.ne, h, ENat.natCast_toNat hr]

/-- In a matroid of finite rank, the rank read as a natural number is positive exactly when the
rank is positive. -/
lemma toNat_eRank_pos_iff [M.RankFinite] : 0 < M.eRank.toNat ↔ 0 < M.eRank := by
  lift M.eRank to ℕ using M.eRank_ne_top_iff.2 inferInstance with r
  simp

/-- In a matroid of finite rank, a natural number is at most the rank read as a natural number
exactly when it is at most the rank. -/
lemma le_toNat_eRank_iff [M.RankFinite] {n : ℕ} : n ≤ M.eRank.toNat ↔ (n : ℕ∞) ≤ M.eRank := by
  lift M.eRank to ℕ using M.eRank_ne_top_iff.2 inferInstance with r
  simp

/-- In a matroid of finite rank, the rank read as a natural number is at most a natural number
exactly when the rank is. -/
lemma toNat_eRank_le_iff [M.RankFinite] {n : ℕ} : M.eRank.toNat ≤ n ↔ M.eRank ≤ n := by
  lift M.eRank to ℕ using M.eRank_ne_top_iff.2 inferInstance with r
  simp

variable {M} in
/-- A loopless matroid has rank zero exactly when it is the matroid on the empty ground set. -/
lemma eRank_eq_zero_iff_eq_emptyOn [M.Loopless] : M.eRank = 0 ↔ M = emptyOn α := by
  rw [eRank_eq_zero_iff, eq_loopyOn_iff_loops, loops_eq_empty, and_iff_left rfl, eq_comm,
    ground_eq_empty_iff]

/-- A loopless matroid of finite rank with a nonempty ground set has positive rank. -/
lemma toNat_eRank_pos_of_ground_nonempty [M.RankFinite] [M.Loopless] (hE : M.E.Nonempty) :
    0 < M.eRank.toNat := by
  refine (toNat_eRank_pos_iff M).2 (pos_iff_ne_zero.2 fun h ↦ ?_)
  rw [eRank_eq_zero_iff_eq_emptyOn.1 h] at hE
  simp at hE

end Matroid
