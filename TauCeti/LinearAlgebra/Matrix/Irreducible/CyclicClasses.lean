/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period

import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Order.Filter.Finite
import TauCeti.Combinatorics.Quiver.CyclicLabeling

/-!
# Cyclic classes of an irreducible matrix and the blocks of `A ^ d`

A cyclic labelling of a square matrix `A` by `ZMod m` is a map `c : n → ZMod m` with
`c k = c j + 1` whenever `0 < A j k`. For an irreducible `A` with period `d = A.period i`, there is
a surjective cyclic labelling by `ZMod d`, unique up to a constant translation; its fibres are the
cyclic classes of `A`. A cyclic labelling by `ZMod m` exists exactly when `m` divides `d`. The
power `A ^ d` vanishes between different classes, and its restriction to each class is primitive.

The labelling comes from `Quiver.IsStronglyConnected.existsUnique_cyclicLabeling_iff_dvd_length`
applied to the quiver `Matrix.toQuiver A` of positive entries, whose closed paths at `i` have
lengths divisible by `d`.

## Main statements

* `Matrix.eq_add_of_pow_apply_pos`: for a nonnegative matrix, a cyclic labelling increases by `k`
  along every positive entry of `A ^ k`.
* `Matrix.dvd_period_of_forall_eq_add_one`: for a nonnegative matrix, a cyclic labelling by
  `ZMod m` forces `m ∣ A.period i`.
* `Matrix.exists_cyclicClasses`: an irreducible matrix has a surjective cyclic labelling by
  `ZMod (A.period i)`, and every other one is a translate of it.
* `Matrix.dvd_period_iff_exists_forall_eq_add_one`: for an irreducible matrix, a cyclic labelling
  by `ZMod m` exists if and only if `m ∣ A.period i`.
* `Matrix.pow_apply_eq_zero_of_forall_eq_add_one_of_ne`: for a nonnegative matrix and a cyclic
  labelling `c` by `ZMod d`, `(A ^ d) j k = 0` whenever `c j ≠ c k`.
* `Matrix.eventually_pos_pow_period_mul_apply`: for an irreducible matrix, two indices with the
  same label are joined by walks of every large length divisible by the period.
* `Matrix.pow_period_block`: for an irreducible matrix of period `d` and a cyclic labelling by
  `ZMod d`, the power `A ^ d` vanishes between different classes and is primitive on each class.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), proof of
  Theorem 2.2.1 (iii), p. 31.
* M. Boyle, *Notes on the Perron–Frobenius theory of nonnegative matrices*, the paragraph after
  Definition 3.2 (p. 3) and Proposition 3.5 (p. 4).
-/

public section

open Filter

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

section Nonneg

variable [Semiring R] [PartialOrder R] [IsOrderedRing R] {A : Matrix n n R}

/-- For an entrywise nonnegative matrix, a labelling that increases by one along every positive
entry increases by `k` along every positive entry of `A ^ k`. -/
theorem eq_add_of_pow_apply_pos {S : Type*} [AddMonoidWithOne S] (hA : ∀ i j, 0 ≤ A i j)
    {c : n → S} (hc : ∀ j k, 0 < A j k → c k = c j + 1) {k : ℕ} {j l : n}
    (h : 0 < (A ^ k) j l) : c l = c j + k := by
  induction k generalizing l with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hjl
    · subst hjl
      rw [Nat.cast_zero, add_zero]
    · exact (lt_irrefl 0 h).elim
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    rw [hc m l ((hA m l).lt_of_ne' (right_ne_zero_of_mul hm)),
      ih ((pow_apply_nonneg hA k j m).lt_of_ne' (left_ne_zero_of_mul hm)), Nat.cast_succ, add_assoc]

/-- For an entrywise nonnegative matrix, if some labelling by `ZMod m` increases by one along
every positive entry, then `m` divides the period of every index. -/
theorem dvd_period_of_forall_eq_add_one (hA : ∀ i j, 0 ≤ A i j) {m : ℕ} {c : n → ZMod m}
    (hc : ∀ j k, 0 < A j k → c k = c j + 1) (i : n) : m ∣ A.period i :=
  dvd_period_iff_forall_mem_returnLengths.mpr fun k hk ↦ (ZMod.natCast_eq_zero_iff k m).mp <|
    left_eq_add.mp (eq_add_of_pow_apply_pos hA hc (mem_returnLengths.mp hk).2)

/-- For an entrywise nonnegative matrix and a labelling `c` by `ZMod d` that increases by one
along every positive entry, the power `A ^ d` vanishes between indices with different labels. -/
theorem pow_apply_eq_zero_of_forall_eq_add_one_of_ne (hA : ∀ i j, 0 ≤ A i j) {d : ℕ}
    {c : n → ZMod d} (hc : ∀ j k, 0 < A j k → c k = c j + 1) {j k : n} (h : c j ≠ c k) :
    (A ^ d) j k = 0 := by
  by_contra hne
  rw [eq_add_of_pow_apply_pos hA hc ((pow_apply_nonneg hA d j k).lt_of_ne' hne),
    ZMod.natCast_self, add_zero] at h
  exact h rfl

end Nonneg

section Irreducible

variable [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix n n R}

/-- **Cyclic classes.** An irreducible matrix has a surjective labelling by
`ZMod (A.period i)` that increases by one along every positive entry, and every other such
labelling is a translate of it. -/
theorem exists_cyclicClasses (hA : A.IsIrreducible) (i : n) :
    ∃ c : n → ZMod (A.period i), Function.Surjective c ∧
      (∀ j k, 0 < A j k → c k = c j + 1) ∧
      ∀ c' : n → ZMod (A.period i), (∀ j k, 0 < A j k → c' k = c' j + 1) →
        ∃ a : ZMod (A.period i), ∀ j, c' j = c j + a := by
  let := toQuiver A
  have hdvd (p : Quiver.Path i i) : A.period i ∣ p.length :=
    period_dvd_of_pow_apply_pos ((pow_apply_pos_iff_nonempty_path hA.nonneg _ i i).mpr ⟨⟨p, rfl⟩⟩)
  obtain ⟨c, ⟨hc0, hc⟩, huniq⟩ :=
    (hA.connected.isStronglyConnected.existsUnique_cyclicLabeling_iff_dvd_length i _).mpr hdvd
  refine ⟨c, fun x ↦ ?_, fun j k h ↦ hc (PLift.up h), fun c' hc' ↦ ⟨c' i, fun j ↦ ?_⟩⟩
  · -- A closed walk at `i` of positive length is at least as long as the period, and its prefix
    -- of length `x.val` ends at an index with label `x`.
    have : NeZero (A.period i) := NeZero.of_pos (period_mem_Icc hA i).1
    obtain ⟨p, hp⟩ := hA.connected i i
    obtain ⟨v, p₁, -, -, hp₁⟩ :=
      p.exists_eq_comp_of_le_length ((ZMod.val_lt x).le.trans (Nat.le_of_dvd hp (hdvd p)))
    refine ⟨v, ?_⟩
    rw [p₁.eq_add_length_of_forall_arrow hc, hc0, zero_add, hp₁, ZMod.natCast_zmod_val]
  · -- `c' - c' i` vanishes at `i` and increases by one along every arrow, so it equals `c`.
    refine eq_add_of_sub_eq (congrFun (huniq (fun j ↦ c' j - c' i) ⟨sub_self _, ?_⟩) j)
    intro j k e
    simp only [hc' j k e.down, add_sub_right_comm]

/-- **The period through cyclic labellings.** For an irreducible matrix, a labelling by `ZMod m`
that increases by one along every positive entry exists if and only if `m` divides the period. -/
theorem dvd_period_iff_exists_forall_eq_add_one (hA : A.IsIrreducible) (i : n) (m : ℕ) :
    m ∣ A.period i ↔ ∃ c : n → ZMod m, ∀ j k, 0 < A j k → c k = c j + 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ dvd_period_of_forall_eq_add_one hA.nonneg hc i⟩
  obtain ⟨c, -, hc, -⟩ := exists_cyclicClasses hA i
  exact ⟨fun j ↦ ZMod.castHom h (ZMod m) (c j), fun j k hjk ↦ by
    simp only [hc j k hjk, map_add, map_one]⟩

/-- For an irreducible matrix and a labelling `c` by `ZMod (A.period i)` that increases by one
along every positive entry, two indices with the same label are joined by walks of every
sufficiently large length divisible by the period. -/
theorem eventually_pos_pow_period_mul_apply (hA : A.IsIrreducible) {i : n}
    {c : n → ZMod (A.period i)} (hc : ∀ j k, 0 < A j k → c k = c j + 1) {j l : n}
    (hjl : c j = c l) : ∀ᶠ m in atTop, 0 < (A ^ (A.period i * m)) j l := by
  obtain ⟨a, -, ha⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA j i
  obtain ⟨b, -, hb⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i l
  -- The walk `j → i → l` does not change the label, so the period divides its length.
  obtain ⟨q, hq⟩ : A.period i ∣ a + b := (ZMod.natCast_eq_zero_iff _ _).mp <| left_eq_add.mp <|
    hjl.trans (eq_add_of_pow_apply_pos hA.nonneg hc (pow_add_apply_pos hA.nonneg ha hb))
  filter_upwards [(tendsto_sub_atTop_nat q).eventually
    (eventually_pos_pow_period_mul_apply_self hA.nonneg i), eventually_ge_atTop q] with m hm hqm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hqm
  rw [Nat.add_sub_cancel_left] at hm
  rw [mul_add, ← hq, add_right_comm]
  exact pow_add_apply_pos hA.nonneg (pow_add_apply_pos hA.nonneg ha hm) hb

/-- **The blocks of `A ^ d`.** For an irreducible matrix of period `d` and a labelling `c` by
`ZMod d` that increases by one along every positive entry, the power `A ^ d` vanishes between
different classes of `c`, and its restriction to each class is primitive. -/
theorem pow_period_block (hA : A.IsIrreducible) (i : n) (c : n → ZMod (A.period i))
    (hc : ∀ j k, 0 < A j k → c k = c j + 1) :
    (∀ j k, c j ≠ c k → (A ^ A.period i) j k = 0) ∧
      ∀ a : ZMod (A.period i),
        ((A ^ A.period i).submatrix (Subtype.val : {j // c j = a} → n)
          Subtype.val).IsPrimitive := by
  refine ⟨fun j k ↦ pow_apply_eq_zero_of_forall_eq_add_one_of_ne hA.nonneg hc, fun a ↦
    ⟨fun j k ↦ pow_apply_nonneg hA.nonneg _ _ _, ?_⟩⟩
  have hev : ∀ᶠ m in atTop, ∀ j k : {j // c j = a}, 0 < (A ^ (A.period i * m)) j k :=
    eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦
      eventually_pos_pow_period_mul_apply hA hc (j.property.trans k.property.symm)
  obtain ⟨m, hm, hm0⟩ := (hev.and (eventually_gt_atTop 0)).exists
  refine ⟨m, hm0, fun j k ↦ ?_⟩
  -- No positive entry of `A ^ d` leaves the class `a`.
  rw [← submatrix_val_pow_of_forall (M := A ^ A.period i) (p := (c · = a)) (fun j k hj hk ↦
    pow_apply_eq_zero_of_forall_eq_add_one_of_ne hA.nonneg hc fun h ↦ hk (h.symm.trans hj)),
    ← pow_mul]
  exact hm j k

end Irreducible

end Matrix
