/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Heights and level chords of Dyck words

The height of a Dyck word after `k` letters is the number of letters `U` minus the number of letters
`D` among them. Heights of Dyck words and of their prefixes are the functions `h : ℕ → ℕ` which
start at `0` and have steps `1` and `-1` (`TauCeti.IsDyckHeight`).

A *level chord* of `h` is a pair `i ≤ j` with `h i = h j` such that `h` does not go below this value
between `i` and `j`: the horizontal segment from `(i, h i)` to `(j, h j)` lies under the graph of
`h`. If `h` goes up after `i` and comes back to its height for the first time at `j`, this is the
chord which joins a letter `U` to its matching letter `D`. We show that a Dyck word is determined by
its chords, and more precisely that the sets of chords of two different Dyck words of the same
semilength are not contained in each other.

## Main definitions

* `TauCeti.IsDyckHeight h d`: `h` is the height function of a prefix of a Dyck word of length `d`.
* `TauCeti.IsLevelChord h i j`: the pair `(i, j)` is a level chord of `h`.
* `DyckWord.height p`: the height function of a Dyck word.

## Main results

* `TauCeti.IsDyckHeight.exists_isLevelChord_of_down`: in a prefix of a Dyck word, every step down is
  matched by a step up.
* `DyckWord.getElem_eq_U_iff` and `DyckWord.getElem_eq_D_iff`: the letters `U` are the steps up, and
  the letters `D` are the steps down.
* `DyckWord.exists_height_eq_iff`: the height functions of Dyck words.
* `DyckWord.eq_of_isLevelChord_imp`: a Dyck word whose chords are chords of `p` is equal to `p`.
-/

public section

namespace TauCeti

/-- The function `h` starts at `0` and has steps `1` and `-1` up to the place `d`. Since its values
are natural numbers, `h 0, …, h d` are the heights of a prefix of a Dyck word. -/
structure IsDyckHeight (h : ℕ → ℕ) (d : ℕ) : Prop where
  /-- The walk starts at height `0`. -/
  zero : h 0 = 0
  /-- Every step goes up by one or down by one. -/
  step : ∀ k < d, h (k + 1) = h k + 1 ∨ h k = h (k + 1) + 1

/-- A *level chord* of `h`: two places `i ≤ j` of the same height such that `h` does not go below
this height between them. -/
structure IsLevelChord (h : ℕ → ℕ) (i j : ℕ) : Prop where
  /-- The chord goes from left to right. -/
  le : i ≤ j
  /-- The end points have the same height. -/
  eq : h i = h j
  /-- The chord lies under the graph. -/
  le_apply : ∀ l ∈ Set.Icc i j, h i ≤ h l

variable {h : ℕ → ℕ} {d i j k : ℕ}

namespace IsLevelChord

/-- Every place is joined to itself by a chord. -/
@[refl, simp]
protected theorem refl (h : ℕ → ℕ) (i : ℕ) : IsLevelChord h i i :=
  ⟨le_rfl, rfl, fun l hl ↦ by rw [le_antisymm hl.1 hl.2]⟩

/-- Whether `(i, j)` is a chord of `h` only depends on the values of `h` between `i` and `j`. -/
protected theorem congr {h' : ℕ → ℕ} (hij : IsLevelChord h i j)
    (hh : ∀ k ∈ Set.Icc i j, h k = h' k) : IsLevelChord h' i j := by
  have hi := hh i ⟨le_rfl, hij.le⟩
  have hj := hh j ⟨hij.le, le_rfl⟩
  exact ⟨hij.le, hi.symm.trans (hij.eq.trans hj), fun l hl ↦ hi ▸ hh l hl ▸ hij.le_apply l hl⟩

/-- Chords with a common end point compose. -/
protected theorem trans (hij : IsLevelChord h i j) (hjk : IsLevelChord h j k) :
    IsLevelChord h i k :=
  ⟨hij.le.trans hjk.le, hij.eq.trans hjk.eq, fun l hl ↦ (le_total l j).elim
    (fun hlj ↦ hij.le_apply l ⟨hl.1, hlj⟩) fun hjl ↦ hij.eq.trans_le (hjk.le_apply l ⟨hjl, hl.2⟩)⟩

/-- Of two chords with the same right end point, the difference is a chord. -/
theorem of_trans_right (hik : IsLevelChord h i k) (hjk : IsLevelChord h j k) (hij : i ≤ j) :
    IsLevelChord h i j :=
  ⟨hij, hik.eq.trans hjk.eq.symm, fun l hl ↦ hik.le_apply l ⟨hl.1, hl.2.trans hjk.le⟩⟩

/-- Of two chords with the same left end point, the difference is a chord. -/
theorem of_trans_left (hij : IsLevelChord h i j) (hik : IsLevelChord h i k) (hjk : j ≤ k) :
    IsLevelChord h j k :=
  ⟨hjk, hij.eq.symm.trans hik.eq, fun l hl ↦
    hij.eq.symm.trans_le (hik.le_apply l ⟨hij.le.trans hl.1, hl.2⟩)⟩

/-- No chord other than the trivial one ends with a step up. -/
theorem eq_of_up (hij : IsLevelChord h i (d + 1)) (hd : h (d + 1) = h d + 1) : i = d + 1 := by
  by_contra hi
  have := hij.le
  have := hij.eq
  have := hij.le_apply d ⟨by omega, by omega⟩
  omega

end IsLevelChord

namespace IsDyckHeight

/-- A prefix of a prefix of a Dyck word is a prefix of a Dyck word. -/
theorem mono (hh : IsDyckHeight h d) (hk : k ≤ d) : IsDyckHeight h k :=
  ⟨hh.zero, fun l hl ↦ hh.step l (hl.trans_le hk)⟩

/-- After `k` steps the height in a prefix of a Dyck word is at most `k`, and it has the same
parity. -/
theorem exists_two_mul_add_eq (hh : IsDyckHeight h d) (hk : k ≤ d) : ∃ v, 2 * v + h k = k := by
  induction k with
  | zero => exact ⟨0, by simp [hh.zero]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih (by omega)
    obtain h | h := hh.step k hk
    · exact ⟨v, by omega⟩
    · exact ⟨v + 1, by omega⟩

/-- In a prefix of a Dyck word, the ends of a chord are an even distance apart. -/
theorem even_sub (hh : IsDyckHeight h d) (hij : IsLevelChord h i j) (hj : j ≤ d) :
    Even (j - i) := by
  obtain ⟨v, hv⟩ := hh.exists_two_mul_add_eq hj
  obtain ⟨w, hw⟩ := hh.exists_two_mul_add_eq (hij.le.trans hj)
  have := hij.eq
  have := hij.le
  exact ⟨v - w, by omega⟩

/-- **The step up matching a step down.** Let `h 0, …, h d` be the heights of a prefix of a Dyck
word. If the step from `d` to `d + 1` goes down, there is a step from `i` to `i + 1` which goes up,
such that `(i, d + 1)` and `(i + 1, d)` are chords. -/
theorem exists_isLevelChord_of_down (hh : IsDyckHeight h d) (hd : h d = h (d + 1) + 1) :
    ∃ i < d, IsLevelChord h i (d + 1) ∧ IsLevelChord h (i + 1) d := by
  -- The last place before `d` whose height is at most that of `d + 1`.
  obtain ⟨i, hid, hi, hlt⟩ : ∃ i ≤ d, h i ≤ h (d + 1) ∧ ∀ l, i < l → l ≤ d → h (d + 1) < h l :=
    ⟨Nat.findGreatest (fun l ↦ h l ≤ h (d + 1)) d, Nat.findGreatest_le d,
      Nat.findGreatest_spec (P := fun l ↦ h l ≤ h (d + 1)) (Nat.zero_le d) (by simp [hh.zero]),
      fun l hl hld ↦ not_le.1 (Nat.findGreatest_is_greatest (P := fun l ↦ h l ≤ h (d + 1)) hl hld)⟩
  have hid : i < d := hid.lt_of_ne (by rintro rfl; omega)
  have := hlt (i + 1) i.lt_succ_self hid
  have := hh.step i hid
  refine ⟨i, hid, ⟨by omega, by omega, fun l hl ↦ ?_⟩, ⟨hid, by omega, fun l hl ↦ ?_⟩⟩
  · obtain rfl | hl' := hl.1.eq_or_lt
    · exact le_rfl
    · obtain rfl | hld := hl.2.eq_or_lt
      · exact hi
      · exact hi.trans (hlt l hl' (Nat.lt_succ_iff.1 hld)).le
  · have := hlt l (Nat.lt_of_succ_le hl.1) hl.2
    omega

/-- **The chord after a step up.** Let `h 0, …, h d` be the heights of a prefix of a Dyck word. If
the step from `i` to `i + 1` goes up, and `h d` is at most `h i`, then the walk comes back to the
height of `i`: there is a chord from `i` to a place `j > i`. -/
theorem exists_isLevelChord_of_up (hh : IsDyckHeight h d) (hi : i < d) (hd : h d ≤ h i)
    (hup : h (i + 1) = h i + 1) : ∃ j, i < j ∧ j ≤ d ∧ IsLevelChord h i j := by
  -- The first place after `i` whose height is at most that of `i`.
  have hex : ∃ j, i < j ∧ h j ≤ h i := ⟨d, hi, hd⟩
  classical
  obtain ⟨j, hjd, hij, hj, hlt⟩ : ∃ j ≤ d, i < j ∧ h j ≤ h i ∧ ∀ l, i < l → l < j → h i < h l :=
    ⟨Nat.find hex, Nat.find_min' hex ⟨hi, hd⟩, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun l hl hlj ↦ not_le.1 fun hle ↦ Nat.find_min hex hlj ⟨hl, hle⟩⟩
  have hji : h j = h i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hij)
    have := hh.step j hjd
    obtain rfl | hij := (Nat.lt_succ_iff.1 hij).eq_or_lt
    · omega
    · have := hlt j hij j.lt_succ_self
      omega
  refine ⟨j, hij, hjd, hij.le, hji.symm, fun l hl ↦ ?_⟩
  obtain rfl | hl' := hl.1.eq_or_lt
  · exact le_rfl
  · obtain rfl | hlj := hl.2.eq_or_lt
    · exact hji.ge
    · exact (hlt l hl' hlj).le

end IsDyckHeight

end TauCeti

namespace DyckWord

open DyckStep List TauCeti

variable {p q : DyckWord} {n k : ℕ}

/-- The height of a Dyck word after `k` letters: the number of letters `U` minus the number of
letters `D` among the first `k` letters. After the end of the word it is `0`. -/
def height (p : DyckWord) (k : ℕ) : ℕ :=
  (p.toList.take k).count U - (p.toList.take k).count D

/-- The height is the truncated difference of the numbers of letters. By
`DyckWord.natCast_height` it is the difference in `ℤ`. -/
theorem height_def (p : DyckWord) (k : ℕ) :
    p.height k = (p.toList.take k).count U - (p.toList.take k).count D :=
  (rfl)

/-- The height as an integer is the difference of the numbers of letters. -/
theorem natCast_height (p : DyckWord) (k : ℕ) :
    (p.height k : ℤ) = (p.toList.take k).count U - (p.toList.take k).count D :=
  Nat.cast_sub (p.count_D_le_count_U k)

/-- The height is `0` at the end of a Dyck word, and after it. -/
theorem height_eq_zero (hk : 2 * p.semilength ≤ k) : p.height k = 0 := by
  rw [height_def, take_of_length_le (p.two_mul_semilength_eq_length ▸ hk), p.count_U_eq_count_D,
    Nat.sub_self]

/-- The height is `0` at the beginning of a Dyck word. -/
@[simp]
theorem height_zero (p : DyckWord) : p.height 0 = 0 := by
  simp [height_def]

/-- The height is `0` at the end of a Dyck word. The length of the word is the simp normal form of
`2 * p.semilength`, so that `simp` also proves `p.height (2 * p.semilength) = 0`. -/
@[simp]
theorem height_length (p : DyckWord) : p.height p.toList.length = 0 :=
  height_eq_zero p.two_mul_semilength_eq_length.le

/-- The height of the empty Dyck word is `0`. -/
@[simp]
theorem zero_height (k : ℕ) : (0 : DyckWord).height k = 0 :=
  height_eq_zero (by simp)

/-- The letter of a Dyck word at the place `k` is `U` exactly when the height goes up by one. -/
theorem getElem_eq_U_iff (hk : k < p.toList.length) :
    p.toList[k] = U ↔ p.height (k + 1) = p.height k + 1 := by
  zify
  rw [natCast_height, natCast_height, take_succ_eq_append_getElem hk]
  cases p.toList[k] <;> simp <;> omega

/-- The letter of a Dyck word at the place `k` is `D` exactly when the height goes down by one. -/
theorem getElem_eq_D_iff (hk : k < p.toList.length) :
    p.toList[k] = D ↔ p.height k = p.height (k + 1) + 1 := by
  zify
  rw [natCast_height, natCast_height, take_succ_eq_append_getElem hk]
  cases p.toList[k] <;> simp <;> omega

/-- **The height functions of Dyck words** of semilength `n` are the walks with steps `1` and `-1`
from `0` to `0` in `2 * n` steps which stay nonnegative. -/
theorem exists_height_eq_iff {h : ℕ → ℕ} :
    (∃ p : DyckWord, p.semilength = n ∧ ∀ k ≤ 2 * n, p.height k = h k) ↔
      IsDyckHeight h (2 * n) ∧ h (2 * n) = 0 := by
  have key := exists_count_sub_count_eq_iff (n := n) (S := fun k ↦ (h k : ℤ))
  simp only [← natCast_height, Nat.cast_inj] at key
  rw [key]
  refine ⟨fun ⟨h0, hstep, _, hend⟩ ↦ ⟨⟨mod_cast h0, fun k hk ↦ ?_⟩, mod_cast hend⟩,
    fun ⟨⟨h0, hstep⟩, hend⟩ ↦ ⟨mod_cast h0, fun k hk ↦ ?_, fun k _ ↦ Int.natCast_nonneg _,
      mod_cast hend⟩⟩
  · have := eq_or_eq_neg_of_abs_eq (hstep k hk)
    omega
  · obtain h | h := hstep k hk <;> simp [h]

/-- The height function of a Dyck word starts at `0` and has steps `1` and `-1`. -/
theorem isDyckHeight_height (p : DyckWord) : IsDyckHeight p.height (2 * p.semilength) :=
  (exists_height_eq_iff.1 ⟨p, rfl, fun _ _ ↦ rfl⟩).1

/-- A Dyck word is determined by its semilength and its heights. -/
theorem eq_of_height_eq (hp : p.semilength = n) (hq : q.semilength = n)
    (h : ∀ k ≤ 2 * n, p.height k = q.height k) : p = q := by
  have hlen : p.toList.length = q.toList.length := by
    rw [← two_mul_semilength_eq_length, ← two_mul_semilength_eq_length, hp, hq]
  refine DyckWord.ext (List.ext_getElem hlen fun k hk hk' ↦ ?_)
  have h₁ := h k (by rw [← hp, two_mul_semilength_eq_length]; omega)
  have h₂ := h (k + 1) (by rw [← hp, two_mul_semilength_eq_length]; omega)
  obtain hU | hD := dichotomy p.toList[k]
  · rw [hU, eq_comm, getElem_eq_U_iff, ← h₁, ← h₂, ← getElem_eq_U_iff hk, hU]
  · rw [hD, eq_comm, getElem_eq_D_iff, ← h₁, ← h₂, ← getElem_eq_D_iff hk, hD]

/-- **A Dyck word is determined by its chords.** If every level chord of `q` is a level chord of
`p`, for two Dyck words of the same semilength, then `p = q`. -/
theorem eq_of_isLevelChord_imp (hp : p.semilength = n) (hq : q.semilength = n)
    (h : ∀ i j, j ≤ 2 * n → IsLevelChord q.height i j → IsLevelChord p.height i j) : p = q := by
  have hp' := hp ▸ p.isDyckHeight_height
  have hq' := hq ▸ q.isDyckHeight_height
  refine eq_of_height_eq hp hq fun k hk ↦ ?_
  induction k with
  | zero => rw [hp'.zero, hq'.zero]
  | succ k ih =>
    have ih := ih (by omega)
    have hpk := hp'.step k hk
    obtain hqk | hqk := hq'.step k hk
    · -- The step up of `q` begins a chord of `q`, hence one of `p`.
      obtain ⟨j, hkj, hj, hc⟩ :=
        hq'.exists_isLevelChord_of_up hk (by rw [← hq]; simp) hqk
      have := (h k j hj hc).le_apply (k + 1) ⟨k.le_succ, hkj⟩
      omega
    · -- The step down of `q` ends a chord of `q`, hence one of `p`.
      obtain ⟨i, hi, hc, -⟩ := (hq'.mono (Nat.le_of_succ_le hk)).exists_isLevelChord_of_down hqk
      have hc := h i (k + 1) hk hc
      have := hc.eq.symm.trans_le (hc.le_apply k ⟨hi.le, k.le_succ⟩)
      omega

end DyckWord
