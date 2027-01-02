/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.Enumerative.DyckWord
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# Heights and level chords of Dyck words

The height of a Dyck word after `k` letters is the number of letters `U` minus the number of letters
`D` among them. The heights `h 0, …, h d` of a prefix of length `d` of a Dyck word start at `0`, and
the first `d` steps of `h : ℕ → ℕ` are `1` or `-1` (`TauCeti.IsDyckHeight h d`). Nothing is said
about `h` after `d`. The height of a whole Dyck word is `0` at its end and stays `0` after it.

A *level chord* of `h` is a pair `i ≤ j` with `h i = h j` such that `h` does not go below this value
between `i` and `j`: the horizontal segment from `(i, h i)` to `(j, h j)` lies under the graph of
`h`. If `h` goes up after `i` and comes back to its height for the first time at `j`, this is the
chord which joins a letter `U` to its matching letter `D`. We show that among the Dyck words of a
given semilength `n`, a word is determined by its chords `(i, j)` with `j ≤ 2 * n`, and more
precisely that the sets of these chords of two different words are not contained in each other.

The distances from the first vertex along a walk in a bipartite graph are such heights. In a forest,
the walk is at the same vertex at both ends of a level chord.

## Main definitions

* `TauCeti.IsDyckHeight h d`: the values `h 0, …, h d` are the heights of a prefix of length `d` of
  a Dyck word.
* `TauCeti.IsLevelChord h i j`: the pair `(i, j)` is a level chord of `h`.
* `DyckWord.height p`: the height function of a Dyck word.

## Main results

* `TauCeti.exists_isLevelChord_of_down` and `TauCeti.exists_isLevelChord_of_up`: a step down is
  matched by an earlier step up if `h` was low enough before, and a step up begins a chord if `h`
  comes back later.
* `SimpleGraph.Colorable.isDyckHeight_dist` and `SimpleGraph.IsAcyclic.eq_of_isLevelChord_dist`: the
  distances along a walk in a bipartite graph, and its level chords in a forest.
* `DyckWord.getElem_eq_U_iff` and `DyckWord.getElem_eq_D_iff`: the letters `U` are the steps up, and
  the letters `D` are the steps down.
* `DyckWord.height_add`, `DyckWord.height_nest_succ` and `DyckWord.height_reverse`: the heights of
  `p + q`, of `p.nest` and of `p.reverse`.
* `DyckWord.exists_height_eq_iff`: the height functions of Dyck words.
* `DyckWord.eq_of_isLevelChord_imp`: a Dyck word of the same semilength as `p` whose chords, up to
  the end of the word, are chords of `p` is equal to `p`.
-/

public section

namespace TauCeti

/-- The function `h` starts at `0`, and its first `d` steps, from `h 0` to `h d`, are `1` or `-1`.
Since its values are natural numbers, `h 0, …, h d` are the heights of a prefix of length `d` of a
Dyck word. The values of `h` after `d` are arbitrary. -/
structure IsDyckHeight (h : ℕ → ℕ) (d : ℕ) : Prop where
  /-- The walk starts at height `0`. -/
  zero : h 0 = 0
  /-- Each of the first `d` steps goes up by one or down by one. -/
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

attribute [grind →] IsLevelChord.le IsLevelChord.eq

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

/-- No chord other than the trivial one ends with a strict rise. -/
theorem eq_of_up (hij : IsLevelChord h i (d + 1)) (hd : h d < h (d + 1)) : i = d + 1 := by
  by_contra hi
  have := hij.le
  have := hij.eq
  have := hij.le_apply d ⟨by omega, by omega⟩
  omega

end IsLevelChord

namespace IsDyckHeight

/-- Only the values of `h` on `0, …, d` matter. -/
protected theorem congr {h' : ℕ → ℕ} (hh : IsDyckHeight h d) (hh' : ∀ k ≤ d, h k = h' k) :
    IsDyckHeight h' d :=
  ⟨hh' 0 d.zero_le ▸ hh.zero, fun k hk ↦ hh' k hk.le ▸ hh' (k + 1) hk ▸ hh.step k hk⟩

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

end IsDyckHeight

/-- If `h` has the same value at `i` and `j`, and its steps between them are `1` and `-1`, then `i`
and `j` are an even distance apart. -/
theorem even_sub_of_forall_step (hij : h i = h j)
    (hstep : ∀ k ∈ Set.Ico i j, h (k + 1) = h k + 1 ∨ h k = h (k + 1) + 1) : Even (j - i) := by
  obtain hji | hle := le_total j i
  · simp [Nat.sub_eq_zero_of_le hji]
  have key : Even (j - i + h i + h j) := by
    clear hij
    induction j, hle using Nat.le_induction with
    | base => simp
    | succ j hle ih =>
      have := hstep j ⟨hle, j.lt_succ_self⟩
      have := ih fun k hk ↦ hstep k ⟨hk.1, hk.2.trans j.lt_succ_self⟩
      grind
  grind

/-- **The step up matching a step down.** Let the step from `d` to `d + 1` go down by one. If `h` is
at most `h (d + 1)` at some place `s ≤ d`, and no step between `s` and `d` goes up by more than one,
there is a step from `i` to `i + 1` with `s ≤ i < d` such that `(i, d + 1)` and `(i + 1, d)` are
chords. In particular this step goes up by one. -/
theorem exists_isLevelChord_of_down {s : ℕ} (hsd : s ≤ d) (hs : h s ≤ h (d + 1))
    (hstep : ∀ k ∈ Set.Ico s d, h (k + 1) ≤ h k + 1) (hd : h d = h (d + 1) + 1) :
    ∃ i ∈ Set.Ico s d, IsLevelChord h i (d + 1) ∧ IsLevelChord h (i + 1) d := by
  -- The last place before `d` whose height is at most that of `d + 1`.
  obtain ⟨i, hsi, hid, hi, hlt⟩ : ∃ i, s ≤ i ∧ i ≤ d ∧ h i ≤ h (d + 1) ∧
      ∀ l, i < l → l ≤ d → h (d + 1) < h l :=
    ⟨Nat.findGreatest (fun l ↦ h l ≤ h (d + 1)) d, Nat.le_findGreatest hsd hs,
      Nat.findGreatest_le d, Nat.findGreatest_spec (P := fun l ↦ h l ≤ h (d + 1)) hsd hs,
      fun l hl hld ↦ not_le.1 (Nat.findGreatest_is_greatest (P := fun l ↦ h l ≤ h (d + 1)) hl hld)⟩
  have hid : i < d := hid.lt_of_ne (by rintro rfl; omega)
  have := hlt (i + 1) i.lt_succ_self hid
  have := hstep i ⟨hsi, hid⟩
  refine ⟨i, ⟨hsi, hid⟩, ⟨by omega, by omega, fun l hl ↦ ?_⟩, ⟨hid, by omega, fun l hl ↦ ?_⟩⟩
  · obtain rfl | hl' := hl.1.eq_or_lt
    · exact le_rfl
    · obtain rfl | hld := hl.2.eq_or_lt
      · exact hi
      · exact hi.trans (hlt l hl' (Nat.lt_succ_iff.1 hld)).le
  · have := hlt l (Nat.lt_of_succ_le hl.1) hl.2
    omega

/-- **The chord after a step up.** Suppose that the step from `i` to `i + 1` does not go down, that
no later step before `d` goes down by more than one, and that `h d` is at most `h i`. Then `h` comes
back to the height of `i`: there is a chord from `i` to a place `j > i`. -/
theorem exists_isLevelChord_of_up (hi : i < d) (hd : h d ≤ h i) (hup : h i ≤ h (i + 1))
    (hstep : ∀ k ∈ Set.Ioo i d, h k ≤ h (k + 1) + 1) :
    ∃ j, i < j ∧ j ≤ d ∧ IsLevelChord h i j := by
  -- The first place after `i` whose height is at most that of `i`.
  have hex : ∃ j, i < j ∧ h j ≤ h i := ⟨d, hi, hd⟩
  classical
  obtain ⟨j, hjd, hij, hj, hlt⟩ : ∃ j ≤ d, i < j ∧ h j ≤ h i ∧ ∀ l, i < l → l < j → h i < h l :=
    ⟨Nat.find hex, Nat.find_min' hex ⟨hi, hd⟩, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun l hl hlj ↦ not_le.1 fun hle ↦ Nat.find_min hex hlj ⟨hl, hle⟩⟩
  have hji : h j = h i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hij)
    obtain rfl | hij := (Nat.lt_succ_iff.1 hij).eq_or_lt
    · omega
    · have := hstep j ⟨hij, hjd⟩
      have := hlt j hij j.lt_succ_self
      omega
  refine ⟨j, hij, hjd, hij.le, hji.symm, fun l hl ↦ ?_⟩
  obtain rfl | hl' := hl.1.eq_or_lt
  · exact le_rfl
  · obtain rfl | hlj := hl.2.eq_or_lt
    · exact hji.ge
    · exact (hlt l hl' hlj).le

end TauCeti

/-! ### Walks in bipartite graphs and forests -/

namespace SimpleGraph

open TauCeti

variable {V : Type*} {G : SimpleGraph V} {v : ℕ → V} {d i j : ℕ}

/-- The distances from the first vertex along a walk of `d` steps in a bipartite graph are the
heights of a prefix of a Dyck word. -/
theorem Colorable.isDyckHeight_dist (hG : G.Colorable 2)
    (hv : ∀ k < d, G.Adj (v k) (v (k + 1))) : IsDyckHeight (fun k ↦ G.dist (v 0) (v k)) d := by
  refine ⟨dist_self, fun k hk ↦ ?_⟩
  have hr : G.Reachable (v 0) (v k) := by
    clear * - hv hk
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hv k (by omega)).reachable
  have := hG.dist_eq_dist_add_one_of_adj_of_reachable (v 0) (hv k hk) hr
  omega

/-- **Level chords of a walk in a forest.** If a walk of `d` steps in a forest comes back to the
same distance from its first vertex without getting closer to it in between, it comes back to the
same vertex. -/
theorem IsAcyclic.eq_of_isLevelChord_dist (hG : G.IsAcyclic) (hv : ∀ k < d, G.Adj (v k) (v (k + 1)))
    (hij : IsLevelChord (fun k ↦ G.dist (v 0) (v k)) i j) (hj : j ≤ d) : v i = v j := by
  have hh := hG.isBipartite.isDyckHeight_dist hv
  induction j using Nat.strong_induction_on generalizing i with | _ j ih =>
  obtain rfl | hlt := hij.le.eq_or_lt
  · rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hlt)
  -- The last step goes closer to the first vertex, and the step to `m + 1` which matches it goes
  -- away from it. Both are steps between `v j` and its only neighbour closer to the first vertex.
  have hd := (hh.step j hj).resolve_left fun hd ↦ hlt.ne (hij.eq_of_up (Nat.lt_of_succ_le hd.ge))
  obtain ⟨m, hm, hm₁, hm₂⟩ := exists_isLevelChord_of_down
    (h := fun k ↦ G.dist (v 0) (v k)) (Nat.le_of_lt_succ hlt) hij.eq.le
    (fun k hk ↦ by have := hh.step k (hk.2.trans hj); omega) hd
  have hmj : v (m + 1) = v j := ih j j.lt_succ_self hm₂ (by omega)
  have hadj : G.Adj (v j) (v m) := hmj ▸ (hv m (hm.2.trans hj)).symm
  have hr : G.Reachable (v 0) (v j) := Reachable.of_dist_ne_zero (by omega)
  have hne : v j ≠ v 0 := fun h ↦ by simp [h] at hd
  have hm' := hm₁.eq
  exact (ih m (by have := hm.2; omega) (hij.of_trans_right hm₁ hm.1) (by have := hm.2; omega)).trans
    ((hG.existsUnique_adj_dist_lt hr hne).unique ⟨hadj, by omega⟩ ⟨hv j hj, by omega⟩)

end SimpleGraph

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

/-- **The heights of a concatenation.** The height of `p + q` is the sum of the height of `p`, which
is `0` after the end of `p`, and the height of `q` shifted by the length of `p`. -/
theorem height_add (p q : DyckWord) (k : ℕ) :
    (p + q).height k = p.height k + q.height (k - p.toList.length) := by
  zify
  simp only [natCast_height, toList_add, take_append, count_append]
  push_cast
  ring

/-- **The heights of a nested word.** Inside the outer pair of letters of `p.nest`, the heights are
those of `p`, shifted by one place and raised by one. -/
theorem height_nest_succ (p : DyckWord) (hk : k ≤ p.toList.length) :
    p.nest.height (k + 1) = p.height k + 1 := by
  zify
  simp only [natCast_height, toList_nest, cons_append, nil_append, take_succ_cons,
    take_append_of_le_length hk, count_cons_self, count_cons_of_ne (show U ≠ D by decide)]
  push_cast
  ring

/-- **The heights of the reversed word.** They are the heights of `p`, read from right to left. -/
@[simp]
theorem height_reverse (p : DyckWord) (k : ℕ) :
    p.reverse.height k = p.height (p.toList.length - k) := by
  have h := p.count_U_eq_count_D
  rw [← take_append_drop (p.toList.length - k) p.toList, count_append, count_append] at h
  rw [height_def, height_def, toList_reverse, count_U_take_reverse_map_swap,
    count_D_take_reverse_map_swap]
  omega

/-- The letter at the place `k` is `U` or `D`, and the height changes by `1` or `-1`. -/
private theorem natCast_height_succ (hk : k < p.toList.length) :
    (p.height (k + 1) : ℤ) = p.height k + if p.toList[k] = U then 1 else -1 := by
  rw [natCast_height, natCast_height, take_succ_eq_append_getElem hk, count_append, count_append]
  cases p.toList[k] <;> grind

/-- The letter of a Dyck word at the place `k` is `U` exactly when the height goes up by one. -/
theorem getElem_eq_U_iff (hk : k < p.toList.length) :
    p.toList[k] = U ↔ p.height (k + 1) = p.height k + 1 := by
  have := natCast_height_succ hk
  split_ifs at this with h
  · exact iff_of_true h (by omega)
  · exact iff_of_false h (by omega)

/-- The letter of a Dyck word at the place `k` is `D` exactly when the height goes down by one. -/
theorem getElem_eq_D_iff (hk : k < p.toList.length) :
    p.toList[k] = D ↔ p.height k = p.height (k + 1) + 1 := by
  have := natCast_height_succ hk
  split_ifs at this with h
  · exact iff_of_false (by simp [h]) (by omega)
  · exact iff_of_true ((dichotomy _).resolve_left h) (by omega)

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

/-- The height function of a Dyck word starts at `0`, and its steps up to the end of the word are
`1` and `-1`. After the end it is constant, by `DyckWord.height_eq_zero`. The length of the word is
the simp normal form of `2 * p.semilength`. -/
@[simp]
theorem isDyckHeight_height (p : DyckWord) : IsDyckHeight p.height p.toList.length :=
  p.two_mul_semilength_eq_length ▸ (exists_height_eq_iff.1 ⟨p, rfl, fun _ _ ↦ rfl⟩).1

/-- A Dyck word is determined by its semilength and its heights. -/
theorem eq_of_height_eq (hp : p.semilength = n) (hq : q.semilength = n)
    (h : ∀ k ≤ 2 * n, p.height k = q.height k) : p = q := by
  have hlen : p.toList.length = q.toList.length := by
    rw [← two_mul_semilength_eq_length, ← two_mul_semilength_eq_length, hp, hq]
  refine DyckWord.ext (List.ext_getElem hlen fun k hk hk' ↦ ?_)
  have h₁ := h k (by rw [← hp, two_mul_semilength_eq_length]; omega)
  have h₂ := h (k + 1) (by rw [← hp, two_mul_semilength_eq_length]; omega)
  obtain hU | hD := dichotomy p.toList[k]
  · exact hU.trans ((getElem_eq_U_iff hk').2 (h₁ ▸ h₂ ▸ (getElem_eq_U_iff hk).1 hU)).symm
  · exact hD.trans ((getElem_eq_D_iff hk').2 (h₁ ▸ h₂ ▸ (getElem_eq_D_iff hk).1 hD)).symm

/-- **A Dyck word is determined by its semilength and its chords.** Let `p` and `q` be Dyck words of
the same semilength `n`. If every level chord `(i, j)` of `q` with `j ≤ 2 * n` is a level chord of
`p`, then `p = q`. -/
theorem eq_of_isLevelChord_imp (hp : p.semilength = n) (hq : q.semilength = n)
    (h : ∀ i j, j ≤ 2 * n → IsLevelChord q.height i j → IsLevelChord p.height i j) : p = q := by
  have hp' : IsDyckHeight p.height (2 * n) := by simp [← hp]
  have hq' : IsDyckHeight q.height (2 * n) := by simp [← hq]
  refine eq_of_height_eq hp hq fun k hk ↦ ?_
  induction k with
  | zero => rw [hp'.zero, hq'.zero]
  | succ k ih =>
    have ih := ih (by omega)
    have hpk := hp'.step k hk
    obtain hqk | hqk := hq'.step k hk
    · -- The step up of `q` begins a chord of `q`, hence one of `p`.
      obtain ⟨j, hkj, hj, hc⟩ := exists_isLevelChord_of_up (h := q.height) hk (by simp [← hq])
        (by omega) fun l hl ↦ by have := hq'.step l hl.2; omega
      have := (h k j hj hc).le_apply (k + 1) ⟨k.le_succ, hkj⟩
      omega
    · -- The step down of `q` ends a chord of `q`, hence one of `p`.
      obtain ⟨i, hi, hc, -⟩ := exists_isLevelChord_of_down k.zero_le (by simp)
        (fun l hl ↦ by have := hq'.step l (hl.2.trans hk); omega) hqk
      have hc := h i (k + 1) hk hc
      have := hc.eq.symm.trans_le (hc.le_apply k ⟨hi.2.le, k.le_succ⟩)
      omega

end DyckWord
