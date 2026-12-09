/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparisonTree.Complexity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Order

/-!
# The comparison complexity of simultaneous minimum and maximum

For `n ≥ 1` items, finding an item of rank `0` and an item of rank `n - 1` together takes
`⌈3n/2⌉ - 2` comparisons in the worst case, written `(3 * n + 1) / 2 - 2`.

## Main definitions

* `TauCeti.CompTree.minMaxStep a b c d`: compare `c` with `d`, then the smaller one with the
  candidate `a` for the smallest item and the larger one with the candidate `b` for the largest
  item.
* `TauCeti.CompTree.scanMinMax a b ps`: apply `minMaxStep` to the pairs of the list `ps` in order.

## Main statements

* `TauCeti.CompTree.Solves.exists_min_max_le_cost`: the lower bound `⌈3n/2⌉ - 2` on the cost.
* `TauCeti.CompTree.exists_solves_min_max_depth_le`: the upper bound `⌈3n/2⌉ - 2` on the depth.
* `TauCeti.isComparisonComplexity_min_max`: the comparison complexity is `⌈3n/2⌉ - 2`.

## The lower bound

An adversary records whether each item has won or lost a comparison. It answers in an order
that keeps the smallest and largest candidates viable for as long as possible. Items that cease
to be candidates get a fixed position among the middle items, maintaining consistency with all
earlier answers. The weights of an unseen item, a candidate for one extremum, and a middle item
are respectively `0`, `1`, and `3`. Each comparison adds at most two to the total weight. At a
correct leaf, every item other than the output indices is a middle item, so the total weight
is at least `3n - 4`. The resulting branch has cost at least `⌈3n/2⌉ - 2`.

## The upper bound

The tree keeps a candidate for the smallest item and a candidate for the largest item. For each pair
of items it compares the two items, then the smaller one with the first candidate and the larger one
with the second candidate (`minMaxStep`), so it makes three comparisons for each pair
(`scanMinMax`). For odd `n = 2k + 1` the last item is the start value of both candidates, and `k`
pairs follow, which is `3k` comparisons. For even `n = 2k + 2` one comparison of the last two items
gives the first candidates, and `k` pairs follow, which is `3k + 1` comparisons. These are the
comparisons of the usual method (compare `⌊n/2⌋` disjoint pairs, then scan the smaller items and the
larger items) in another order.

## References

See Jeff Erickson, *Algorithms*, lecture notes, Lecture 13, §13.7.
-/

public section

namespace TauCeti.CompTree

variable {n : ℕ} {α : Type*}

private inductive Mark where
  | fresh
  | low
  | high
  | middle (position : ℤ)

namespace Mark

private def lost : Mark → Prop
  | .low | .middle _ => True
  | _ => False

private def won : Mark → Prop
  | .high | .middle _ => True
  | _ => False

private def weight : Mark → ℕ
  | .fresh => 0
  | .low | .high => 1
  | .middle _ => 3

private def position : Mark → ℤ
  | .middle z => z
  | _ => 0

-- Unseen items may be placed anywhere. Placing them just below the high items
-- implements the adversary's choice when an unseen item meets a middle item.
private def value (clock : ℤ) : Mark → ℤ
  | .low => -clock - 2
  | .high => clock + 2
  | .fresh => clock + 1
  | .middle z => z

private def lose (clock : ℤ) : Mark → Mark
  | .fresh => .low
  | .high => .middle clock
  | m => m

private def win (clock : ℤ) : Mark → Mark
  | .fresh => .high
  | .low => .middle (-clock)
  | m => m

@[simp] private theorem lost_lose (clock : ℤ) (m : Mark) : (m.lose clock).lost := by
  cases m <;> trivial

@[simp] private theorem won_win (clock : ℤ) (m : Mark) : (m.win clock).won := by
  cases m <;> trivial

@[simp] private theorem lost_win (clock : ℤ) (m : Mark) : (m.win clock).lost ↔ m.lost := by
  cases m <;> rfl

@[simp] private theorem won_lose (clock : ℤ) (m : Mark) : (m.lose clock).won ↔ m.won := by
  cases m <;> rfl

private def Bounded (clock : ℤ) (m : Mark) : Prop :=
  -clock ≤ m.position ∧ m.position ≤ clock

private theorem Bounded.nonneg {clock : ℤ} {m : Mark} (h : m.Bounded clock) : 0 ≤ clock := by
  rw [Bounded] at h
  omega

private theorem Bounded.next {clock : ℤ} {m : Mark} (h : m.Bounded clock) :
    m.Bounded (clock + 1) := by
  rw [Bounded] at h ⊢
  omega

private theorem Bounded.lose_win {clock : ℤ} {m : Mark} (h : m.Bounded clock) :
    (m.lose (clock + 1)).Bounded (clock + 1) ∧ (m.win (clock + 1)).Bounded (clock + 1) := by
  cases m <;> simp only [Bounded, lose, win, position] at h ⊢ <;> omega

private def key (clock : ℤ) (m : Mark) (i : Fin n) : ℤ ×ₗ Fin n :=
  toLex (m.value clock, i)

private theorem weight_lose_add_weight_win {clock : ℤ} {a b : Mark} {i j : Fin n}
    (hclock : 0 ≤ clock) (h : a.key clock i < b.key clock j) :
    (a.lose (clock + 1)).weight + (b.win (clock + 1)).weight ≤ a.weight + b.weight + 2 := by
  simp only [key, Prod.Lex.toLex_lt_toLex] at h
  -- Only a high item that loses or a low item that wins can gain two units of weight.
  -- In either case the order rules out a simultaneous increase for the other item.
  cases a <;> cases b <;> simp_all [value, lose, win, weight] <;> omega

private theorem key_lose_le {clock : ℤ} (hclock : 0 ≤ clock) (m : Mark) (i : Fin n) :
    (m.lose (clock + 1)).key (clock + 1) i ≤ m.key clock i := by
  unfold key
  refine Prod.Lex.toLex_le_toLex'.2 ⟨?_, fun _ => le_rfl⟩
  cases m <;> simp only [lose, value] <;> omega

private theorem key_le_win (clock : ℤ) (m : Mark) (i : Fin n) :
    m.key clock i ≤ (m.win (clock + 1)).key (clock + 1) i := by
  unfold key
  refine Prod.Lex.toLex_le_toLex'.2 ⟨?_, fun _ => le_rfl⟩
  cases m <;> simp only [win, value] <;> omega

private def UpdatesTo (m : Mark) (clock : ℤ) (m' : Mark) : Prop :=
  m' = m ∨ m' = m.lose clock ∨ m' = m.win clock

-- An earlier loser is either still in the old middle range, with the same value,
-- or lies strictly below that range after the update.
private theorem lost_update_value {clock : ℤ} {m m' : Mark} (hb : m.Bounded clock)
    (hl : m.lost) (hu : m.UpdatesTo (clock + 1) m') :
    m'.value (clock + 1) ≤ -(clock + 1) ∨
      m'.value (clock + 1) = m.value clock ∧ m'.value (clock + 1) ≤ clock := by
  rw [UpdatesTo] at hu
  cases m <;> rcases hu with rfl | rfl | rfl <;>
    simp_all [Bounded, position, lost, lose, win, value] <;> omega

-- An earlier winner either retains its old middle value or lies above the old range.
private theorem won_update_value {clock : ℤ} {m m' : Mark} (hb : m.Bounded clock)
    (hw : m.won) (hu : m.UpdatesTo (clock + 1) m') :
    clock + 1 ≤ m'.value (clock + 1) ∨
      m'.value (clock + 1) = m.value clock ∧ -clock ≤ m'.value (clock + 1) := by
  rw [UpdatesTo] at hu
  cases m <;> rcases hu with rfl | rfl | rfl <;>
    simp_all [Bounded, position, won, lose, win, value]

private theorem key_lt_key_of_update {clock : ℤ} {a b a' b' : Mark} {i j : Fin n}
    (ha : a.Bounded clock) (hb : b.Bounded clock) (hla : a.lost) (hwb : b.won)
    (h : a.key clock i < b.key clock j)
    (ha' : a.UpdatesTo (clock + 1) a') (hb' : b.UpdatesTo (clock + 1) b') :
    a'.key (clock + 1) i < b'.key (clock + 1) j := by
  have hclock := ha.nonneg
  have hleft := lost_update_value ha hla ha'
  have hright := won_update_value hb hwb hb'
  simp only [key, Prod.Lex.toLex_lt_toLex] at h ⊢
  omega

end Mark

private def totalWeight (mark : Fin n → Mark) : ℕ :=
  ∑ i, (mark i).weight

private theorem totalWeight_update (mark : Fin n → Mark) (i : Fin n) (m : Mark) :
    totalWeight (Function.update mark i m) + (mark i).weight = totalWeight mark + m.weight := by
  -- Splitting both totals at `i` leaves the same sum over the other indices.
  have hbefore := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
    (fun j => (mark j).weight)
  have hafter := Finset.sum_update_of_mem (Finset.mem_univ i) (fun j => (mark j).weight) m.weight
  simp only [totalWeight, Function.apply_update (fun _ => Mark.weight)]
  omega

private structure Play (n : ℕ) where
  clock : ℤ
  mark : Fin n → Mark
  comparisons : Finset (Fin n × Fin n)

private def Respects {β : Type*} [LT β] (comparisons : Finset (Fin n × Fin n))
    (x : Fin n → β) : Prop :=
  ∀ p ∈ comparisons, x p.1 < x p.2

namespace Play

private def key (s : Play n) (i : Fin n) : ℤ ×ₗ Fin n :=
  (s.mark i).key s.clock i

@[simp] private theorem key_def (s : Play n) (i : Fin n) :
    s.key i = (s.mark i).key s.clock i := rfl

private theorem key_injective (s : Play n) : Function.Injective s.key := by
  intro i j h
  simp only [key_def, Mark.key] at h
  exact congrArg Prod.snd (toLex.injective h)

private structure Valid (s : Play n) : Prop where
  bounded : ∀ i, (s.mark i).Bounded s.clock
  respects : Respects s.comparisons s.key
  lost : ∀ i, (s.mark i).lost ↔ i ∈ s.comparisons.image Prod.fst
  won : ∀ i, (s.mark i).won ↔ i ∈ s.comparisons.image Prod.snd

private def start (n : ℕ) : Play n :=
  ⟨0, fun _ => .fresh, ∅⟩

private theorem valid_start (n : ℕ) : (start n).Valid := by
  constructor <;> simp [start, Mark.Bounded, Mark.position, Mark.lost, Mark.won, Respects]

private def step (s : Play n) (i j : Fin n) : Play n where
  clock := s.clock + 1
  mark := Function.update (Function.update s.mark i ((s.mark i).lose (s.clock + 1)))
    j ((s.mark j).win (s.clock + 1))
  comparisons := insert (i, j) s.comparisons

@[simp] private theorem clock_step (s : Play n) (i j : Fin n) :
    (s.step i j).clock = s.clock + 1 := rfl

@[simp] private theorem comparisons_step (s : Play n) (i j : Fin n) :
    (s.step i j).comparisons = insert (i, j) s.comparisons := rfl

private theorem mark_step (s : Play n) (i j : Fin n) :
    (s.step i j).mark =
      Function.update (Function.update s.mark i ((s.mark i).lose (s.clock + 1)))
        j ((s.mark j).win (s.clock + 1)) := rfl

private theorem mark_step_left (s : Play n) {i j : Fin n} (h : i ≠ j) :
    (s.step i j).mark i = (s.mark i).lose (s.clock + 1) := by
  simp [mark_step, Function.update_of_ne h]

private theorem mark_step_right (s : Play n) (i j : Fin n) :
    (s.step i j).mark j = (s.mark j).win (s.clock + 1) := by
  simp [mark_step]

private theorem mark_step_other (s : Play n) {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    (s.step i j).mark k = s.mark k := by
  simp [mark_step, Function.update_of_ne, hi, hj]

private theorem mark_step_cases (s : Play n) (i j k : Fin n) :
    (s.mark k).UpdatesTo (s.clock + 1) ((s.step i j).mark k) := by
  rw [Mark.UpdatesTo]
  rcases eq_or_ne k j with rfl | hj
  · exact Or.inr (Or.inr (s.mark_step_right i k))
  rcases eq_or_ne k i with rfl | hi
  · exact Or.inr (Or.inl (s.mark_step_left hj))
  exact Or.inl (s.mark_step_other hi hj)

private theorem valid_step {s : Play n} (hs : s.Valid) {i j : Fin n}
    (h : s.key i < s.key j) : (s.step i j).Valid := by
  have hij : i ≠ j := fun he => h.ne (congrArg s.key he)
  constructor
  · intro k
    rw [clock_step]
    have hk := s.mark_step_cases i j k
    rw [Mark.UpdatesTo] at hk
    rcases hk with hk | hk | hk <;> rw [hk]
    · exact (hs.bounded k).next
    · exact (hs.bounded k).lose_win.1
    · exact (hs.bounded k).lose_win.2
  · rw [Respects]
    intro p hp
    rw [comparisons_step] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only [key_def, clock_step, s.mark_step_left hij, s.mark_step_right i j]
      rw [key_def, key_def] at h
      exact (Mark.key_lose_le (hs.bounded i).nonneg _ _).trans_lt
        (h.trans_le (Mark.key_le_win _ _ _))
    · simp only [key_def, clock_step]
      exact Mark.key_lt_key_of_update (hs.bounded p.1) (hs.bounded p.2)
        ((hs.lost p.1).2 (Finset.mem_image_of_mem _ hp))
        ((hs.won p.2).2 (Finset.mem_image_of_mem _ hp))
        (by simpa only [key_def] using hs.respects p hp)
        (s.mark_step_cases i j p.1) (s.mark_step_cases i j p.2)
  · intro k
    simp only [comparisons_step, Finset.image_insert, Finset.mem_insert]
    rcases eq_or_ne k i with rfl | hi
    · simp [s.mark_step_left hij]
    rcases eq_or_ne k j with rfl | hj
    · simp [s.mark_step_right, hs.lost, hi]
    simp [s.mark_step_other hi hj, hs.lost, hi]
  · intro k
    simp only [comparisons_step, Finset.image_insert, Finset.mem_insert]
    rcases eq_or_ne k j with rfl | hj
    · simp [s.mark_step_right]
    rcases eq_or_ne k i with rfl | hi
    · simp [s.mark_step_left hij, hs.won, hj]
    simp [s.mark_step_other hi hj, hs.won, hj]

private theorem weight_step {s : Play n} (hclock : 0 ≤ s.clock) {i j : Fin n}
    (h : s.key i < s.key j) : totalWeight (s.step i j).mark ≤ totalWeight s.mark + 2 := by
  have hij : i ≠ j := fun he => h.ne (congrArg s.key he)
  have hbudget := Mark.weight_lose_add_weight_win hclock (by simpa only [key_def] using h)
  have hleft := totalWeight_update s.mark i ((s.mark i).lose (s.clock + 1))
  have hright := totalWeight_update
    (Function.update s.mark i ((s.mark i).lose (s.clock + 1)))
    j ((s.mark j).win (s.clock + 1))
  rw [Function.update_of_ne hij.symm, ← mark_step] at hright
  omega

end Play

-- The final comparisons certify both the selected branch and its cost for any
-- input that realizes them.
private def Follows (t : CompTree n α) (s : Play n) : Prop :=
  ∃ (f : Play n) (a : α) (c : ℕ), f.Valid ∧ s.comparisons ⊆ f.comparisons ∧
    totalWeight f.mark ≤ totalWeight s.mark + 2 * c ∧
    ∀ {β : Type} [LinearOrder β] (x : Fin n → β), Respects f.comparisons x →
      t.eval x = a ∧ t.cost x = c

private theorem follows_prepend_comparison {s : Play n} (hclock : 0 ≤ s.clock) {i j : Fin n}
    {parent child : CompTree n α} (h : s.key i < s.key j)
    (hchild : Follows child (s.step i j))
    (hparent : ∀ {β : Type} [LinearOrder β] (x : Fin n → β), x i < x j →
      parent.eval x = child.eval x ∧ parent.cost x = child.cost x + 1) :
    Follows parent s := by
  obtain ⟨f, a, c, hf, hsub, hweight, hrun⟩ := hchild
  refine ⟨f, a, c + 1, hf, ?_, ?_, ?_⟩
  · intro p hp
    apply hsub
    rw [Play.comparisons_step]
    exact Finset.mem_insert_of_mem hp
  · have hstep := Play.weight_step hclock h
    omega
  · intro β _ x hx
    have hmem : (i, j) ∈ (s.step i j).comparisons := by
      simp only [Play.comparisons_step, Finset.mem_insert_self]
    obtain ⟨hpeval, hpcost⟩ := hparent x (hx (i, j) (hsub hmem))
    obtain ⟨heval, hcost⟩ := hrun x hx
    exact ⟨hpeval.trans heval, hpcost.trans (congrArg (· + 1) hcost)⟩

private theorem follows (t : CompTree n α) (s : Play n) (hs : s.Valid) : Follows t s := by
  induction t generalizing s with
  | leaf a =>
    exact ⟨s, a, 0, hs, fun _ hp => hp, by simp, fun _ _ => by simp⟩
  | node i j l r ihl ihr =>
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨f, a, c, hf, hsub, hweight, hrun⟩ := ihr s hs
      refine ⟨f, a, c + 1, hf, hsub, by omega, ?_⟩
      intro β _ x hx
      obtain ⟨heval, hcost⟩ := hrun x hx
      simp [heval, hcost]
    · have hclock := (hs.bounded i).nonneg
      rcases lt_or_gt_of_ne (fun h => hij (s.key_injective h)) with h | h
      · refine follows_prepend_comparison hclock h (ihl _ (Play.valid_step hs h)) ?_
        intro β _ x hx
        simp [hx]
      · refine follows_prepend_comparison hclock h (ihr _ (Play.valid_step hs h)) ?_
        intro β _ x hx
        simp [hx.not_gt]

-- Give a selected item the first or last place in the order, leaving all
-- comparisons between other items unchanged.
private def moveToEnd (s : Play n) (i : Fin n) (last : Bool) (j : Fin n) :
    Bool ×ₗ (ℤ ×ₗ Fin n) :=
  toLex (if j = i then last else !last, s.key j)

private theorem moveToEnd_injective (s : Play n) (i : Fin n) (last : Bool) :
    Function.Injective (moveToEnd s i last) := by
  intro j k h
  simp only [moveToEnd] at h
  exact s.key_injective (congrArg Prod.snd (toLex.injective h))

private theorem move_first_lt {s : Play n} {i j : Fin n} (h : j ≠ i) :
    moveToEnd s i false i < moveToEnd s i false j := by
  simp [moveToEnd, h, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]

private theorem lt_move_last {s : Play n} {i j : Fin n} (h : j ≠ i) :
    moveToEnd s i true j < moveToEnd s i true i := by
  simp [moveToEnd, h, Prod.Lex.toLex_lt_toLex, Bool.lt_iff]

private theorem moveToEnd_lt_iff {s : Play n} {i j k : Fin n} (last : Bool)
    (hj : j ≠ i) (hk : k ≠ i) :
    moveToEnd s i last j < moveToEnd s i last k ↔ s.key j < s.key k := by
  simp [moveToEnd, hj, hk, Prod.Lex.toLex_lt_toLex]

-- The moved item cannot be the upper endpoint when moved first, or the lower endpoint
-- when moved last. All other comparisons are decided by their original keys.
private theorem moveToEnd_respects {s : Play n} (hs : Respects s.comparisons s.key)
    {i : Fin n} (last : Bool)
    (hi : i ∉ s.comparisons.image (if last then Prod.fst else Prod.snd)) :
    Respects s.comparisons (moveToEnd s i last) := by
  intro p hp
  have hside : (if last then Prod.fst else Prod.snd) p ≠ i :=
    fun he => hi (he ▸ Finset.mem_image_of_mem _ hp)
  cases last with
  | false =>
    have hright : p.2 ≠ i := by simpa using hside
    rcases eq_or_ne p.1 i with heq | hleft
    · rw [heq]
      exact move_first_lt hright
    · exact (moveToEnd_lt_iff false hleft hright).2 (hs p hp)
  | true =>
    have hleft : p.1 ≠ i := by simpa using hside
    rcases eq_or_ne p.2 i with heq | hright
    · rw [heq]
      exact lt_move_last hleft
    · exact (moveToEnd_lt_iff true hleft hright).2 (hs p hp)

private theorem move_first_rank_ne_zero {s : Play n} {i a : Fin n} (h : i ≠ a)
    (ha : ((Tuple.sort (moveToEnd s i false)).symm a : ℕ) = 0) : False := by
  have hrank := (Tuple.sort_symm_lt_sort_symm_iff (moveToEnd_injective s i false) i a).2
    (move_first_lt h.symm)
  rw [Fin.lt_def] at hrank
  omega

private theorem move_last_rank_ne_top {s : Play n} {i a : Fin n} (h : i ≠ a)
    (ha : ((Tuple.sort (moveToEnd s i true)).symm a : ℕ) + 1 = n) : False := by
  have hrank := (Tuple.sort_symm_lt_sort_symm_iff (moveToEnd_injective s i true) a i).2
    (lt_move_last h.symm)
  rw [Fin.lt_def] at hrank
  omega

private theorem Mark.weight_add_exceptions (m : Mark) (isMin isMax : Prop)
    [Decidable isMin] [Decidable isMax] (hmin : ¬isMin → m.won) (hmax : ¬isMax → m.lost) :
    3 ≤ m.weight + (if isMin then 2 else 0) + (if isMax then 2 else 0) := by
  by_cases h₁ : isMin <;> by_cases h₂ : isMax <;> cases m <;>
    simp_all [Mark.weight, Mark.lost, Mark.won]

private theorem terminalWeight (s : Play n) (a b : Fin n)
    (hmin : ∀ i ≠ a, (s.mark i).won) (hmax : ∀ i ≠ b, (s.mark i).lost) :
    3 * n ≤ totalWeight s.mark + 4 := by
  have hi (i : Fin n) :
      3 ≤ (s.mark i).weight + (if i = a then 2 else 0) + (if i = b then 2 else 0) :=
    (s.mark i).weight_add_exceptions _ _ (hmin i) (hmax i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hi i)
  -- Each of the two indicators contributes 2, even when both output indices coincide.
  simp only [Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
  unfold totalWeight
  omega

/-- Every comparison tree that finds both extremal indices has a ranking on which it makes at
least `⌈3n/2⌉ - 2` comparisons. -/
theorem Solves.exists_min_max_le_cost {t : CompTree n (Fin n × Fin n)}
    (ht : t.Solves Set.univ fun σ a => (σ a.1 : ℕ) = 0 ∧ (σ a.2 : ℕ) + 1 = n) :
    ∃ σ : Equiv.Perm (Fin n), (3 * n + 1) / 2 - 2 ≤ t.cost ⇑σ := by
  classical
  obtain ⟨f, a, c, hf, _, hweight, hrun⟩ := follows t _ (Play.valid_start n)
  -- Every ranking that realizes the final comparisons must give this leaf's output.
  have correct {β : Type} [LinearOrder β] (x : Fin n → β) (hx : Function.Injective x)
      (he : Respects f.comparisons x) :
      ((Tuple.sort x).symm a.1 : ℕ) = 0 ∧ ((Tuple.sort x).symm a.2 : ℕ) + 1 = n := by
    have h := solves_iff.mp ht (Tuple.sort x).symm (Set.mem_univ _)
    rw [t.eval_sort_symm hx, (hrun x he).1] at h
    exact h
  -- An item with no wins can still be first. An item with no losses can still be last.
  have hl i (hi : i ≠ a.1) : (f.mark i).won := by
    apply (hf.won i).2
    by_contra h
    exact move_first_rank_ne_zero hi
      (correct _ (moveToEnd_injective f i false) (moveToEnd_respects hf.respects false h)).1
  have hw i (hi : i ≠ a.2) : (f.mark i).lost := by
    apply (hf.lost i).2
    by_contra h
    exact move_last_rank_ne_top hi
      (correct _ (moveToEnd_injective f i true) (moveToEnd_respects hf.respects true h)).2
  have htotal := terminalWeight f a.1 a.2 hl hw
  have hstart : totalWeight (Play.start n).mark = 0 := by
    simp [totalWeight, Play.start, Mark.weight]
  have hc := (hrun f.key hf.respects).2
  refine ⟨(Tuple.sort f.key).symm, ?_⟩
  rw [t.cost_sort_symm f.key_injective, hc]
  omega

/-! ### The paired scan -/

/-- One step of the paired scan with candidate `a` for the smallest item and candidate `b` for
the largest item: compare `c` with `d`, then the smaller of the two with `a` and the larger of
the two with `b`. The output is the pair of new candidates. -/
def minMaxStep (a b c d : Fin n) : CompTree n (Fin n × Fin n) :=
  node c d
    (node c a (node d b (leaf (c, b)) (leaf (c, d))) (node d b (leaf (a, b)) (leaf (a, d))))
    (node d a (node c b (leaf (d, b)) (leaf (d, c))) (node c b (leaf (a, b)) (leaf (a, c))))

/-- A step of the paired scan has depth `3`: at most three comparisons on any input. -/
@[simp]
theorem depth_minMaxStep (a b c d : Fin n) : (minMaxStep a b c d).depth = 3 := by
  simp [minMaxStep]

/-- The new candidate for the smallest item has a value at most those of `a`, `c` and `d`. -/
theorem eval_minMaxStep_fst_le {β : Type*} [LinearOrder β] (a b c d : Fin n) (x : Fin n → β) :
    x ((minMaxStep a b c d).eval x).1 ≤ x a ∧ x ((minMaxStep a b c d).eval x).1 ≤ x c ∧
      x ((minMaxStep a b c d).eval x).1 ≤ x d := by
  simp only [minMaxStep, eval_node, eval_leaf]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> order

/-- The new candidate for the largest item has a value at least those of `b`, `c` and `d`. -/
theorem le_eval_minMaxStep_snd {β : Type*} [LinearOrder β] (a b c d : Fin n) (x : Fin n → β) :
    x b ≤ x ((minMaxStep a b c d).eval x).2 ∧ x c ≤ x ((minMaxStep a b c d).eval x).2 ∧
      x d ≤ x ((minMaxStep a b c d).eval x).2 := by
  simp only [minMaxStep, eval_node, eval_leaf]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> order

/-- The paired scan: starting with candidate `a` for the smallest item and candidate `b` for the
largest item, apply `minMaxStep` to the pairs of `ps` in order. The output is the pair of final
candidates. -/
def scanMinMax (a b : Fin n) : List (Fin n × Fin n) → CompTree n (Fin n × Fin n)
  | [] => leaf (a, b)
  | p :: ps => (minMaxStep a b p.1 p.2).bind fun q => scanMinMax q.1 q.2 ps

/-- With no pairs left, the paired scan returns the current candidates. -/
@[simp]
theorem scanMinMax_nil (a b : Fin n) : scanMinMax a b [] = leaf (a, b) := by
  rw [scanMinMax]

/-- With a pair left, the paired scan does one step and continues with the new candidates. -/
@[simp]
theorem scanMinMax_cons (a b : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n)) :
    scanMinMax a b (p :: ps) =
      (minMaxStep a b p.1 p.2).bind fun q => scanMinMax q.1 q.2 ps := by
  rw [scanMinMax]

/-- The paired scan has depth `3 * ps.length`: at most three comparisons for each pair on any
input. -/
@[simp]
theorem depth_scanMinMax (a b : Fin n) (ps : List (Fin n × Fin n)) :
    (scanMinMax a b ps).depth = 3 * ps.length := by
  induction ps generalizing a b with
  | nil => simp
  | cons p ps ih =>
    rw [scanMinMax_cons, depth_bind _ _ fun q : Fin n × Fin n => ih q.1 q.2, depth_minMaxStep,
      List.length_cons]
    omega

/-- One step of the paired scan followed by the scan of `ps` has depth `3 * ps.length + 3`. This
is the form that `simp` reaches after it rewrites with `scanMinMax_cons`. -/
@[simp]
theorem depth_bind_scanMinMax (a b c d : Fin n) (ps : List (Fin n × Fin n)) :
    ((minMaxStep a b c d).bind fun q => scanMinMax q.1 q.2 ps).depth = 3 * ps.length + 3 := by
  rw [depth_bind _ _ fun q : Fin n × Fin n => depth_scanMinMax q.1 q.2 ps, depth_minMaxStep,
    Nat.add_comm]

/-- The first output of the paired scan has a value at most those of `a` and of both items of
every pair. -/
theorem eval_scanMinMax_fst_le {β : Type*} [LinearOrder β] (a b : Fin n)
    (ps : List (Fin n × Fin n)) (x : Fin n → β) :
    x ((scanMinMax a b ps).eval x).1 ≤ x a ∧
      ∀ p ∈ ps, x ((scanMinMax a b ps).eval x).1 ≤ x p.1 ∧
        x ((scanMinMax a b ps).eval x).1 ≤ x p.2 := by
  induction ps generalizing a b with
  | nil => simp
  | cons p ps ih =>
    simp only [scanMinMax_cons, eval_bind, List.forall_mem_cons]
    obtain ⟨ha, hc, hd⟩ := eval_minMaxStep_fst_le a b p.1 p.2 x
    obtain ⟨hq, hps⟩ := ih _ ((minMaxStep a b p.1 p.2).eval x).2
    exact ⟨hq.trans ha, ⟨hq.trans hc, hq.trans hd⟩, hps⟩

/-- The second output of the paired scan has a value at least those of `b` and of both items of
every pair. -/
theorem le_eval_scanMinMax_snd {β : Type*} [LinearOrder β] (a b : Fin n)
    (ps : List (Fin n × Fin n)) (x : Fin n → β) :
    x b ≤ x ((scanMinMax a b ps).eval x).2 ∧
      ∀ p ∈ ps, x p.1 ≤ x ((scanMinMax a b ps).eval x).2 ∧
        x p.2 ≤ x ((scanMinMax a b ps).eval x).2 := by
  induction ps generalizing a b with
  | nil => simp
  | cons p ps ih =>
    simp only [scanMinMax_cons, eval_bind, List.forall_mem_cons]
    obtain ⟨hb, hc, hd⟩ := le_eval_minMaxStep_snd a b p.1 p.2 x
    obtain ⟨hq, hps⟩ := ih ((minMaxStep a b p.1 p.2).eval x).1 _
    exact ⟨hb.trans hq, ⟨hc.trans hq, hd.trans hq⟩, hps⟩

/-- If every item is `a`, `b` or an item of a pair, and the value of `a` is at most that of `b`,
then the paired scan returns an item of smallest value and an item of largest value. -/
private theorem forall_le_eval_scanMinMax {β : Type*} [LinearOrder β] (x : Fin n → β)
    {a b : Fin n} {ps : List (Fin n × Fin n)} (hab : x a ≤ x b)
    (hcover : ∀ e, e = a ∨ e = b ∨ ∃ p ∈ ps, e = p.1 ∨ e = p.2) :
    (∀ e, x ((scanMinMax a b ps).eval x).1 ≤ x e) ∧
      ∀ e, x e ≤ x ((scanMinMax a b ps).eval x).2 := by
  obtain ⟨ha, hps⟩ := eval_scanMinMax_fst_le a b ps x
  obtain ⟨hb, hps'⟩ := le_eval_scanMinMax_snd a b ps x
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain rfl | rfl | ⟨p, hp, rfl | rfl⟩ := hcover e
    exacts [ha, ha.trans hab, (hps p hp).1, (hps p hp).2]
  · obtain rfl | rfl | ⟨p, hp, rfl | rfl⟩ := hcover e
    exacts [hab.trans hb, hb, (hps' p hp).1, (hps' p hp).2]

/-- A tree solves the problem of finding an item of rank `0` and an item of rank `n - 1` on the
rankings of `A` if and only if, on every ranking of `A`, its first output has a rank at most that
of every item and its second output has a rank at least that of every item. -/
theorem solves_min_max_iff {t : CompTree n (Fin n × Fin n)} {A : Set (Equiv.Perm (Fin n))} :
    (t.Solves A fun σ p => (σ p.1 : ℕ) = 0 ∧ (σ p.2 : ℕ) + 1 = n) ↔
      ∀ σ ∈ A, (∀ e, σ (t.eval ⇑σ).1 ≤ σ e) ∧ ∀ e, σ e ≤ σ (t.eval ⇑σ).2 := by
  rw [solves_iff]
  refine forall₂_congr fun σ _ => ⟨fun h => ⟨fun e => ?_, fun e => ?_⟩, fun h => ?_⟩
  · rw [Fin.le_def, h.1]
    exact Nat.zero_le _
  · have := (σ e).isLt
    rw [Fin.le_def]
    omega
  · have hpos : 0 < n := (t.eval ⇑σ).1.pos
    have h0 := Fin.le_def.mp (h.1 (σ.symm ⟨0, hpos⟩))
    have h1 := Fin.le_def.mp (h.2 (σ.symm ⟨n - 1, by omega⟩))
    simp only [Equiv.apply_symm_apply] at h0 h1
    omega

/-- For `2 k ≤ n` there is a list of `k` pairs of items such that the paired scan of that list
has depth `3 k`, and, started with candidates `a` and `b` such that `a`
has a rank at most that of `b`, returns an item of smallest rank and an item of largest rank
whenever every item other than `a` and `b` is smaller than `2 k`. -/
private theorem exists_scanMinMax (k : ℕ) (h : 2 * k ≤ n) :
    ∃ ps : List (Fin n × Fin n), (∀ a b, (scanMinMax a b ps).depth = 3 * k) ∧
      ∀ (σ : Equiv.Perm (Fin n)) {a b : Fin n}, σ a ≤ σ b →
        (∀ e : Fin n, e = a ∨ e = b ∨ (e : ℕ) < 2 * k) →
        (∀ e, σ ((scanMinMax a b ps).eval ⇑σ).1 ≤ σ e) ∧
          ∀ e, σ e ≤ σ ((scanMinMax a b ps).eval ⇑σ).2 := by
  refine ⟨(List.finRange k).map fun i : Fin k => (⟨2 * i, by have := i.isLt; omega⟩,
    ⟨2 * i + 1, by have := i.isLt; omega⟩), fun a b => ?_, fun σ a b hab hcover => ?_⟩
  · rw [depth_scanMinMax, List.length_map, List.length_finRange]
  refine forall_le_eval_scanMinMax (⇑σ) hab fun e => ?_
  rcases hcover e with he | he | he
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · refine Or.inr (Or.inr ⟨_, List.mem_map_of_mem (List.mem_finRange ⟨e / 2, by omega⟩), ?_⟩)
    simp only [Fin.ext_iff]
    omega

/-- For an odd number `2 k + 1` of items, some comparison tree of depth at most `3 k` finds an
item of rank `0` and an item of rank `2 k` on every ranking. -/
private theorem exists_solves_min_max_odd (k : ℕ) :
    ∃ t : CompTree (2 * k + 1) (Fin (2 * k + 1) × Fin (2 * k + 1)),
      (t.Solves Set.univ fun σ p => (σ p.1 : ℕ) = 0 ∧ (σ p.2 : ℕ) + 1 = 2 * k + 1) ∧
        t.depth ≤ 3 * k := by
  obtain ⟨ps, hd, hspec⟩ := exists_scanMinMax (n := 2 * k + 1) k (by omega)
  refine ⟨scanMinMax (Fin.last (2 * k)) (Fin.last (2 * k)) ps,
    solves_min_max_iff.2 fun σ _ => hspec σ le_rfl fun e => ?_, (hd _ _).le⟩
  rcases e.le_last.eq_or_lt with he | he
  · exact Or.inl he
  · rw [Fin.lt_def, Fin.val_last] at he
    exact Or.inr (Or.inr he)

/-- For an even number `2 k + 2` of items, some comparison tree of depth at most `3 k + 1` finds
an item of rank `0` and an item of rank `2 k + 1` on every ranking. -/
private theorem exists_solves_min_max_even (k : ℕ) :
    ∃ t : CompTree (2 * k + 2) (Fin (2 * k + 2) × Fin (2 * k + 2)),
      (t.Solves Set.univ fun σ p => (σ p.1 : ℕ) = 0 ∧ (σ p.2 : ℕ) + 1 = 2 * k + 2) ∧
        t.depth ≤ 3 * k + 1 := by
  obtain ⟨ps, hd, hspec⟩ := exists_scanMinMax (n := 2 * k + 2) k (by omega)
  have hcover (e : Fin (2 * k + 2)) :
      e = (Fin.last (2 * k)).castSucc ∨ e = Fin.last (2 * k + 1) ∨ (e : ℕ) < 2 * k := by
    have := e.isLt
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
    omega
  refine ⟨node (Fin.last (2 * k)).castSucc (Fin.last (2 * k + 1))
    (scanMinMax (Fin.last (2 * k)).castSucc (Fin.last (2 * k + 1)) ps)
    (scanMinMax (Fin.last (2 * k + 1)) (Fin.last (2 * k)).castSucc ps),
    solves_min_max_iff.2 fun σ _ => ?_, by simp only [depth_node, hd, max_self, le_refl]⟩
  rw [eval_node]
  split_ifs with hlt
  · exact hspec σ hlt.le hcover
  · refine hspec σ (not_lt.mp hlt) fun e => ?_
    rcases hcover e with he | he | he
    exacts [Or.inr (Or.inl he), Or.inl he, Or.inr (Or.inr he)]

/-- The upper bound for finding both extremal items: for `n ≥ 1` some comparison tree of depth at
most `⌈3n/2⌉ - 2` finds an item of rank `0` and an item of rank `n - 1` on every ranking. -/
theorem exists_solves_min_max_depth_le (hn : 1 ≤ n) :
    ∃ t : CompTree n (Fin n × Fin n),
      (t.Solves Set.univ fun σ p => (σ p.1 : ℕ) = 0 ∧ (σ p.2 : ℕ) + 1 = n) ∧
        t.depth ≤ (3 * n + 1) / 2 - 2 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
  · obtain ⟨t, ht, hd⟩ := exists_solves_min_max_odd k
    exact ⟨t, ht, by omega⟩
  · obtain ⟨t, ht, hd⟩ := exists_solves_min_max_even k
    exact ⟨t, ht, by omega⟩

end CompTree

/-- Finding both an item of rank `0` and an item of rank `n - 1` among `n ≥ 1` items takes
exactly `⌈3n/2⌉ - 2` comparisons in the worst case, written `(3 * n + 1) / 2 - 2`. See
Erickson, Lecture 13, §13.7. -/
theorem isComparisonComplexity_min_max {n : ℕ} (hn : 1 ≤ n) :
    IsComparisonComplexity (Set.univ : Set (Equiv.Perm (Fin n)))
      (fun σ (p : Fin n × Fin n) => (σ p.1 : ℕ) = 0 ∧ (σ p.2 : ℕ) + 1 = n)
      ((3 * n + 1) / 2 - 2) where
  exists_solves_depth_le := CompTree.exists_solves_min_max_depth_le hn
  exists_le_cost t ht := by
    obtain ⟨σ, hσ⟩ := ht.exists_min_max_le_cost
    exact ⟨σ, Set.mem_univ _, hσ⟩

end TauCeti
