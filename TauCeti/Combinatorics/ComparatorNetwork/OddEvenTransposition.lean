/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparatorNetwork.Standard
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# The odd-even transposition network

Round `r` of the odd-even transposition network on `n` wires consists of the comparators
`(i, i + 1)` with `i + 1 < n` and `i` of the parity of `r`, and the network runs the rounds
`0, 1, …, n - 1` in this order. It is primitive, it has `n.choose 2` comparators, and it sorts
every linear order. By `IsPrimitive.choose_two_le_length` no primitive sorting network on `n`
wires has fewer comparators.

By the zero-one principle it is enough to sort every input of zeros and ones. Take such an input
with `k` ones and write `P w` for the number of ones below the wire `w`. A comparator `(w - 1, w)`
changes only `P w`, to the larger of `P (w - 1)` and `P (w + 1) - 1`. After `t` rounds, every
`w` has `P w + G w ≤ k` for
`G w = min k (min (n - w) (max (k - w) ((k + t' - w) / 2)))`,
where `t' = t + 1` on the wires that round `t` leaves alone and `t' = t` on the others. In other
words, for `j ≤ t` the `j`-th one from the right lies at least `t - j` wires to the right of the
wire `k - j`, or on a wire from `n - j` on. After `n` rounds this says `P w + min k (n - w) ≤ k`
for every `w`, so all ones lie on the last `k` wires and the output is monotone.

The comparators of a round share no wire, so each round adds at most one to the depth. On at least
three wires every round has a comparator on the wire `1`, so the depth is the number `n` of rounds.

## Main definitions

* `TauCeti.ComparatorNetwork.transpositionRound`: round `r` of the odd-even transposition network.
* `TauCeti.ComparatorNetwork.oddEvenTransposition`: the odd-even transposition network on `n`
  wires, the rounds `0, 1, …, n - 1`.

## Main results

* `TauCeti.ComparatorNetwork.isPrimitive_oddEvenTransposition`: the network is primitive.
* `TauCeti.ComparatorNetwork.length_oddEvenTransposition`: it has `n.choose 2` comparators.
* `TauCeti.ComparatorNetwork.sorts_oddEvenTransposition`: it sorts every linear order.
* `TauCeti.ComparatorNetwork.isStandard_oddEvenTransposition`: it is standard.
* `TauCeti.ComparatorNetwork.depth_oddEvenTransposition`: its depth is `n` for `n ≥ 3`, and `n - 1`
  for `n = 1` and `n = 2`; on no wires it is `0`.

## References

* Hans Werner Lang, web page *Odd-even transposition sort*, at
  `hwlang.de/algorithmen/sortieren/networks`.
* Donald E. Knuth, *The Art of Computer Programming*, Volume 3, *Sorting and Searching*, second
  edition, Addison-Wesley, 1998, Section 5.3.4.
-/

public section

namespace TauCeti

namespace ComparatorNetwork

variable {n : ℕ}

/-- Round `r` of the odd-even transposition network on `n` wires: the comparators `(i, i + 1)`
with `i + 1 < n` and `i` of the parity of `r`, in increasing order of `i`. -/
def transpositionRound (n r : ℕ) : ComparatorNetwork n :=
  (List.finRange n).filterMap fun i : Fin n =>
    if h : (i : ℕ) + 1 < n ∧ (i : ℕ) % 2 = r % 2 then some (i, ⟨i + 1, h.1⟩) else none

/-- The odd-even transposition network on `n` wires: the rounds `0, 1, …, n - 1` in this
order. -/
def oddEvenTransposition (n : ℕ) : ComparatorNetwork n :=
  (List.range n).flatMap (transpositionRound n)

/-- The definition of `transpositionRound` as a statement. -/
theorem transpositionRound_def (n r : ℕ) :
    transpositionRound n r = (List.finRange n).filterMap fun i : Fin n =>
      if h : (i : ℕ) + 1 < n ∧ (i : ℕ) % 2 = r % 2 then some (i, ⟨i + 1, h.1⟩) else none :=
  (rfl)

/-- The definition of `oddEvenTransposition` as a statement. -/
theorem oddEvenTransposition_def (n : ℕ) :
    oddEvenTransposition n = (List.range n).flatMap (transpositionRound n) :=
  (rfl)

/-- The comparators of round `r` are the pairs `(i, i + 1)` with `i` of the parity of `r`. -/
@[simp]
theorem mem_transpositionRound {r : ℕ} {p : Fin n × Fin n} :
    p ∈ transpositionRound n r ↔ (p.2 : ℕ) = p.1 + 1 ∧ (p.1 : ℕ) % 2 = r % 2 := by
  obtain ⟨i, j⟩ := p
  simp only [transpositionRound, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, ha⟩
    split_ifs at ha with h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
    exact ⟨rfl, h.2⟩
  · rintro ⟨hj, hi⟩
    refine ⟨i, ?_⟩
    split_ifs with h
    · exact congrArg some (Prod.ext rfl (Fin.ext hj.symm))
    · exact absurd ⟨hj ▸ j.isLt, hi⟩ h

/-- The comparators of the odd-even transposition network are those of its rounds `r < n`. -/
@[simp]
theorem mem_oddEvenTransposition {p : Fin n × Fin n} :
    p ∈ oddEvenTransposition n ↔ ∃ r < n, p ∈ transpositionRound n r := by
  simp [oddEvenTransposition]

/-- Each round of the odd-even transposition network is primitive. -/
theorem isPrimitive_transpositionRound (n r : ℕ) : (transpositionRound n r).IsPrimitive :=
  isPrimitive_iff_val.2 fun _ hp => (mem_transpositionRound.1 hp).1

/-- The odd-even transposition network is primitive. -/
theorem isPrimitive_oddEvenTransposition (n : ℕ) : (oddEvenTransposition n).IsPrimitive :=
  isPrimitive_iff.2 fun _ hp =>
    let ⟨r, _, hr⟩ := mem_oddEvenTransposition.1 hp
    isPrimitive_iff.1 (isPrimitive_transpositionRound n r) _ hr

/-- Round `r` of the odd-even transposition network on `n` wires has `(n - r % 2) / 2`
comparators. -/
@[simp]
theorem length_transpositionRound (n r : ℕ) :
    (transpositionRound n r).length = (n - r % 2) / 2 := by
  cases n with
  | zero => simp [transpositionRound]
  | succ m =>
    -- The comparators of the round are the `(i, i + 1)` with `i < m` of the parity of `r`; the
    -- last wire starts none.
    have h : (transpositionRound (m + 1) r).length = m.count (· ≡ r [MOD 2]) := by
      rw [Nat.count_eq_card_filter_range, ← List.toFinset_range, List.nodup_range.card_eq_countP]
      simp [transpositionRound_def, List.length_filterMap_eq_countP, List.finRange_succ_last,
        ← List.map_coe_finRange_eq_range, List.countP_map, Function.comp_def,
        apply_dite Option.isSome, Nat.ModEq]
      -- The two sides differ only in the `Decidable` instance of the parity test, and `congr`
      -- identifies the two instances since `Decidable` is a subsingleton.
      congr
    rw [h, Nat.count_modEq_card _ two_pos]
    split_ifs <;> omega

/-- **The size of the odd-even transposition network.** It has `n.choose 2` comparators, the
least number of comparators of a primitive network on `n` wires that sorts. -/
@[simp]
theorem length_oddEvenTransposition (n : ℕ) : (oddEvenTransposition n).length = n.choose 2 := by
  -- Two consecutive rounds have `n - 1` comparators together.
  have h (s : ℕ) : ((List.range (2 * s)).map fun r => (n - r % 2) / 2).sum = s * (n - 1) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, List.sum_range_succ, List.sum_range_succ,
        ih, Nat.add_mul, Nat.one_mul]
      omega
  simp only [oddEvenTransposition, List.length_flatMap, length_transpositionRound,
    Nat.choose_two_right]
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [h, Nat.mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  · rw [List.sum_range_succ, h]
    refine (Nat.div_eq_of_eq_mul_left two_pos ?_).symm
    simp only [Nat.add_sub_cancel, Nat.mul_mod_right, Nat.sub_zero]
    rw [show (2 * s + 1) / 2 = s by omega]
    ring

/-! ### Sorting -/

/-- A lower bound for the number of ones on the wires from `w` on, after `t` rounds on an input
with `k` ones. -/
private def bound (n k t w : ℕ) : ℕ :=
  min k (min (n - w) (max (k - w) ((k + t - w) / 2)))

private theorem bound_le_self (n k t w : ℕ) : bound n k t w ≤ k := by
  unfold bound; omega

private theorem bound_mono {n k t t' : ℕ} (w : ℕ) (h : t ≤ t') :
    bound n k t w ≤ bound n k t' w := by
  unfold bound; omega

private theorem bound_one_le (n k w : ℕ) : bound n k 1 w ≤ k - w := by
  unfold bound; omega

private theorem bound_of_le {n k w : ℕ} (hw : n ≤ w) (t : ℕ) : bound n k t w = 0 := by
  unfold bound; omega

private theorem min_le_bound_self {n k : ℕ} (hk : k ≤ n) (w : ℕ) :
    min k (n - w) ≤ bound n k n w := by
  unfold bound; omega

/-- The bound after a comparator `(w - 1, w)` on wire `w`, from the bounds on the wires `w - 1`
and `w + 1`. -/
private theorem bound_add_two_le (n k t w : ℕ) (hw : w + 1 < n) :
    bound n k (t + 2) (w + 1) ≤ bound n k (t + 1) w ∧
      bound n k (t + 2) (w + 1) ≤ bound n k (t + 1) (w + 2) + 1 := by
  unfold bound; omega

/-- The invariant after `t` rounds on an input of `k` ones. -/
private def Bounded (k t : ℕ) (x : Fin n → Bool) : Prop :=
  ∀ w : ℕ, onesBelow x w + bound n k (if w % 2 = t % 2 then t + 1 else t) w ≤ k

/-- A comparator `(i, i + 1)` of round `t` keeps the invariant and improves the bound on the wire
`i + 1` to that after round `t`. -/
private theorem bounded_comparator {k t : ℕ} {i i' : Fin n} (hi : i ⋖ i')
    (ht : (i : ℕ) % 2 = t % 2) {x : Fin n → Bool} (hx : Bounded k t x) :
    onesBelow (comparator (i, i') x) i' + bound n k (t + 2) i' ≤ k ∧
      Bounded k t (comparator (i, i') x) := by
  have hii' := Fin.val_add_one_eq_of_covBy hi
  have h₁ := hx i
  have h₂ := hx (i' + 1)
  have ht' : ((i' : ℕ) + 1) % 2 = t % 2 := by omega
  simp only [ht, ht', ↓reduceIte] at h₁ h₂
  have hb := bound_add_two_le n k t i (by omega)
  rw [show (i : ℕ) + 2 = i' + 1 by omega, hii'] at hb
  have hs := onesBelow_succ x i'
  have hs' := onesBelow_succ x i
  rw [hii'] at hs'
  have hnew : onesBelow (comparator (i, i') x) i' + bound n k (t + 2) i' ≤ k := by
    rw [onesBelow_comparator hi]
    revert hs hs'
    cases x i <;> cases x i' <;> simp <;> omega
  refine ⟨hnew, fun w => ?_⟩
  rcases eq_or_ne w i' with rfl | hw
  · have hw : ¬(i' : ℕ) % 2 = t % 2 := by omega
    simp only [hw, ↓reduceIte]
    exact le_trans (Nat.add_le_add_left (bound_mono _ (by omega)) _) hnew
  · rw [onesBelow_comparator_of_ne hi x hw]
    exact hx w

/-- Comparators of round `t` keep the invariant and improve the bound on each of their second
wires to that after round `t`. -/
private theorem bounded_apply {k t : ℕ} (L : ComparatorNetwork n)
    (hL : ∀ p ∈ L, p.1 ⋖ p.2 ∧ (p.1 : ℕ) % 2 = t % 2) {x : Fin n → Bool} (hx : Bounded k t x) :
    Bounded k t (L.apply x) ∧ ∀ w : ℕ,
      (onesBelow x w + bound n k (t + 2) w ≤ k ∨ ∃ p ∈ L, (p.2 : ℕ) = w) →
        onesBelow (L.apply x) w + bound n k (t + 2) w ≤ k := by
  induction L generalizing x with
  | nil =>
    rw [apply_nil]
    exact ⟨hx, fun w hw => hw.resolve_right (by simp)⟩
  | cons p L ih =>
    obtain ⟨i, i'⟩ := p
    obtain ⟨hp, hi⟩ := hL _ List.mem_cons_self
    obtain ⟨hnew, hx'⟩ := bounded_comparator hp hi hx
    obtain ⟨ih₁, ih₂⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hx'
    rw [apply_cons]
    refine ⟨ih₁, fun w hw => ih₂ w ?_⟩
    rcases eq_or_ne w i' with rfl | hwi
    · exact Or.inl hnew
    rw [onesBelow_comparator_of_ne hp x hwi]
    rcases hw with hw | ⟨q, hq, hqw⟩
    · exact Or.inl hw
    rcases List.mem_cons.1 hq with rfl | hq
    · exact absurd hqw.symm hwi
    · exact Or.inr ⟨q, hq, hqw⟩

/-- Round `t` turns the invariant after `t` rounds into the invariant after `t + 1` rounds. -/
private theorem bounded_apply_transpositionRound {k t : ℕ} {x : Fin n → Bool}
    (hk : onesBelow x n = k) (hx : Bounded k t x) :
    Bounded k (t + 1) ((transpositionRound n t).apply x) := by
  obtain ⟨h₁, h₂⟩ := bounded_apply (transpositionRound n t)
    (fun p hp => ⟨isPrimitive_iff.1 (isPrimitive_transpositionRound n t) p hp,
      (mem_transpositionRound.1 hp).2⟩) hx
  intro w
  by_cases hw : w % 2 = (t + 1) % 2
  · simp only [hw, ↓reduceIte]
    refine h₂ w ?_
    rcases Nat.eq_zero_or_pos w with rfl | hw₀
    · refine Or.inl ?_
      simpa using bound_le_self n k (t + 2) 0
    rcases lt_or_ge w n with hwn | hwn
    · refine Or.inr ⟨(⟨w - 1, by omega⟩, ⟨w, hwn⟩), mem_transpositionRound.2 ⟨?_, ?_⟩, rfl⟩ <;>
        simp <;> omega
    · refine Or.inl ?_
      rw [bound_of_le hwn, Nat.add_zero, ← hk, onesBelow_of_le x hwn]
  · have := h₁ w
    simp only [show w % 2 = t % 2 by omega, ↓reduceIte] at this
    simpa only [hw, ↓reduceIte] using this

/-- After the rounds `0, 1, …, N - 1`, the invariant after `N` rounds holds. -/
private theorem bounded_apply_rounds (x : Fin n → Bool) (N : ℕ) :
    Bounded (onesBelow x n) N (apply ((List.range N).flatMap (transpositionRound n)) x) := by
  induction N with
  | zero =>
    intro w
    have h₁ := onesBelow_le x w
    have h₂ : onesBelow x w ≤ onesBelow x n := by
      rcases le_total w n with h | h
      · exact onesBelow_mono x h
      · exact (onesBelow_of_le x h).le
    have h₃ := bound_one_le n (onesBelow x n) w
    have h₄ := bound_mono (n := n) (k := onesBelow x n) w (Nat.zero_le 1)
    simp only [List.range_zero, List.flatMap_nil, apply_nil, Nat.zero_add]
    split_ifs <;> omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, apply_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact bounded_apply_transpositionRound (onesBelow_apply _ x) ih

/-- After `n` rounds the invariant says that the input is monotone. -/
private theorem monotone_of_bounded {y : Fin n → Bool} (hy : Bounded (onesBelow y n) n y) :
    Monotone y := by
  intro a b hab
  refine Bool.le_iff_imp.2 fun ha => ?_
  by_contra hb
  rw [Bool.not_eq_true] at hb
  have hk := onesBelow_le y n
  have h₁ := hy b
  have h₂ := bound_mono (n := n) (k := onesBelow y n) (b : ℕ) (Nat.le_add_right n 1)
  have h₃ := min_le_bound_self hk b
  have h₄ := onesBelow_succ y a
  have h₅ := onesBelow_succ y b
  have h₆ := onesBelow_mono y (Nat.add_le_add_right (Fin.le_iff_val_le_val.1 hab) 1)
  have h₇ := onesBelow_le_add y (b + 1) n
  rw [ha] at h₄
  rw [hb] at h₅
  have := b.isLt
  split_ifs at h₁ <;> simp at h₄ h₅ <;> omega

/-- **Odd-even transposition sort.** The odd-even transposition network on `n` wires sorts every
linear order. -/
theorem sorts_oddEvenTransposition (n : ℕ) (β : Type*) [LinearOrder β] :
    (oddEvenTransposition n).Sorts β :=
  sorts_of_sorts_bool _ (sorts_iff.2 fun x => monotone_of_bounded <| by
    rw [oddEvenTransposition, onesBelow_apply]
    exact bounded_apply_rounds x n) β

/-! ### Standardness -/

/-- The odd-even transposition network is standard. -/
theorem isStandard_oddEvenTransposition (n : ℕ) : (oddEvenTransposition n).IsStandard :=
  (isPrimitive_oddEvenTransposition n).isStandard

/-! ### Depth -/

/-- The comparators of a round are pairwise different. -/
@[simp]
theorem nodup_transpositionRound (n r : ℕ) : (transpositionRound n r).Nodup := by
  rw [transpositionRound_def]
  refine List.Nodup.filterMap (fun a a' p ha ha' => ?_) (List.nodup_finRange n)
  simp only [Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at ha ha'
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, h⟩ := ha'
  exact (congrArg Prod.fst h).symm

/-- The comparators of a round share no wire, so a round has depth at most one. -/
theorem depth_transpositionRound_le (n r : ℕ) : (transpositionRound n r).depth ≤ 1 := by
  refine (depth_le_iff_exists_stage _ _).2 ⟨fun _ => 0, fun i j hij k hi hj => ?_⟩
  obtain ⟨hi₁, hi₂⟩ := mem_transpositionRound.1 (List.getElem_mem i.isLt)
  obtain ⟨hj₁, hj₂⟩ := mem_transpositionRound.1 (List.getElem_mem j.isLt)
  simp only [Fin.getElem_fin, Fin.ext_iff] at hi hj
  -- Two comparators of a round with a common wire have the same first wire, so they are equal.
  have h : (transpositionRound n r)[(i : ℕ)] = (transpositionRound n r)[(j : ℕ)] :=
    Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact absurd (Fin.ext ((nodup_transpositionRound n r).getElem_inj_iff.1 h)) hij.ne

/-- The rounds `0, 1, …, N - 1` have depth at most `N` together. -/
private theorem depth_rounds_le (n N : ℕ) :
    depth ((List.range N).flatMap (transpositionRound n)) ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (depth_append_le _ _).trans (Nat.add_le_add ih (depth_transpositionRound_le n N))

/-- On at least three wires, every round has a comparator that meets the wire `1`: it is `(0, 1)`
in the rounds of even number and `(1, 2)` in the others. -/
private theorem exists_mem_transpositionRound (hn : 3 ≤ n) (r : ℕ) :
    ∃ p ∈ transpositionRound n r, (⟨1, by omega⟩ : Fin n) = p.1 ∨ ⟨1, by omega⟩ = p.2 := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [hr], Or.inr rfl⟩
  · exact ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [hr], Or.inl rfl⟩

/-- On at least three wires, the wire `1` has depth at least `N` after the rounds
`0, 1, …, N - 1`. -/
private theorem le_wireDepth_rounds (hn : 3 ≤ n) (N : ℕ) :
    N ≤ wireDepth ((List.range N).flatMap (transpositionRound n)) ⟨1, by omega⟩ := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ih.trans_lt (wireDepth_lt_wireDepth_append _ (exists_mem_transpositionRound hn N))

/-- **The depth of the odd-even transposition network.** On `n ≥ 3` wires the depth is the number
`n` of rounds. The second round on two wires and the only round on one wire are empty, so there
the depth is `1` and `0`; on no wires it is `0`. -/
@[simp]
theorem depth_oddEvenTransposition (n : ℕ) :
    (oddEvenTransposition n).depth = if 3 ≤ n then n else n - 1 := by
  split_ifs with hn
  · rw [oddEvenTransposition_def]
    exact le_antisymm (depth_rounds_le n n)
      ((le_wireDepth_rounds hn n).trans (wireDepth_le_depth _ _))
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have h : oddEvenTransposition 0 = [] := by decide
      rw [h, depth_nil]
    · have h : oddEvenTransposition 1 = [] := by decide
      rw [h, depth_nil]
    · have h : oddEvenTransposition 2 = [(0, 1)] := by decide
      rw [h, depth_singleton]

example : oddEvenTransposition 4 = [(0, 1), (2, 3), (1, 2), (0, 1), (2, 3), (1, 2)] := by
  decide

example : (oddEvenTransposition 4).depth = 4 := by
  simp

example : (oddEvenTransposition 2).depth = 1 := by
  simp

end ComparatorNetwork

end TauCeti
