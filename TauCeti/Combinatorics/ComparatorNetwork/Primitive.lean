/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparatorNetwork.Basic
public import TauCeti.Data.Finset.Inversions
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.SuccPred.Nat

/-!
# Primitive comparator networks and their exchanges

A comparator network is primitive when each of its comparators joins a wire `i` to the next wire
`i + 1`. A comparator exchanges when it finds a strictly larger value on its first wire than on
its second; the exchanges of a network on an input are counted along the run of the network.

An exchanging comparator `(i, i + 1)` of a primitive network removes the inversion `(i, i + 1)`
of the current values and keeps the order of every other pair of wires, while a comparator that
does not exchange changes nothing. Hence the number of exchanges of a primitive network on an
input, plus the number of inversions of its output, is the number of inversions of the input,
ties allowed. The decreasing input `n - 1, …, 1, 0` has `n.choose 2` inversions and the output of
a sorting network has none, so a primitive network on `n` wires that sorts `Bool` has at least
`n.choose 2` comparators.

De Bruijn's criterion says that a primitive network sorts `Bool`, and so every linear order, as
soon as its output on the decreasing input is monotone. Compare two inputs of zeros and ones by
the numbers of ones they have below every wire. A comparator `(i, i + 1)` changes only the number
of ones below the wire `i + 1`, and does so monotonically in the numbers below `i` and `i + 2`,
so primitive networks preserve this comparison. Among the inputs with `k` ones, the one with all
ones on the first wires is the largest; it is a threshold of the decreasing input, so the network
sends it to the monotone input with `k` ones, which is the smallest, and the network sends every
input with `k` ones there as well.

## Main definitions

* `TauCeti.ComparatorNetwork.IsPrimitive`: every comparator joins a wire to the next one.
* `TauCeti.ComparatorNetwork.exchanges`: the number of comparators that exchange the values on
  their wires when the network runs on an input.

## Main results

* `TauCeti.ComparatorNetwork.IsPrimitive.exchanges_add_card_inversions`: for a primitive network,
  the exchanges on an input plus the inversions of the output are the inversions of the input.
* `TauCeti.ComparatorNetwork.IsPrimitive.choose_two_le_length`: a primitive network on `n` wires
  that sorts `Bool` has at least `n.choose 2` comparators.
* `TauCeti.ComparatorNetwork.IsPrimitive.sorts_iff_monotone_apply_rev`: de Bruijn's criterion, a
  primitive network sorts `Bool` if and only if its output on the decreasing input is monotone.

## References

* Donald E. Knuth, *The Art of Computer Programming*, Volume 3, *Sorting and Searching*, second
  edition, Addison-Wesley, 1998, Section 5.3.4, which treats primitive networks.
* Nicolaas G. de Bruijn, *Sorting by means of swappings*, Discrete Mathematics 9 (1974),
  333–339, the source of the criterion for primitive networks.
-/

public section

open Finset

namespace TauCeti

namespace ComparatorNetwork

variable {n : ℕ} {β : Type*} [LinearOrder β]

/-- A comparator network is primitive when each of its comparators `(i, j)` joins the wire `i` to
the next wire `j = i + 1`, that is `i ⋖ j`. -/
def IsPrimitive (c : ComparatorNetwork n) : Prop :=
  ∀ p ∈ c, p.1 ⋖ p.2

/-- The definition of `IsPrimitive` as a statement. -/
theorem isPrimitive_iff {c : ComparatorNetwork n} : c.IsPrimitive ↔ ∀ p ∈ c, p.1 ⋖ p.2 :=
  Iff.rfl

/-- A network is primitive exactly when every comparator `(i, j)` has `j = i + 1` as natural
numbers. -/
theorem isPrimitive_iff_val {c : ComparatorNetwork n} :
    c.IsPrimitive ↔ ∀ p ∈ c, (p.2 : ℕ) = p.1 + 1 := by
  simp [isPrimitive_iff, Fin.covBy_iff, eq_comm]

@[simp]
theorem isPrimitive_nil : IsPrimitive ([] : ComparatorNetwork n) := by
  simp [isPrimitive_iff]

@[simp]
theorem isPrimitive_cons {p : Fin n × Fin n} {c : ComparatorNetwork n} :
    IsPrimitive (p :: c) ↔ p.1 ⋖ p.2 ∧ c.IsPrimitive := by
  simp [isPrimitive_iff]

@[simp]
theorem isPrimitive_append {c c' : ComparatorNetwork n} :
    (c ++ c').IsPrimitive ↔ c.IsPrimitive ∧ c'.IsPrimitive := by
  simp [isPrimitive_iff, or_imp, forall_and]

/-- The number of exchanges of the network `c` on the input `x`: the number of comparators
`(i, j)` of `c` that, when the network runs on `x`, find a strictly larger value on the wire `i`
than on the wire `j`. -/
def exchanges : ComparatorNetwork n → (Fin n → β) → ℕ
  | [], _ => 0
  | p :: c, x => (if x p.2 < x p.1 then 1 else 0) + exchanges c (comparator p x)

@[simp]
theorem exchanges_nil (x : Fin n → β) : exchanges ([] : ComparatorNetwork n) x = 0 :=
  (rfl)

@[simp]
theorem exchanges_cons (p : Fin n × Fin n) (c : ComparatorNetwork n) (x : Fin n → β) :
    exchanges (p :: c) x = (if x p.2 < x p.1 then 1 else 0) + c.exchanges (comparator p x) :=
  (rfl)

/-- The exchanges of a concatenation `c ++ c'` on `x` are those of `c` on `x` and those of `c'` on
the output of `c`. -/
@[simp]
theorem exchanges_append (c c' : ComparatorNetwork n) (x : Fin n → β) :
    (c ++ c').exchanges x = c.exchanges x + c'.exchanges (c.apply x) := by
  induction c generalizing x with
  | nil => simp
  | cons p c ih => simp [ih, Nat.add_assoc]

/-- A network makes at most as many exchanges as it has comparators. -/
theorem exchanges_le_length (c : ComparatorNetwork n) (x : Fin n → β) :
    c.exchanges x ≤ c.length := by
  induction c generalizing x with
  | nil => simp
  | cons p c ih =>
    rw [exchanges_cons, List.length_cons, Nat.add_comm _ 1]
    exact Nat.add_le_add (by split_ifs <;> simp) (ih _)

namespace IsPrimitive

/-- **Exchanges and inversions.** For a primitive network `c` and every input `x`, the number of
exchanges of `c` on `x` plus the number of inversions of the output is the number of inversions
of `x`. -/
theorem exchanges_add_card_inversions {c : ComparatorNetwork n} (hc : c.IsPrimitive)
    (x : Fin n → β) :
    c.exchanges x + #(univ.inversions (c.apply x)) = #(univ.inversions x) := by
  induction c generalizing x with
  | nil => simp
  | cons p c ih =>
    obtain ⟨i, j⟩ := p
    obtain ⟨hp, hc⟩ := isPrimitive_cons.1 hc
    rw [exchanges_cons, apply_cons]
    split_ifs with h
    · -- The comparator exchanges the values on `i` and `j` and removes the inversion `(i, j)`.
      rw [comparator_eq_comp_swap_of_lt h, Nat.add_assoc, ih hc,
        ← card_inversions_comp_swap_add_one hp (mem_univ i) (mem_univ j) h, Nat.add_comm]
    · rw [comparator_eq_self_of_le (not_lt.1 h), Nat.zero_add, ih hc]

/-- A primitive network that sorts the input `x` makes as many exchanges on `x` as `x` has
inversions. -/
theorem exchanges_eq_card_inversions {c : ComparatorNetwork n} (hc : c.IsPrimitive)
    {x : Fin n → β} (hx : Monotone (c.apply x)) : c.exchanges x = #(univ.inversions x) := by
  rw [← hc.exchanges_add_card_inversions x, inversions_eq_empty_of_monotone hx, card_empty,
    Nat.add_zero]

/-- A primitive network that sorts the input `x` has at least as many comparators as `x` has
inversions. -/
theorem card_inversions_le_length {c : ComparatorNetwork n} (hc : c.IsPrimitive)
    {x : Fin n → β} (hx : Monotone (c.apply x)) : #(univ.inversions x) ≤ c.length :=
  hc.exchanges_eq_card_inversions hx ▸ c.exchanges_le_length x

/-- **The size of a primitive sorting network.** A primitive network on `n` wires that sorts
`Bool` has at least `n.choose 2` comparators. -/
theorem choose_two_le_length {c : ComparatorNetwork n} (hc : c.IsPrimitive) (h : c.Sorts Bool) :
    n.choose 2 ≤ c.length := by
  rw [← card_univ_inversions_rev]
  exact hc.card_inversions_le_length (sorts_iff.1 (c.sorts_of_sorts_bool h (Fin n)) Fin.rev)

end IsPrimitive

/-! ### De Bruijn's criterion -/

/-- The number of ones of `x` on the wires below `j`. -/
private def onesBelow (x : Fin n → Bool) (j : ℕ) : ℕ :=
  #{k : Fin n | (k : ℕ) < j ∧ x k = true}

/-- Passing the wire `k` adds its value to the number of ones. -/
private theorem onesBelow_succ (x : Fin n → Bool) (k : Fin n) :
    onesBelow x (k + 1) = onesBelow x k + (x k).toNat := by
  have : univ.filter (fun l : Fin n => (l : ℕ) < k + 1 ∧ x l = true) =
      univ.filter (fun l : Fin n => (l : ℕ) < k ∧ x l = true) ∪
        univ.filter (fun l : Fin n => l = k ∧ x l = true) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_union, Fin.ext_iff]
    grind
  rw [onesBelow, this, card_union_of_disjoint]
  · cases h : x k <;> simp [onesBelow, h, filter_and, filter_eq']
  · exact disjoint_filter.2 fun l _ h₁ h₂ => (Fin.ext_iff.1 h₂.1 ▸ h₁.1).false

/-- The number of ones below a wire grows with the wire. -/
private theorem onesBelow_mono (x : Fin n → Bool) {j j' : ℕ} (h : j ≤ j') :
    onesBelow x j ≤ onesBelow x j' :=
  card_le_card fun l hl => by
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact ⟨hl.1.trans_le h, hl.2⟩

/-- From the wire `j` to the wire `m` the number of ones grows by at most `m - j`. -/
private theorem onesBelow_le_add (x : Fin n → Bool) {j m : ℕ} (hjm : j ≤ m) (hm : m ≤ n) :
    onesBelow x m ≤ onesBelow x j + (m - j) := by
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    have := onesBelow_succ x ⟨m, hm⟩
    have := Bool.toNat_le (x ⟨m, hm⟩)
    have := ih (by omega)
    simp only at *
    omega

/-- An input with ones on all wires from `j` on gains a one at each wire from `j` to `m`. -/
private theorem onesBelow_eq_add_of_forall_le (x : Fin n → Bool) {j m : ℕ} (hjm : j ≤ m)
    (hm : m ≤ n) (hx : ∀ l : Fin n, j ≤ l → x l = true) :
    onesBelow x m = onesBelow x j + (m - j) := by
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    have := onesBelow_succ x ⟨m, hm⟩
    rw [hx ⟨m, hm⟩ hjm, Bool.toNat_true] at this
    have := ih (by omega)
    simp only at *
    omega

/-- A comparator `(i, i')` with `i ⋖ i'` keeps the number of ones below every `j ≠ i'`. -/
private theorem onesBelow_comparator_of_ne {i i' : Fin n} (hi : i ⋖ i') (x : Fin n → Bool)
    {j : ℕ} (hj : j ≠ i') : onesBelow (comparator (i, i') x) j = onesBelow x j := by
  have hii' : (i' : ℕ) = i + 1 := (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 hi)).symm
  rw [comparator_eq_ite]
  split_ifs
  · rfl
  · refine card_equiv (Equiv.swap i i') fun l => ?_
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    refine and_congr_left fun _ => ?_
    -- The swap of `i` and `i'` keeps the set of wires below `j`.
    rcases eq_or_ne l i with rfl | h₁
    · rw [Equiv.swap_apply_left]
      omega
    rcases eq_or_ne l i' with rfl | h₂
    · rw [Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The number of ones below the wire `i'` after a comparator `(i, i')` with `i ⋖ i'`. -/
private theorem onesBelow_comparator {i i' : Fin n} (hi : i ⋖ i') (x : Fin n → Bool) :
    onesBelow (comparator (i, i') x) i' = onesBelow x i + (min (x i) (x i')).toNat := by
  have hii' : (i' : ℕ) = i + 1 := (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 hi)).symm
  rw [hii', onesBelow_succ, comparator_mk_apply_fst, onesBelow_comparator_of_ne hi x (by omega)]

/-- A comparator `(i, i')` with `i ⋖ i'` preserves the comparison of the numbers of ones below
every wire. -/
private theorem onesBelow_comparator_le {i i' : Fin n} (hi : i ⋖ i') {x y : Fin n → Bool}
    (h : ∀ j, onesBelow x j ≤ onesBelow y j) (j : ℕ) :
    onesBelow (comparator (i, i') x) j ≤ onesBelow (comparator (i, i') y) j := by
  rcases eq_or_ne j i' with rfl | hj
  · have hii' : (i' : ℕ) = i + 1 := (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 hi)).symm
    have h₁ := h i
    have h₂ := h (i' + 1)
    rw [onesBelow_succ, onesBelow_succ, hii', onesBelow_succ, onesBelow_succ] at h₂
    rw [onesBelow_comparator hi, onesBelow_comparator hi]
    revert h₂
    cases x i <;> cases x i' <;> cases y i <;> cases y i' <;> simp <;> omega
  · rw [onesBelow_comparator_of_ne hi x hj, onesBelow_comparator_of_ne hi y hj]
    exact h j

/-- A primitive network preserves the comparison of the numbers of ones below every wire. -/
private theorem IsPrimitive.onesBelow_apply_le {c : ComparatorNetwork n} (hc : c.IsPrimitive)
    {x y : Fin n → Bool} (h : ∀ j, onesBelow x j ≤ onesBelow y j) (j : ℕ) :
    onesBelow (c.apply x) j ≤ onesBelow (c.apply y) j := by
  induction c generalizing x y with
  | nil => rw [apply_nil, apply_nil]; exact h j
  | cons p c ih =>
    obtain ⟨hp, hc⟩ := isPrimitive_cons.1 hc
    rw [apply_cons, apply_cons]
    exact ih hc (onesBelow_comparator_le hp h)

/-- A primitive network keeps the number of ones. -/
private theorem IsPrimitive.onesBelow_apply {c : ComparatorNetwork n} (hc : c.IsPrimitive)
    (x : Fin n → Bool) : onesBelow (c.apply x) n = onesBelow x n := by
  induction c generalizing x with
  | nil => rw [apply_nil]
  | cons p c ih =>
    obtain ⟨hp, hc⟩ := isPrimitive_cons.1 hc
    rw [apply_cons, ih hc, onesBelow_comparator_of_ne hp x p.2.isLt.ne']

/-- An input of zeros and ones is monotone if it has as many ones as a monotone input and, below
every wire, at most as many. -/
private theorem monotone_of_onesBelow_le {y z : Fin n → Bool} (hz : Monotone z)
    (h : ∀ j, onesBelow y j ≤ onesBelow z j) (hn : onesBelow z n ≤ onesBelow y n) :
    Monotone y := by
  intro a b hab
  refine Bool.le_iff_imp.2 fun ha => ?_
  by_contra hb
  rw [Bool.not_eq_true] at hb
  have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; simp [ha] at hb)
  cases hzb : z b
  · -- `z` has no one up to the wire `b`, while `y` has one on the wire `a`.
    have hz0 : onesBelow z (b + 1) = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2 fun l _ hl => by
      have := Bool.le_iff_imp.1 (hz (show l ≤ b from Fin.le_iff_val_le_val.2 (by omega))) hl.2
      simp [hzb] at this
    have hya := onesBelow_succ y a
    have := onesBelow_mono y (show (a : ℕ) + 1 ≤ b + 1 by omega)
    have := h (b + 1)
    simp only [ha, Bool.toNat_true] at hya
    omega
  · -- `z` has ones on all wires from `b` on, while `y` has a zero on the wire `b`.
    have hzn := onesBelow_eq_add_of_forall_le z (le_of_lt b.isLt) le_rfl
      fun l hl => Bool.le_iff_imp.1 (hz (Fin.le_iff_val_le_val.2 hl)) hzb
    have hyn := onesBelow_le_add y (show (b : ℕ) + 1 ≤ n from b.isLt) le_rfl
    have hyb := onesBelow_succ y b
    have := h b
    simp only [hb, Bool.toNat_false] at hyb
    omega

namespace IsPrimitive

/-- **De Bruijn's criterion.** A primitive network sorts `Bool`, which by the zero-one principle
means that it sorts every linear order, if and only if its output on the decreasing input
`i ↦ n - 1 - i` is monotone. -/
theorem sorts_iff_monotone_apply_rev {c : ComparatorNetwork n} (hc : c.IsPrimitive) :
    c.Sorts Bool ↔ Monotone (c.apply Fin.rev) := by
  refine ⟨fun h => sorts_iff.1 (c.sorts_of_sorts_bool h (Fin n)) Fin.rev,
    fun h => sorts_iff.2 fun x => ?_⟩
  -- The input `f ∘ Fin.rev` has as many ones as `x`, all on the first wires. It is a threshold of
  -- `Fin.rev`, so the network sorts it, and below every wire `x` has at most as many ones.
  set k := onesBelow x n
  have hk : k ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  let f : Fin n → Bool := fun v => decide (n - k ≤ (v : ℕ))
  have hf : Monotone f := fun v w hvw => Bool.le_iff_imp.2 fun hv =>
    decide_eq_true ((of_decide_eq_true hv).trans (Fin.le_iff_val_le_val.1 hvw))
  have hr (j : ℕ) : onesBelow (f ∘ Fin.rev) j = min n (min j k) := by
    rw [onesBelow, ← Fin.card_filter_val_lt]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, Fin.val_rev, f,
      decide_eq_true_eq]
    omega
  refine monotone_of_onesBelow_le (z := c.apply (f ∘ Fin.rev)) ?_
    (hc.onesBelow_apply_le fun j => ?_) ?_
  · rw [apply_comp_of_monotone hf]
    exact hf.comp h
  · rw [hr]
    have h₁ : onesBelow x j ≤ min n j := by
      refine (card_le_card fun i hi => ?_).trans_eq Fin.card_filter_val_lt
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.1
    have h₂ : onesBelow x j ≤ k := card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact ⟨i.isLt, hi.2⟩
    omega
  · rw [hc.onesBelow_apply, hc.onesBelow_apply, hr]
    omega

end IsPrimitive

end ComparatorNetwork

end TauCeti
