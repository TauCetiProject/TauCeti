/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ComparatorNetwork.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log

/-!
# Depth and input dependencies of comparator networks

The depth of a wire starts at zero. A comparator raises the depths of its two wires to one
more than their maximum; the depth of a network is the maximum final wire depth. This counts
the longest chain of comparators sharing wires, including comparators joining a wire to itself.

The set `inputWires c k` records the input wires connected to output wire `k` through the
comparators. Agreement on this set suffices for agreement of the output on `k`, and its
cardinality is at most `2 ^ c.wireDepth k`. A Boolean sorting network must allow every input
wire to influence output wire zero, so its depth is at least `Nat.clog 2 n`.
-/

public section

namespace TauCeti.ComparatorNetwork

variable {n : ℕ}

/-- The depths of the wires after all comparators have acted. Both wires of each comparator
receive one more than their previous maximum depth, and all other depths stay unchanged. -/
def wireDepth (c : ComparatorNetwork n) : Fin n → ℕ :=
  c.foldl (fun d p k => if k = p.1 ∨ k = p.2 then max (d p.1) (d p.2) + 1 else d k)
    (fun _ => 0)

/-- Every wire of the empty network has depth zero. -/
@[simp]
theorem wireDepth_nil (k : Fin n) : wireDepth ([] : ComparatorNetwork n) k = 0 :=
  (rfl)

/-- Appending one comparator updates exactly its two wire depths. -/
@[simp]
theorem wireDepth_append_singleton (c : ComparatorNetwork n) (p : Fin n × Fin n) (k : Fin n) :
    (c ++ [p]).wireDepth k =
      if k = p.1 ∨ k = p.2 then max (wireDepth c p.1) (wireDepth c p.2) + 1
      else c.wireDepth k := by
  simp [wireDepth, List.foldl_append]

/-- The depth of a network is its maximum final wire depth, or zero if there are no wires. -/
def depth (c : ComparatorNetwork n) : ℕ := Finset.univ.sup c.wireDepth

/-- The depth of the empty network is zero. -/
@[simp]
theorem depth_nil : depth ([] : ComparatorNetwork n) = 0 :=
   Nat.eq_zero_of_le_zero (Finset.sup_le fun k _ => by simp)

/-- A network has depth at most `d` exactly when every wire does. -/
theorem depth_le_iff (c : ComparatorNetwork n) (d : ℕ) :
    c.depth ≤ d ↔ ∀ k, c.wireDepth k ≤ d := by
  simp [depth, Finset.sup_le_iff]

/-- Every wire depth is bounded by the network depth. -/
theorem wireDepth_le_depth (c : ComparatorNetwork n) (k : Fin n) :
    c.wireDepth k ≤ c.depth :=
  Finset.le_sup (Finset.mem_univ k)

/-- Further comparators do not lower the depth of a wire: if the list `c` is a prefix of `c'`, every
wire has at most the depth in `c` that it has in `c'`. -/
theorem wireDepth_le_of_prefix {c c' : ComparatorNetwork n} (h : c <+: c') (k : Fin n) :
    c.wireDepth k ≤ c'.wireDepth k := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton t p ih =>
    rw [← List.append_assoc, wireDepth_append_singleton]
    split_ifs with h
    · rcases h with rfl | rfl <;> omega
    · exact ih

/-- Appending a comparator takes the maximum of the old network depth and the new depths
of the comparator's two wires. -/
@[simp]
theorem depth_append_singleton (c : ComparatorNetwork n) (p : Fin n × Fin n) :
    (c ++ [p]).depth = max c.depth (max (c.wireDepth p.1) (c.wireDepth p.2) + 1) := by
  apply le_antisymm
  · apply (depth_le_iff _ _).2
    intro k
    simp only [wireDepth_append_singleton]
    split
    · exact le_max_right _ _
    · exact (wireDepth_le_depth c k).trans (le_max_left _ _)
  · apply max_le
    · apply (depth_le_iff _ _).2
      intro k
      exact (wireDepth_le_of_prefix (List.prefix_append c [p]) k).trans (wireDepth_le_depth _ _)
    · simpa using wireDepth_le_depth (c ++ [p]) p.1

/-- A single comparator has depth one, including when its wires coincide. -/
@[simp]
theorem depth_singleton (p : Fin n × Fin n) : depth [p] = 1 := by
  simpa using depth_append_singleton [] p

/-- The input wires connected to a given output wire through the comparators. These are
structural dependencies: some may have no effect on the output for a particular input. -/
def inputWires (c : ComparatorNetwork n) : Fin n → Finset (Fin n) :=
  c.foldl (fun s p k => if k = p.1 ∨ k = p.2 then s p.1 ∪ s p.2 else s k)
    (fun k => {k})

/-- An output wire of the empty network depends only on itself. -/
@[simp]
theorem inputWires_nil (k : Fin n) : inputWires ([] : ComparatorNetwork n) k = {k} :=
  (rfl)

/-- A comparator merges the input dependencies of its two wires. -/
@[simp]
theorem inputWires_append_singleton (c : ComparatorNetwork n) (p : Fin n × Fin n) (k : Fin n) :
    (c ++ [p]).inputWires k =
      if k = p.1 ∨ k = p.2 then inputWires c p.1 ∪ inputWires c p.2 else c.inputWires k := by
  simp [inputWires, List.foldl_append]

/-- A wire at depth `d` has at most `2 ^ d` structural input dependencies. -/
theorem card_inputWires_le_two_pow_wireDepth (c : ComparatorNetwork n) (k : Fin n) :
    (c.inputWires k).card ≤ 2 ^ c.wireDepth k := by
  induction c using List.reverseRecOn generalizing k with
  | nil => simp
  | append_singleton c p ih =>
    simp only [inputWires_append_singleton, wireDepth_append_singleton]
    split
    · calc
        (inputWires c p.1 ∪ inputWires c p.2).card ≤
            (inputWires c p.1).card + (inputWires c p.2).card := Finset.card_union_le ..
        _ ≤ 2 ^ wireDepth c p.1 + 2 ^ wireDepth c p.2 := Nat.add_le_add (ih _) (ih _)
        _ ≤ 2 ^ max (wireDepth c p.1) (wireDepth c p.2) +
            2 ^ max (wireDepth c p.1) (wireDepth c p.2) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
            (Nat.pow_le_pow_right (by decide) (le_max_right ..))
        _ = 2 ^ (max (wireDepth c p.1) (wireDepth c p.2) + 1) := by rw [pow_succ]; omega
    · exact ih k

/-- Inputs agreeing on the structural dependencies of a wire produce the same value there. -/
theorem apply_eq_of_eqOn_inputWires {β : Type*} [LinearOrder β] (c : ComparatorNetwork n)
    (k : Fin n) {x y : Fin n → β} (h : Set.EqOn x y (c.inputWires k)) :
    c.apply x k = c.apply y k := by
  induction c using List.reverseRecOn generalizing k with
  | nil => simpa using h (by simp : k ∈ inputWires [] k)
  | append_singleton c p ih =>
    simp only [apply_append, apply_cons, apply_nil, comparator_apply]
    by_cases h₁ : k = p.1
    · have h' : Set.EqOn x y (↑(inputWires c p.1) ∪ ↑(inputWires c p.2)) := by
        simpa [inputWires_append_singleton, h₁] using h
      simp [h₁, ih p.1 (h'.mono Set.subset_union_left),
        ih p.2 (h'.mono Set.subset_union_right)]
    · by_cases h₂ : k = p.2
      · have h' : Set.EqOn x y (↑(inputWires c p.1) ∪ ↑(inputWires c p.2)) := by
          simpa [inputWires_append_singleton, h₂] using h
        simp [h₂, ih p.1 (h'.mono Set.subset_union_left),
          ih p.2 (h'.mono Set.subset_union_right)]
      · simpa [h₁, h₂] using ih k (by simpa [h₁, h₂] using h)

/-- The depth cannot exceed the number of comparators. -/
theorem depth_le_length (c : ComparatorNetwork n) : c.depth ≤ c.length := by
  induction c using List.reverseRecOn with
  | nil => simp
  | append_singleton c p ih =>
    apply (depth_le_iff _ _).2
    intro k
    simp only [wireDepth_append_singleton, List.length_append, List.length_singleton]
    split
    · exact Nat.add_le_add_right
        (max_le ((wireDepth_le_depth c p.1).trans ih)
          ((wireDepth_le_depth c p.2).trans ih)) 1
    · exact ((wireDepth_le_depth c k).trans ih).trans (Nat.le_add_right _ _)

-- A Boolean witness used to test which inputs can influence the first output wire.
private theorem exists_false_apply (c : ComparatorNetwork n) (x : Fin n → Bool)
    (h : ∃ k, x k = false) : ∃ k, c.apply x k = false := by
  induction c generalizing x with
  | nil => simpa using h
  | cons p c ih =>
    simp only [apply_cons]
    apply ih
    obtain ⟨k, hk⟩ := h
    by_cases h₁ : k = p.1
    · exact ⟨p.1, by simp only [comparator_apply_fst]; simp [← h₁, hk]⟩
    · by_cases h₂ : k = p.2
      · exact ⟨p.1, by simp only [comparator_apply_fst]; simp [← h₂, hk]⟩
      · exact ⟨k, by simp [comparator_apply_of_ne h₁ h₂, hk]⟩

/-- Every input wire belongs to the structural dependencies of the first output wire of a
Boolean sorting network. A zero at any input position must be visible at this output. -/
theorem Sorts.inputWires_zero_eq_univ {c : ComparatorNetwork (n + 1)} (h : c.Sorts Bool) :
    c.inputWires 0 = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro k
  by_contra hk
  let x : Fin (n + 1) → Bool := Function.update (fun _ => true) k false
  have hx : ∃ j, c.apply x j = false :=
    exists_false_apply c x ⟨k, Function.update_self ..⟩
  obtain ⟨j, hj⟩ := hx
  have hzero : c.apply x 0 = false := by
    exact le_antisymm (by simpa [hj] using (sorts_iff.1 h) x (Fin.zero_le j))
      (Bool.false_le _)
  have hconst : c.apply (fun _ => true) = (fun _ => true) := by
    simpa [Function.comp_def] using
      apply_comp_of_monotone (monotone_const : Monotone (fun _ : Bool => true)) c x
  have heq : Set.EqOn x (fun _ => true) (c.inputWires 0) := by
    intro i hi
    have hik : i ≠ k := by
      intro hik
      exact hk (hik ▸ hi)
    exact Function.update_of_ne hik ..
  have := apply_eq_of_eqOn_inputWires c 0 heq
  simp [hzero, hconst] at this

/-- A Boolean sorting network on `n` wires has depth at least `⌈log₂ n⌉`.
The conclusion also covers zero and one wire, and does not require standard comparators. -/
theorem clog_le_depth (c : ComparatorNetwork n) (h : c.Sorts Bool) :
    Nat.clog 2 n ≤ c.depth := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hcard := card_inputWires_le_two_pow_wireDepth c 0
    rw [h.inputWires_zero_eq_univ, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (Nat.pow_le_pow_right (by decide) (wireDepth_le_depth c 0))

-- Parallel comparators do not add their depths; the last comparator waits for both its inputs.
example : depth ([(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] : ComparatorNetwork 4) = 3 := by
  decide

-- Self-comparators change no values but still contribute to structural depth.
example : depth ([(0, 0), (0, 0)] : ComparatorNetwork 1) = 2 := by
  decide

end TauCeti.ComparatorNetwork
