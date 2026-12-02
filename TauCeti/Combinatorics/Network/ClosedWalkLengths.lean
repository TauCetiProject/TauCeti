/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Nat

/-!
# Lengths of closed directed walks

The length of every closed walk is a sum of directed cycle lengths. Consequently, divisibility
of all directed cycle lengths implies divisibility of all closed walk lengths. A directed cycle
also gives an injective cyclic family of vertices indexed by its length.
-/

public section

namespace TauCeti.ArrowWalk

universe u v

variable {V : Type u} {Q : V → V → Type v}

/-- The length of a closed walk is a sum of lengths of directed cycles.
The empty closed walk is represented by the empty sum. -/
theorem exists_cycle_lengths_sum {a : V} (p : ArrowWalk Q a a) :
    ∃ lengths : List ℕ, lengths.sum = p.length ∧
      ∀ n ∈ lengths, ∃ (b : V) (q : ArrowWalk Q b b), q.IsCycle ∧ q.length = n := by
  suffices ∀ n, ∀ (a : V) (p : ArrowWalk Q a a), p.length = n →
      ∃ lengths : List ℕ, lengths.sum = p.length ∧
        ∀ k ∈ lengths, ∃ (b : V) (q : ArrowWalk Q b b), q.IsCycle ∧ q.length = k from
    this p.length a p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a p hn
    classical
    cases p with
    | nil => exact ⟨[], by simp, by simp⟩
    | @cons b c p e =>
      -- The path constructor exposes its quiver instance; recover the explicit arrow family.
      change Q b a at e
      by_cases hp : IsPath (Q := Q) p
      · exact ⟨[(cons (Q := Q) p e).length], by simp,
          by simpa using ⟨a, cons (Q := Q) p e, hp.isCycle_cons e, rfl⟩⟩
      -- Split the prefix so that the residual closed walk retains the final arrow.
      obtain ⟨c, q, r, s, hr, heq⟩ := exists_eq_comp_comp_of_not_isPath (Q := Q) (p := p) hp
      subst p
      have hlen : ((q.comp s).cons e).length + r.length = n := by
        simp only [length, Quiver.Path.length_cons, Quiver.Path.length_comp] at hn ⊢
        omega
      have hrn : r.length < n := by
        simp only [length, Quiver.Path.length_cons, Quiver.Path.length_comp] at hn ⊢
        omega
      have hsn : ((q.comp s).cons e).length < n := by omega
      obtain ⟨ls, hls, hcs⟩ := ih _ hrn c r rfl
      obtain ⟨lt, hlt, hct⟩ := ih _ hsn a ((q.comp s).cons e) rfl
      refine ⟨ls ++ lt, ?_, ?_⟩
      · simp only [List.sum_append, hls, hlt, length, Quiver.Path.length_cons,
          Quiver.Path.length_comp]
        omega
      · simpa only [List.mem_append, or_imp, forall_and] using And.intro hcs hct

/-- A number dividing every directed cycle length divides every closed walk length. -/
theorem dvd_length_of_dvd_cycle_lengths {a : V} (p : ArrowWalk Q a a) {d : ℕ}
    (hd : ∀ (b : V) (q : ArrowWalk Q b b), q.IsCycle → d ∣ q.length) : d ∣ p.length := by
  obtain ⟨lengths, hsum, hcycles⟩ := p.exists_cycle_lengths_sum
  rw [← hsum]
  apply List.dvd_sum
  intro n hn
  obtain ⟨b, q, hq, rfl⟩ := hcycles n hn
  exact hd b q hq

/-- A directed cycle gives an injective cyclic vertex family of the same length. -/
theorem IsCycle.exists_injective_finRotate {a : V} {p : ArrowWalk Q a a} (hp : p.IsCycle) :
    ∃ c : Fin p.length → V, Function.Injective c ∧
      ∀ t, Nonempty (Q (c t) (c (finRotate p.length t))) := by
  obtain ⟨hpos, hnodup⟩ := (isCycle_def p).mp hp
  have hlen : p.vertices.tail.length = p.length := by
    simp [vertices, length]
  let c : Fin p.length → V := fun i => p.vertices.tail[i.val]'(hlen.symm ▸ i.isLt)
  refine ⟨c, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact (hnodup.getElem_inj_iff (hi := hlen.symm ▸ i.isLt)
      (hj := hlen.symm ▸ j.isLt)).mp hij
  · intro t
    have : NeZero p.length := ⟨Nat.ne_of_gt hpos⟩
    have hr : (finRotate p.length t).val = (t.val + 1) % p.length := by
      simp [finRotate_apply, Fin.val_add]
    by_cases ht : t.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt ht] at hr
      have h := List.isChain_iff_getElem.mp p.isChain_vertices (t.val + 1)
        (by simp [vertices, length]; omega)
      simpa only [c, List.getElem_tail, hr] using h
    · have ht' : t.val + 1 = p.length := by omega
      rw [ht', Nat.mod_self] at hr
      have ha : p.vertices[t.val + 1]'(by simp [vertices, length]) = a := by
        simpa only [vertices, Quiver.Path.vertices_length, Nat.add_sub_cancel,
          Quiver.Path.vertices_getLast, ht'] using
          List.getElem_length_sub_one_eq_getLast (by simp [vertices] :
            p.vertices.length - 1 < p.vertices.length)
      have h := List.isChain_iff_getElem.mp p.isChain_vertices 0
        (by simp [vertices]; omega)
      simpa only [c, List.getElem_tail, hr, ha, vertices,
        Quiver.Path.getElem_vertices_zero, Nat.zero_add] using h

end TauCeti.ArrowWalk
