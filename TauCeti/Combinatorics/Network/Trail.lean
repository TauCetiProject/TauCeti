/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Walk
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# Longest directed trails

A trail is a walk with no repeated arrow. When there are finitely many arrows and at least
one vertex, there is a longest trail, allowing both endpoints to vary. Its endpoint has no
unused outgoing arrow. These facts provide the maximality argument in Euler's criterion.
-/

public section

namespace TauCeti.ArrowWalk

variable {V : Type*} {Q : V → V → Type*}

/-- A finite arrow family on a nonempty vertex type has a longest walk with no repeated arrow.
Both endpoints of competing walks may vary. -/
theorem exists_longest_nodup_arrows [Nonempty V] [Finite (Σ x y, Q x y)] :
    ∃ (s t : V) (p : ArrowWalk Q s t), p.arrows.Nodup ∧
      ∀ {x y : V} (q : ArrowWalk Q x y), q.arrows.Nodup → q.length ≤ p.length := by
  classical
  let := Fintype.ofFinite (Σ x y, Q x y)
  let P (n : ℕ) := ∃ (s t : V) (p : ArrowWalk Q s t), p.arrows.Nodup ∧ p.length = n
  have hzero : P 0 := ⟨Classical.arbitrary V, _, nil _, by simp, rfl⟩
  obtain ⟨s, t, p, hp, hlen⟩ := Nat.findGreatest_spec
    (Nat.zero_le (Fintype.card (Σ x y, Q x y))) hzero
  refine ⟨s, t, p, hp, fun q hq ↦ ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (by simpa using hq.length_le_card) ⟨_, _, q, hq, rfl⟩

/-- A trail of maximum length among trails starting at its source exhausts the outgoing
arrows at its endpoint. -/
theorem mem_arrows_of_forall_length_le {s t : V} (p : ArrowWalk Q s t)
    (hp : p.arrows.Nodup)
    (hmax : ∀ {x : V} (q : ArrowWalk Q s x), q.arrows.Nodup → q.length ≤ p.length)
    {x : V} (e : Q t x) : (⟨t, x, e⟩ : Σ x y, Q x y) ∈ p.arrows := by
  by_contra he
  have hle := hmax (p.cons e) (by simpa using List.Nodup.concat he hp)
  simp at hle

/-- A closed trail of maximum length among all trails exhausts the outgoing arrows at each
of its visited vertices. -/
theorem mem_arrows_of_mem_vertices_of_forall_length_le {s x y : V} (c : ArrowWalk Q s s)
    (hc : c.arrows.Nodup)
    (hmax : ∀ {u v : V} (p : ArrowWalk Q u v), p.arrows.Nodup → p.length ≤ c.length)
    (hx : x ∈ c.vertices) (e : Q x y) : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ c.arrows := by
  obtain ⟨p, q, rfl⟩ := @_root_.Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ c x hx
  rw [arrows_comp] at hc
  have hrot : (comp (Q := Q) q p).arrows.Nodup := by
    simpa only [arrows_comp] using List.nodup_append_comm.1 hc
  have he := (comp (Q := Q) q p).mem_arrows_of_forall_length_le hrot
    (fun r hr ↦ (hmax r hr).trans_eq (by simp [Nat.add_comm])) e
  simpa only [arrows_comp, List.mem_append, or_comm] using he

end TauCeti.ArrowWalk
