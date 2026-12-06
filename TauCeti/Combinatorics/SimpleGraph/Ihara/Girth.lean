/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.Combinatorics.SimpleGraph.Hashimoto

/-!
# Girth from closed non-backtracking walks

The first positive length with a nonzero closed non-backtracking walk count is
the girth. Every positive-length count vanishes for a forest.

Axiom Math’s Tutte cage example gives a statement reference for passing from
non-backtracking counts to a girth bound. See `cycle_length_ge` in
[CFSG-applications](https://github.com/AxiomMath/CFSG-applications/blob/3e9c51c6670343c4a740818fa1027f5fe3252b7b/conditional/CFSGOutside/VanDamHaemers/GirthSpec.lean#L99-L138).

* `SimpleGraph.Walk.IsCycle.isNonBacktrackingCycle` compares cycles with the walks counted.
* `SimpleGraph.Walk.egirth_le_length_of_isChain_darts` gives the length bound.
* `SimpleGraph.egirth_le_iff_exists_closedNonBacktrackingCount_pos` detects girth.
* `SimpleGraph.isAcyclic_iff_closedNonBacktrackingCount_eq_zero` characterizes forests.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace Walk

private theorem isPath_or_exists_isCycle_of_isChain_edges {u v : V} (p : G.Walk u v)
    (h : p.edges.IsChain (· ≠ ·)) :
    p.IsPath ∨ ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length ≤ p.length := by
  classical
  induction p with
  | nil => exact Or.inl (by simp)
  | @cons a b c e q ih =>
    have hcc := List.isChain_cons.mp (edges_cons _ _ ▸ h)
    rcases ih hcc.2 with hq | ⟨v, w, hw, hlen⟩
    · by_cases ha : a ∈ q.support
      · right
        have hqnil : ¬q.Nil := by
          intro hnil
          exact e.ne (by simpa [nil_iff_support_eq.mp hnil] using ha)
        have hne : q.takeUntil a ha ≠ e.symm.toWalk := by
          intro he
          have hsnd : q.snd = a := by
            rw [← snd_takeUntil e.ne q ha, he]
            rfl
          apply hcc.1 s(a, b) _ rfl
          rw [← q.cons_tail_eq hqnil]
          simp [hsnd, Sym2.eq_swap]
        obtain ⟨v, _, _, w, hw, hlen⟩ :=
          (hq.takeUntil ha).exists_isCycle_length_le_add_of_ne (by simp [e.ne.symm]) hne
        exact ⟨v, w, hw, hlen.trans (by
          simpa using Nat.add_le_add_right (q.length_takeUntil_le_length ha) 1)⟩
      · exact Or.inl ((cons_isPath_iff e q).mpr ⟨hq, ha⟩)
    · exact Or.inr ⟨v, w, hw, hlen.trans (by simp)⟩

/-- A nonempty closed walk without immediate backtracking has length at least the girth. -/
theorem egirth_le_length_of_isChain_darts {u : V} {p : G.Walk u u}
    (h : p.darts.IsChain (fun d d' => d' ≠ d.symm)) (hp : ¬p.Nil) : G.egirth ≤ p.length := by
  rcases p.isPath_or_exists_isCycle_of_isChain_edges (p.isChain_ne_edges_iff.mpr h) with
    hpath | ⟨a, w, hw, hlen⟩
  · exact (hp (isPath_iff_nil.mp hpath)).elim
  · exact hw.egirth_le_length.trans (by exact_mod_cast hlen)

end Walk

section Count

variable (G) [Finite G.Dart]

/-- The girth is at most `m` exactly when some positive length up to `m` has a nonzero
closed non-backtracking walk count. -/
theorem egirth_le_iff_exists_closedNonBacktrackingCount_pos {m : ℕ} :
    G.egirth ≤ m ↔ ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ 0 < G.closedNonBacktrackingCount k := by
  constructor
  · intro hm
    have hn : ¬G.IsAcyclic := by
      intro h
      simp [h.egirth_eq_top] at hm
    obtain ⟨u, p, hp, he⟩ := exists_egirth_eq_length.mpr hn
    rw [he] at hm
    have hp' : 0 < p.length := by have := hp.three_le_length; omega
    exact ⟨p.length, hp', by exact_mod_cast hm,
      (G.closedNonBacktrackingCount_pos_iff hp').mpr ⟨u, p, rfl, hp.isNonBacktrackingCycle⟩⟩
  · rintro ⟨k, hk, hkm, hc⟩
    obtain ⟨u, p, hlen, hp⟩ := (G.closedNonBacktrackingCount_pos_iff hk).mp hc
    have hnil : ¬p.Nil := p.not_nil_iff_lt_length.mpr (hlen ▸ hk)
    exact (Walk.egirth_le_length_of_isChain_darts (p.isNonBacktrackingCycle_iff.mp hp).1 hnil).trans
      (by rw [hlen]; exact_mod_cast hkm)

/-- A finite graph is a forest exactly when all positive-length counts vanish. -/
theorem isAcyclic_iff_closedNonBacktrackingCount_eq_zero :
    G.IsAcyclic ↔ ∀ m : ℕ, 0 < m → G.closedNonBacktrackingCount m = 0 := by
  constructor
  · exact fun h _ hm => h.closedNonBacktrackingCount_eq_zero hm
  · intro h
    by_contra hn
    obtain ⟨u, p, hp, _⟩ := exists_egirth_eq_length.mpr hn
    have hlen : 0 < p.length := by have := hp.three_le_length; omega
    have hpos := (G.closedNonBacktrackingCount_pos_iff hlen).mpr
      ⟨u, p, rfl, hp.isNonBacktrackingCycle⟩
    exact hpos.ne' (h p.length hlen)

end Count

end SimpleGraph
