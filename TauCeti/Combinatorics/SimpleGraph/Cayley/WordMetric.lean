/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.Cayley.Basic
public import TauCeti.Geometry.Group.WordMetric.Basic

/-!
# Word length and Cayley graph distance

The vertex metric of a Cayley graph is the word metric (Drutu and Kapovich,
*Geometric Group Theory*, §7.9). For any generating family `P`, use
`Group.Generators.dist_cayleySimpleGraph` to rewrite the distance from `g` to `h` in
`SimpleGraph.mulCayley (Set.range P.val)` as `P.wordLength (g⁻¹ * h)`. This transfers
word-length bounds to Cayley graph distances.

The statement and name follow Dmitry Kaysin’s Mathlib PR #44853,
`Geometry/Group/CayleySimpleGraph.lean` at commit
`7f21d45c2cc1d1c41f4c8629af92fc64db16cf18` (statement reference only).
-/

public section

open SimpleGraph

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)

/-- Following the letters of a word costs at most one edge per letter. A letter equal
to the identity costs no edge. -/
@[to_additive /-- Following an additive word costs at most one edge
per letter. -/]
theorem dist_mul_wordProd_le (g : G) (l : List (ι × Bool)) :
    (mulCayley (Set.range P.val)).dist g (g * P.wordProd l) ≤ l.length := by
  have hc := (TauCeti.connected_mulCayley_iff _).2 P.closure_eq_top
  induction l generalizing g with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    let s := cond b (P.val i) (P.val i)⁻¹
    have hs : (mulCayley (Set.range P.val)).dist g (g * s) ≤ 1 := by
      by_cases h : g = g * s
      · simp only [← h, SimpleGraph.dist_self, zero_le]
      apply le_of_eq
      rw [dist_eq_one_iff_adj, mulCayley_adj']
      refine ⟨h, P.val i, Set.mem_range_self i, ?_⟩
      cases b <;> simp [s]
    rw [wordProd_cons, ← mul_assoc, List.length_cons, Nat.add_comm]
    exact hc.dist_triangle.trans (Nat.add_le_add hs (ih _))

/-- Cayley graph distance is the word length of the left quotient, for any generating
family, including infinite families. -/
@[to_additive /-- Additive Cayley graph distance is the word length of `-g + h`. -/]
theorem dist_cayleySimpleGraph (g h : G) :
    (mulCayley (Set.range P.val)).dist g h = P.wordLength (g⁻¹ * h) := by
  -- The independent proof compares a shortest word with the letters of a shortest walk.
  apply le_antisymm
  · obtain ⟨l, hl, he⟩ := P.exists_isGeodesic (g⁻¹ * h)
    simpa only [← hl.eq, he, mul_inv_cancel_left] using P.dist_mul_wordProd_le g l
  · have hc := (TauCeti.connected_mulCayley_iff _).2 P.closure_eq_top
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist g h
    obtain ⟨l, hl, hlen, he⟩ := TauCeti.exists_list_prod_of_walk_mulCayley p
    rw [← hp, ← hlen, he, inv_mul_cancel_left, ← one_mul l.length]
    apply P.wordLength_prod_le
    intro x hx
    rcases hl x hx with ⟨i, rfl⟩ | hinv
    · exact P.wordLength_val_le_one i
    · obtain ⟨i, hi⟩ := Set.mem_inv.mp hinv
      rw [← P.wordLength_inv x, ← hi]
      exact P.wordLength_val_le_one i

end Group.Generators
