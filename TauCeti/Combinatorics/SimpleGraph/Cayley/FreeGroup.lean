/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# The Cayley graph of a free group

In the Cayley graph of a free group for the free generators, the edges are described by reduced
words: two elements are adjacent exactly when the reduced word of one of them is the reduced word
of the other followed by one letter. The set of generators may be infinite.

## Main results

* `FreeGroup.mulCayley_range_of_adj_iff`: adjacency in terms of reduced words.
-/

public section

open SimpleGraph

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- Two elements of a free group are adjacent in the Cayley graph of the free generators exactly
when one reduced word is obtained from the other by appending a letter. -/
theorem mulCayley_range_of_adj_iff {x y : FreeGroup α} :
    (mulCayley (Set.range (of : α → FreeGroup α))).Adj x y ↔
      ∃ s, y.toWord = x.toWord ++ [s] ∨ x.toWord = y.toWord ++ [s] := by
  have key (x : FreeGroup α) (a : α) : ∃ s, (x * of a).toWord = x.toWord ++ [s] ∨
      x.toWord = (x * of a).toWord ++ [s] :=
    (toWord_mul_mk_eq_append_or_eq_append a true x).elim
      (fun h ↦ ⟨_, .inl h⟩) fun h ↦ ⟨_, .inr h⟩
  have hadj {x y : FreeGroup α} {s : α × Bool} (h : y.toWord = x.toWord ++ [s]) :
      (mulCayley (Set.range (of : α → FreeGroup α))).Adj x y := by
    have hy : y = x * mk [s] := by rw [← mk_toWord (x := y), h, ← mul_mk, mk_toWord]
    refine (mulCayley_adj' _ _ _).2 ⟨fun hxy ↦ by simp [hxy] at h, of s.1, ⟨s.1, rfl⟩, ?_⟩
    obtain ⟨a, _ | _⟩ := s
    · have ha : mk [(a, false)] = (of a)⁻¹ := by simp [of, inv_mk, invRev]
      exact .inr (by rw [hy, ha, inv_mul_cancel_right])
    · exact .inl hy.symm
  refine ⟨fun h ↦ ?_, fun ⟨s, h⟩ ↦ h.elim hadj fun h ↦ (hadj h).symm⟩
  obtain ⟨-, _, ⟨a, rfl⟩, rfl | rfl⟩ := (mulCayley_adj' _ _ _).1 h
  · exact key x a
  · exact (key y a).imp fun _ ↦ Or.symm

end FreeGroup
