/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Combinatorics.SimpleGraph.Ends.Basic
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# The Cayley graph of a free group

In the Cayley graph of a free group for the free generators, the edges are described by reduced
words: two elements are adjacent exactly when the reduced word of one of them is the reduced word
of the other followed by one letter. So the elements whose reduced words begin with `ws`, for a
reduced word `w` and a letter `s`, are separated from all others by the vertex `w`. The set of
generators may be infinite.

## Main results

* `FreeGroup.mulCayley_range_of_adj_iff`: adjacency in terms of reduced words.
* `FreeGroup.append_prefix_toWord_iff_of_mem_componentCompl`: in a component outside a set that
  contains `w`, either all reduced words begin with `ws` or none does.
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
    · have ha : mk [(a, false)] = (of a)⁻¹ := (inv_mk_singleton (a, true)).symm
      exact .inr (by rw [hy, ha, inv_mul_cancel_right])
    · exact .inl hy.symm
  refine ⟨fun h ↦ ?_, fun ⟨s, h⟩ ↦ h.elim hadj fun h ↦ (hadj h).symm⟩
  obtain ⟨-, _, ⟨a, rfl⟩, rfl | rfl⟩ := (mulCayley_adj' _ _ _).1 h
  · exact key x a
  · exact (key y a).imp fun _ ↦ Or.symm

/-- Let `w` be an element of `K` and `s` a letter. For a vertex of the Cayley graph of the free
generators, whether its reduced word begins with that of `w` followed by `s` depends only on the
component of the vertex outside `K`. -/
theorem append_prefix_toWord_iff_of_mem_componentCompl {K : Set (FreeGroup α)} {w : FreeGroup α}
    (hw : w ∈ K) (s : α × Bool)
    {C : (mulCayley (Set.range (of : α → FreeGroup α))).ComponentCompl K} {x y : FreeGroup α}
    (hx : x ∈ C) (hy : y ∈ C) : w.toWord ++ [s] <+: x.toWord ↔ w.toWord ++ [s] <+: y.toWord := by
  have hword {x : FreeGroup α} (hx : x ∉ K) (t : α × Bool) :
      w.toWord ++ [s] ≠ x.toWord ++ [t] := fun h ↦
    hx (toWord_injective (List.append_inj_left' h rfl) ▸ hw)
  let f : (mulCayley (Set.range (of : α → FreeGroup α))).ComponentCompl K → Prop :=
    ComponentCompl.lift (fun x _ ↦ w.toWord ++ [s] <+: x.toWord) fun x y hx hy hxy ↦ by
      obtain ⟨t, ht | ht⟩ := mulCayley_range_of_adj_iff.1 hxy
      · rw [ht, List.prefix_concat_iff, or_iff_right (hword hx t)]
      · rw [ht, List.prefix_concat_iff, or_iff_right (hword hy t)]
  obtain ⟨hx, rfl⟩ := ComponentCompl.mem_supp_iff.1 hx
  obtain ⟨hy, h⟩ := ComponentCompl.mem_supp_iff.1 hy
  simpa only [f, ComponentCompl.lift_mk, eq_iff_iff] using congrArg f h.symm

end FreeGroup
