/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Nth
public import TauCeti.Computability.TuringDegree
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.RecursiveIn

/-!
# Counting and `Nat.nth`-indexed images relative to an oracle

Given a set `S : Set ℕ`, its counting function `n ↦ Nat.count (· ∈ S) n` is computable in `S` by
summing the indicator function over `List.range n`. When `S` is infinite, reindexing a set
`H : Set ℕ` along the principal enumeration `Nat.nth (· ∈ S)` preserves Turing reducibility to any
oracle computing both `S` and `H`, since `x ∈ Nat.nth (· ∈ S) '' H` holds exactly when `x ∈ S` and
`Nat.count (· ∈ S) x ∈ H`.

These results live outside `TauCeti.Computability.TuringDegree` so that core computability files
do not inherit the public import of `Mathlib.Data.Nat.Nth`.

## Main results

* `Set.computableIn_count_mem`: `Nat.count (· ∈ S)` is computable in `S.oracle`.
* `Set.Infinite.turingReducible_image_nth`: if `S` is infinite and `S, H ≤_T g`, then
  `Nat.nth (· ∈ S) '' H ≤_T g`.
-/

public section

/-- The counting function `n ↦ Nat.count (· ∈ S) n` is computable in `S`. -/
theorem Set.computableIn_count_mem (S : Set ℕ) [DecidablePred (· ∈ S)] :
    ComputableIn {S.oracle} fun n : ℕ => Nat.count (· ∈ S) n := by
  have hind : ComputableIn₂ {S.oracle} fun (_ : ℕ) (i : ℕ) => S.indicator (1 : ℕ → ℕ) i :=
    S.computableIn_indicator.comp ComputableIn.snd
  have hsum : ComputableIn {S.oracle} fun n : ℕ =>
      ((List.range n).map (S.indicator 1)).sum :=
    (Primrec.list_sum Primrec.id).computableIn.comp
      (hind.list_range_map.comp (ComputableIn.id.pair ComputableIn.id))
  refine hsum.of_eq fun n => congrArg Part.some ?_
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Nat.count_succ]
    by_cases hn : n ∈ S <;> simp [hn]

/-- If `S` is infinite and both `S` and `H` are Turing reducible to an oracle `g`, then the
`S`-indexed image `Nat.nth (· ∈ S) '' H` is Turing reducible to `g`. -/
theorem Set.Infinite.turingReducible_image_nth {S H : Set ℕ} {g : ℕ →. ℕ} (hS : S.Infinite)
    (hSg : TuringReducible S.oracle g) (hHg : TuringReducible H.oracle g) :
    TuringReducible (Nat.nth (· ∈ S) '' H).oracle g := by
  classical
  have hcount : ComputableIn {g} fun x : ℕ => Nat.count (· ∈ S) x :=
    S.computableIn_count_mem.subst (by simpa using hSg)
  have hmemS : ComputableIn {g} fun x : ℕ => decide (x ∈ S) :=
    (S.turingReducible_iff_computableIn_decide_mem g).1 hSg
  have hmemH : ComputableIn {g} fun x : ℕ => decide (Nat.count (· ∈ S) x ∈ H) :=
    ((H.turingReducible_iff_computableIn_decide_mem g).1 hHg).comp hcount
  refine (Set.turingReducible_iff_computableIn_decide_mem _ g).2
    ((Primrec.and.computableIn.comp (hmemS.pair hmemH)).of_eq fun x =>
      congrArg Part.some (Bool.eq_iff_iff.2 ?_))
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hxS, hxH⟩
    exact ⟨Nat.count (· ∈ S) x, hxH, Nat.nth_count hxS⟩
  · rintro ⟨n, hnH, rfl⟩
    exact ⟨Nat.nth_mem_of_infinite hS n,
      by rwa [Nat.count_nth_of_infinite (p := (· ∈ S)) hS n]⟩
