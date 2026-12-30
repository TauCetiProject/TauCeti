/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Nth
public import TauCeti.Computability.TuringDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Counting and `Nat.nth`-indexed images relative to an oracle

Given a set `S : Set ℕ`, its counting function `n ↦ Nat.count (· ∈ S) n` is computable in `S` by
summing the indicator function over `List.range n`. Reindexing a set `H : Set ℕ` along the
principal enumeration `Nat.nth (· ∈ S)` preserves Turing reducibility to any oracle computing
both `S` and `H`: if `S` is finite the image is contained in the finite set `insert 0 S`, and if
`S` is infinite then `x ∈ Nat.nth (· ∈ S) '' H` holds exactly when `x ∈ S` and
`Nat.count (· ∈ S) x ∈ H`.

These results live outside `TauCeti.Computability.TuringDegree` so that core computability files
do not inherit the public import of `Mathlib.Data.Nat.Nth`.

## Main results

* `Set.computableIn_count_mem`: `Nat.count (· ∈ S)` is computable in `S.oracle`.
* `TuringReducible.image_nth`: if `S, H ≤_T g`, then `Nat.nth (· ∈ S) '' H ≤_T g`.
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
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.count_eq_card_filter_range]
  simp [Set.indicator_apply, Finset.sum_boole]

/-- If `S` and `H` are Turing reducible to an oracle `g`, then the `S`-indexed image
`Nat.nth (· ∈ S) '' H` is Turing reducible to `g`. -/
theorem TuringReducible.image_nth {S H : Set ℕ} {g : ℕ →. ℕ}
    (hSg : TuringReducible S.oracle g) (hHg : TuringReducible H.oracle g) :
    TuringReducible (Nat.nth (· ∈ S) '' H).oracle g := by
  classical
  rcases S.finite_or_infinite with hfin | hS
  · have hsub : Nat.nth (· ∈ S) '' H ⊆ insert 0 S := by
      rintro _ ⟨n, -, rfl⟩
      by_cases hlt : n < hfin.toFinset.card
      · exact Or.inr (Nat.nth_mem_of_lt_card hfin hlt)
      · exact Or.inl (Nat.nth_of_card_le hfin (Nat.le_of_not_lt hlt))
    exact ((hfin.insert 0).subset hsub).computablePred.oracle_turingReducible g
  · have hcount : ComputableIn {g} fun x : ℕ => Nat.count (· ∈ S) x :=
      S.computableIn_count_mem.subst (by simpa using hSg)
    have hpre : TuringReducible (Nat.count (· ∈ S) ⁻¹' H).oracle g :=
      (Set.turingReducible_iff_computableIn_decide_mem _ g).2
        (((H.turingReducible_iff_computableIn_decide_mem g).1 hHg).comp hcount)
    have hli : Function.LeftInverse (Nat.count (· ∈ S)) (Nat.nth (· ∈ S)) :=
      Nat.count_nth_of_infinite hS
    rw [hli.image_eq H, Nat.range_nth_of_infinite (p := (· ∈ S)) hS]
    exact hSg.inter_oracle hpre
