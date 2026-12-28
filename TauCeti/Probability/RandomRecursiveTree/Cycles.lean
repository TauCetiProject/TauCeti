/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import TauCeti.GroupTheory.Perm.InsertAfter
public import TauCeti.Probability.RandomRecursiveTree.Branches
public import TauCeti.Probability.RandomRecursiveTree.Growth
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Recursive trees and permutations

A history of a growing recursive tree also grows a permutation. Start from the empty permutation;
at step `n` the new label `n` becomes a fixed point if the vertex `n + 1` is attached to the root,
and is inserted into a cycle immediately after the label `i` if the vertex `n + 1` is attached to
the vertex `i + 1`. This gives a permutation `h.cycles n` of `Fin n` for every `n`, and these
permutations are coupled: each one is the previous one with the new label inserted.

The first `n` entries of the history can be recovered from `h.cycles n`, and every permutation of
`Fin n` occurs, so recursive trees on `n + 1` vertices correspond bijectively to permutations of
`n` labels. The cycles of the permutation, fixed points included, are the root branches of the tree.
Under uniform attachment all recursive trees on `n + 1` vertices have the same probability, and so
`h.cycles n` is a uniformly distributed permutation.

## Main definitions

* `TauCeti.RandomRecursiveTree.History.cycles`: the permutation of `Fin n` grown by a history.

## Main results

* `TauCeti.RandomRecursiveTree.History.cycles_eq_cycles_iff`,
  `TauCeti.RandomRecursiveTree.History.cycles_surjective`: the first `n` entries of a history
  correspond bijectively to the permutations of `Fin n`.
* `TauCeti.RandomRecursiveTree.History.setoid_cycles`: **the cycles are the root branches**.
* `TauCeti.RandomRecursiveTree.History.sameCycle_cycles_iff_reachable`: the cycles are the connected
  components of the tree without its root.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.measureReal_setOf_cycles_eq`,
  `TauCeti.RandomRecursiveTree.History.FollowsGrowth.hasLaw_cycles`: **under uniform attachment
  the permutation is uniform**.

## References

* M. Drmota, *Random Trees. An Interplay between Combinatorics and Probability*, Springer, 2009,
  §6.1.1.
* N. Curien, *A random walk among random graphs*, version 1 (2024), §10.1.1.
-/

public section

open Equiv MeasureTheory ProbabilityTheory

namespace TauCeti.RandomRecursiveTree.History

variable {g h : History} {n : ℕ}

/-! ### The permutation of a history -/

/-- The permutation of `Fin n` grown by a history `h`. The label `n` is inserted at step `n`: as a
fixed point if `h n = 0`, and immediately after the label `i` if `h n = i + 1`. -/
def cycles (h : History) : (n : ℕ) → Perm (Fin n)
  | 0 => 1
  | n + 1 => (h.cycles n).insertAfter (finSuccEquiv n (h n))

/-- The permutation process inserts the label `n` at step `n`. -/
theorem cycles_succ (h : History) (n : ℕ) :
    h.cycles (n + 1) = (h.cycles n).insertAfter (finSuccEquiv n (h n)) := (rfl)

/-- A vertex attached to the root gives a fixed point. -/
theorem cycles_succ_of_eq_zero (hn : h n = 0) :
    h.cycles (n + 1) = (h.cycles n).insertAfter none := by
  rw [cycles_succ, hn, finSuccEquiv_zero]

/-- A vertex attached to `i + 1` is inserted immediately after the label `i`. -/
theorem cycles_succ_of_eq_succ {i : Fin n} (hn : h n = i.succ) :
    h.cycles (n + 1) = (h.cycles n).insertAfter (some i) := by
  rw [cycles_succ, hn, finSuccEquiv_succ]

/-- **The permutation determines the history.** Two histories give the same permutation of `Fin n`
exactly when their first `n` entries agree. -/
theorem cycles_eq_cycles_iff : g.cycles n = h.cycles n ↔ ∀ k < n, g k = h k := by
  induction n with
  | zero => simp [Subsingleton.elim (g.cycles 0) (h.cycles 0)]
  | succ n ih =>
    simp only [cycles_succ, Perm.insertAfter_inj, ih, EmbeddingLike.apply_eq_iff_eq,
      Nat.forall_lt_succ_right]

/-- The histories with a given permutation of `Fin n` form a stem of length `n`. -/
theorem setOf_cycles_eq_cycles (n : ℕ) (h : History) :
    {g : History | g.cycles n = h.cycles n} = stem n h := by
  ext g
  simp [cycles_eq_cycles_iff]

/-- **Every permutation is grown by a history.** -/
theorem cycles_surjective (n : ℕ) : Function.Surjective fun h : History ↦ h.cycles n := by
  induction n with
  | zero => exact fun σ ↦ ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro ρ
    obtain ⟨σ, p, rfl⟩ := Perm.exists_insertAfter_eq ρ
    obtain ⟨h, rfl⟩ := ih σ
    refine ⟨Function.update h n ((finSuccEquiv n).symm p), ?_⟩
    have hn : cycles (Function.update h n ((finSuccEquiv n).symm p)) n = h.cycles n :=
      cycles_eq_cycles_iff.mpr fun k hk ↦ Function.update_of_ne hk.ne _ _
    simp [cycles_succ, hn]

/-- The permutation of `Fin n` depends only on the first `n` entries of the history. -/
theorem dependsOn_cycles (n : ℕ) : DependsOn (fun h : History ↦ h.cycles n) (Set.Iio n) :=
  fun _ _ hgh ↦ cycles_eq_cycles_iff.mpr hgh

/-- The permutation of `Fin n` is a measurable function of the history. -/
theorem measurable_cycles [MeasurableSpace (Perm (Fin n))] :
    Measurable fun h : History ↦ h.cycles n :=
  (dependsOn_cycles n).measurable (Set.finite_Iio n)

/-! ### Cycles and root branches -/

/-- Two labels lie in the same cycle of the permutation exactly when they lie in the same root
branch of the tree. -/
@[simp]
theorem sameCycle_cycles_iff {i j : Fin n} : (h.cycles n).SameCycle i j ↔ h.branches i j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    -- The new label is in the cycle, and in the branch, of the label it was inserted after.
    have hlast (j : Fin n) : (h.cycles (n + 1)).SameCycle (Fin.last n) j.castSucc ↔
        h.branches n j := by
      rw [cycles_succ, Perm.sameCycle_insertAfter_last_iff, branches_left_iff j.isLt]
      cases hn : h n using Fin.cases with
      | zero => simp
      | succ k => simp [ih]
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact iff_of_true (.refl _ _) (h.branches.refl _)
      | cast j => simpa using hlast j
    | cast i =>
      cases j using Fin.lastCases with
      | last => rw [Perm.sameCycle_comm, hlast, Setoid.comm']; simp
      | cast j => simp [cycles_succ, ih]

/-- **The cycles are the root branches.** The partition of `Fin n` into the cycles of the
permutation, fixed points included, is the restriction of the partition into root branches. -/
theorem setoid_cycles (h : History) (n : ℕ) :
    Perm.SameCycle.setoid (h.cycles n) = h.branches.comap Fin.val :=
  Setoid.ext fun _ _ ↦ sameCycle_cycles_iff

/-- Two labels lie in the same cycle of the permutation exactly when a path that avoids the root
joins their vertices in the tree. -/
theorem sameCycle_cycles_iff_reachable {i j : Fin n} :
    (h.cycles n).SameCycle i j ↔ ((h.tree n).comap Fin.succ).Reachable i j := by
  rw [sameCycle_cycles_iff, reachable_comap_succ_tree_iff]

/-! ### Uniform attachment -/

variable {μ : Measure History} [IsProbabilityMeasure μ]

/-- **Under uniform attachment every permutation of `n` labels has probability `1 / n!`.** -/
theorem FollowsGrowth.measureReal_setOf_cycles_eq (hμ : FollowsGrowth μ 0 1) (σ : Perm (Fin n)) :
    μ.real {h | h.cycles n = σ} = ((n.factorial : ℕ) : ℝ)⁻¹ := by
  obtain ⟨h, rfl⟩ := cycles_surjective n σ
  rw [setOf_cycles_eq_cycles, hμ.measureReal_stem_eq_inv_factorial]

/-- **Under uniform attachment the permutation is uniformly distributed.** -/
theorem FollowsGrowth.hasLaw_cycles [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] (hμ : FollowsGrowth μ 0 1) :
    HasLaw (fun h : History ↦ h.cycles n) (uniformOn Set.univ) μ := by
  refine ⟨measurable_cycles.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Perm (Fin n)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine ext_iff_measureReal_singleton.mpr fun σ ↦ ?_
  rw [map_measureReal_apply measurable_cycles (measurableSet_singleton σ)]
  refine (hμ.measureReal_setOf_cycles_eq σ).trans ?_
  simp [Fintype.card_perm]

end TauCeti.RandomRecursiveTree.History
