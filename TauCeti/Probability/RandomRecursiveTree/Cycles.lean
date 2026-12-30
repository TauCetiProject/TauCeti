/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import TauCeti.GroupTheory.Perm.Cycle.Insert.After
public import TauCeti.Probability.RandomRecursiveTree.Branches
public import TauCeti.Probability.RandomRecursiveTree.Growth

/-!
# Recursive trees and permutations

A history of a growing recursive tree also grows a permutation. Start from the empty permutation;
at step `n` the new label `n` becomes a fixed point if the vertex `n + 1` is attached to the root,
and is inserted into a cycle immediately after the label `i` if the vertex `n + 1` is attached to
the vertex `i + 1`. This gives a permutation `h.cycleProcess n` of `Fin n` for every `n`, and these
permutations are coupled: each one is the previous one with the new label inserted.

The first `n` entries of the history can be recovered from `h.cycleProcess n`, and every permutation
of `Fin n` occurs, so recursive trees on `n + 1` vertices correspond bijectively to permutations of
`n` labels. The cycles of the permutation, fixed points included, are the root branches of the tree.
Under uniform attachment all recursive trees on `n + 1` vertices have the same probability, and so
`h.cycleProcess n` is a uniformly distributed permutation.

## Main definitions

* `TauCeti.RandomRecursiveTree.History.cycleProcess`: the permutation of `Fin n` grown by a history.

## Main results

* `TauCeti.RandomRecursiveTree.History.cycleProcess_eq_cycleProcess_iff`,
  `TauCeti.RandomRecursiveTree.History.cycleProcess_surjective`: the first `n` entries of a history
  correspond bijectively to the permutations of `Fin n`.
* `TauCeti.RandomRecursiveTree.History.sameCycleSetoid_cycleProcess`: **the cycles are the root
  branches**.
* `TauCeti.RandomRecursiveTree.History.sameCycle_cycleProcess_iff_reachable`: the cycles are
  the connected components of the tree without its root.
* `TauCeti.RandomRecursiveTree.History.FollowsGrowth.hasLaw_cycleProcess` and
`TauCeti.RandomRecursiveTree.History.FollowsGrowth.measureReal_setOf_cycleProcess_eq_inv_factorial`:
  **under uniform attachment the permutation is uniform**.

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
def cycleProcess (h : History) : (n : ℕ) → Perm (Fin n)
  | 0 => 1
  | n + 1 => (h.cycleProcess n).insertAfter (finSuccEquiv n (h n))

/-- The permutation process inserts the label `n` at step `n`. -/
theorem cycleProcess_succ (h : History) (n : ℕ) :
    h.cycleProcess (n + 1) = (h.cycleProcess n).insertAfter (finSuccEquiv n (h n)) := (rfl)

/-- A vertex attached to the root gives a fixed point. -/
theorem cycleProcess_succ_of_eq_zero (hn : h n = 0) :
    h.cycleProcess (n + 1) = (h.cycleProcess n).insertAfter none := by
  rw [cycleProcess_succ, hn, finSuccEquiv_zero]

/-- A vertex attached to `i + 1` is inserted immediately after the label `i`. -/
theorem cycleProcess_succ_of_eq_succ {i : Fin n} (hn : h n = i.succ) :
    h.cycleProcess (n + 1) = (h.cycleProcess n).insertAfter (some i) := by
  rw [cycleProcess_succ, hn, finSuccEquiv_succ]

/-- **The permutation determines the history.** Two histories give the same permutation of `Fin n`
exactly when their first `n` entries agree. -/
theorem cycleProcess_eq_cycleProcess_iff :
    g.cycleProcess n = h.cycleProcess n ↔ ∀ k < n, g k = h k := by
  induction n with
  | zero => simp [Subsingleton.elim (g.cycleProcess 0) (h.cycleProcess 0)]
  | succ n ih =>
    simp only [cycleProcess_succ, Perm.insertAfter_inj, ih, EmbeddingLike.apply_eq_iff_eq,
      Nat.forall_lt_succ_right]

/-- The histories with a given permutation of `Fin n` form a stem of length `n`. -/
theorem setOf_cycleProcess_eq_cycleProcess_eq_stem (n : ℕ) (h : History) :
    {g : History | g.cycleProcess n = h.cycleProcess n} = stem n h := by
  ext g
  simp [cycleProcess_eq_cycleProcess_iff]

/-- **Every permutation is grown by a history.** -/
theorem cycleProcess_surjective (n : ℕ) :
    Function.Surjective fun h : History ↦ h.cycleProcess n := by
  induction n with
  | zero => exact fun σ ↦ ⟨fun _ ↦ 0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro ρ
    obtain ⟨σ, p, rfl⟩ := Perm.exists_insertAfter_eq ρ
    obtain ⟨h, rfl⟩ := ih σ
    refine ⟨Function.update h n ((finSuccEquiv n).symm p), ?_⟩
    have hn : cycleProcess (Function.update h n ((finSuccEquiv n).symm p)) n = h.cycleProcess n :=
      cycleProcess_eq_cycleProcess_iff.mpr fun k hk ↦ Function.update_of_ne hk.ne _ _
    simp [cycleProcess_succ, hn]

/-- The permutation of `Fin n` depends only on the first `n` entries of the history. -/
theorem dependsOn_cycleProcess (n : ℕ) :
    DependsOn (fun h : History ↦ h.cycleProcess n) (Set.Iio n) :=
  fun _ _ hgh ↦ cycleProcess_eq_cycleProcess_iff.mpr hgh

/-- The permutation of `Fin n` is a measurable function of the history. -/
theorem measurable_cycleProcess [MeasurableSpace (Perm (Fin n))] :
    Measurable fun h : History ↦ h.cycleProcess n :=
  (dependsOn_cycleProcess n).measurable (Set.finite_Iio n)

/-! ### Cycles and root branches -/

/-- Two labels lie in the same cycle of the permutation exactly when they lie in the same root
branch of the tree. -/
@[simp]
theorem sameCycle_cycleProcess_iff {i j : Fin n} :
    (h.cycleProcess n).SameCycle i j ↔ h.branches i j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    -- The new label is in the cycle, and in the branch, of the label it was inserted after.
    have hlast (j : Fin n) : (∃ i ∈ finSuccEquiv n (h n), (h.cycleProcess n).SameCycle i j) ↔
        h.branches n j := by
      rw [branches_left_iff j.isLt]
      cases hn : h n using Fin.cases with
      | zero => simp
      | succ k => simp [ih]
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact iff_of_true (.refl _ _) (h.branches.refl _)
      | cast j => simpa [cycleProcess_succ] using hlast j
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa [cycleProcess_succ, Setoid.comm'] using hlast i
      | cast j => simp [cycleProcess_succ, ih]

/-- **The cycles are the root branches.** The partition of `Fin n` into the cycles of the
permutation, fixed points included, is the restriction of the partition into root branches. -/
theorem sameCycleSetoid_cycleProcess (h : History) (n : ℕ) :
    Perm.SameCycle.setoid (h.cycleProcess n) = h.branches.comap Fin.val :=
  Setoid.ext fun _ _ ↦ by rw [Setoid.comap_rel]; exact sameCycle_cycleProcess_iff

/-- Two labels lie in the same cycle of the permutation exactly when a path that avoids the root
joins their vertices in the tree. -/
theorem sameCycle_cycleProcess_iff_reachable {i j : Fin n} :
    (h.cycleProcess n).SameCycle i j ↔ ((h.tree n).comap Fin.succ).Reachable i j := by
  rw [sameCycle_cycleProcess_iff, reachable_comap_succ_tree_iff]

/-! ### Uniform attachment -/

variable {μ : Measure History} [IsProbabilityMeasure μ]

/-- **Under uniform attachment every permutation of `n` labels has probability `1 / n!`.** -/
theorem FollowsGrowth.measureReal_setOf_cycleProcess_eq_inv_factorial (hμ : FollowsGrowth μ 0 1)
    (σ : Perm (Fin n)) :
    μ.real {h | h.cycleProcess n = σ} = ((n.factorial : ℕ) : ℝ)⁻¹ := by
  obtain ⟨h, rfl⟩ := cycleProcess_surjective n σ
  rw [setOf_cycleProcess_eq_cycleProcess_eq_stem, hμ.measureReal_stem_eq_inv_factorial]

/-- **Under uniform attachment the permutation is uniformly distributed**, for every σ-algebra on
the permutations. -/
theorem FollowsGrowth.hasLaw_cycleProcess [MeasurableSpace (Perm (Fin n))]
    (hμ : FollowsGrowth μ 0 1) :
    HasLaw (fun h : History ↦ h.cycleProcess n) (uniformOn Set.univ) μ := by
  refine ⟨measurable_cycleProcess.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  have hfiber (σ : Perm (Fin n)) :
      MeasurableSet ((fun h : History ↦ h.cycleProcess n) ⁻¹' {σ}) := by
    obtain ⟨h, rfl⟩ := cycleProcess_surjective n σ
    simpa [Set.preimage, setOf_cycleProcess_eq_cycleProcess_eq_stem] using measurableSet_stem n h
  have hmass (σ : Perm (Fin n)) :
      μ ((fun h : History ↦ h.cycleProcess n) ⁻¹' {σ}) = (n.factorial : ENNReal)⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp [n.factorial_ne_zero])]
    simpa [Set.preimage, measureReal_def] using
      hμ.measureReal_setOf_cycleProcess_eq_inv_factorial σ
  -- A measurable set has the sum of the masses of the fibers over its points.
  lift s to Finset (Perm (Fin n)) using s.toFinite
  rw [Measure.map_apply measurable_cycleProcess hs,
    ← sum_measure_preimage_singleton s fun σ _ ↦ hfiber σ, uniformOn_univ,
    Measure.count_apply_finset' hs]
  simp [hmass, Fintype.card_perm, div_eq_mul_inv]

end TauCeti.RandomRecursiveTree.History
