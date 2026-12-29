/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Greedy choice of centres

Let every element `i` of a finite type have a load `l i`, and every pair a symmetric weight `w i j`.
Go through the elements in order of non-increasing load. Send an element to an earlier centre if
their weight exceeds its load, and make it a centre otherwise. The result is an idempotent map whose
fixed points are the centres. The weight between two distinct centres is at most the load of the
later one, and so at most both loads.

## Main results

* `Finite.exists_greedy_centers`: the greedy choice exists.
-/

public section

/-- **Greedy choice of centres.** For a load `l` on a finite type and a symmetric weight `w` on
pairs, there is an idempotent map `f` such that the weight between `i` and `f i` exceeds the load of
`i` whenever `f i ≠ i`, while the weight between two distinct fixed points of `f` is at most the
load of each. -/
theorem Finite.exists_greedy_centers {ι α : Type*} [Finite ι] [LinearOrder α] (l : ι → α)
    (w : ι → ι → α) (hw : ∀ i j, w i j = w j i) :
    ∃ f : ι → ι, (∀ i, f (f i) = f i) ∧ (∀ i, f i ≠ i → l i < w i (f i)) ∧
      ∀ i j, i ≠ j → f i = i → f j = j → w i j ≤ l i := by
  classical
  have := Fintype.ofFinite ι
  -- The statement for the elements of a set `s`, which `f` preserves.
  suffices h : ∀ s : Finset ι, ∃ f : ι → ι, (∀ i ∈ s, f i ∈ s) ∧ (∀ i ∈ s, f (f i) = f i) ∧
      (∀ i ∈ s, f i ≠ i → l i < w i (f i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i = i → f j = j → w i j ≤ l i by
    obtain ⟨f, -, h₁, h₂, h₃⟩ := h .univ
    exact ⟨f, fun i ↦ h₁ i (Finset.mem_univ i), fun i ↦ h₂ i (Finset.mem_univ i),
      fun i j ↦ h₃ i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on_min_value l with
  | empty => exact ⟨id, by simp⟩
  | @insert a s ha hl ih =>
    obtain ⟨f, h₀, h₁, h₂, h₃⟩ := ih
    have hne : ∀ i ∈ s, i ≠ a := fun i hi h ↦ ha (h ▸ hi)
    by_cases h : ∃ j ∈ s, f j = j ∧ l a < w a j
    · obtain ⟨j, hj, hfj, hlj⟩ := h
      refine ⟨Function.update f a j, ?_⟩
      grind [Function.update_apply]
    · push Not at h
      refine ⟨Function.update f a a, ?_⟩
      grind [Function.update_apply]
