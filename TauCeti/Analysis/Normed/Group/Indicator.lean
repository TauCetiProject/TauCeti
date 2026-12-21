/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Group.Indicator
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Norm estimates for finite sums of indicators

A function `f` with values in a finite set `V` is the sum of the indicators of its level sets
`f ⁻¹' {v}` at the heights `v ∈ V`. Replacing each level set by a subset `G v` produces a function
that differs from `f` only on the union of the differences `f ⁻¹' {v} \ G v`, and there by at most
`∑ v ∈ V, ‖v‖` (`TauCeti.norm_sub_sum_indicator_le`). This controls the error of finite-valued
approximations obtained by shrinking the level sets of `f`.

Over a pairwise disjoint family of sets `Aᵢ` indexed by `s`, a finite sum
`∑ i ∈ s, (A i).indicator (f i) x` is bounded in norm by any nonnegative bound on the `‖f i x‖`
(`Set.PairwiseDisjoint.norm_sum_indicator_le`).
-/

public section

open Set

namespace TauCeti

/-- Replacing the level sets `f ⁻¹' {v}` of a finite-valued function by subsets `G v` changes it
only on the union of the differences, and there by at most the sum of the norms of its values. -/
theorem norm_sub_sum_indicator_le {Ω E : Type*} [SeminormedAddCommGroup E] {f : Ω → E}
    {V : Finset E} (hV : ∀ ω, f ω ∈ V) {G : E → Set Ω} (hG : ∀ v ∈ V, G v ⊆ f ⁻¹' {v}) (ω : Ω) :
    ‖f ω - ∑ v ∈ V, (G v).indicator (fun _ => v) ω‖ ≤
      (⋃ v ∈ V, f ⁻¹' {v} \ G v).indicator (fun _ => ∑ v ∈ V, ‖v‖) ω := by
  classical
  have hf : ∑ v ∈ V, (f ⁻¹' {v}).indicator (fun _ => v) ω = f ω :=
    Finset.sum_indicator_apply_of_mem (pairwiseDisjoint_fiber f _) (hV ω) rfl _
  rw [← hf, ← Finset.sum_sub_distrib]
  by_cases hω : ω ∈ ⋃ v ∈ V, f ⁻¹' {v} \ G v
  · rw [indicator_of_mem hω]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    simp only [indicator_apply]
    split_ifs <;> simp
  · rw [indicator_of_notMem hω, Finset.sum_eq_zero fun v hv => ?_, norm_zero]
    have hGv : ω ∈ f ⁻¹' {v} ↔ ω ∈ G v := ⟨fun h => by_contra fun h' =>
      hω (mem_iUnion₂.2 ⟨v, hv, h, h'⟩), fun h => hG v hv h⟩
    simp only [indicator_apply, hGv, sub_self]

end TauCeti

/-- Over a family of sets `Aᵢ` that are pairwise disjoint on `s`, a finite sum
`∑ i ∈ s, (A i).indicator (f i) x` is bounded in norm by any nonnegative bound `C` on the values
`‖f i x‖` with `i ∈ s` and `x ∈ A i`. -/
theorem Set.PairwiseDisjoint.norm_sum_indicator_le {ι α E : Type*} [SeminormedAddCommGroup E]
    {s : Finset ι} {A : ι → Set α} (hd : (s : Set ι).PairwiseDisjoint A) {f : ι → α → E}
    {C : ℝ} (hC : 0 ≤ C) {x : α} (hf : ∀ i ∈ s, x ∈ A i → ‖f i x‖ ≤ C) :
    ‖∑ i ∈ s, (A i).indicator (f i) x‖ ≤ C := by
  by_cases hx : ∃ i ∈ s, x ∈ A i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦
      Set.indicator_of_notMem (Set.disjoint_left.1 (hd hi hj hji.symm) hxi) _,
      Set.indicator_of_mem hxi]
    exact hf i hi hxi
  · rw [Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun hxi ↦ hx ⟨i, hi, hxi⟩) _,
      norm_zero]
    exact hC
