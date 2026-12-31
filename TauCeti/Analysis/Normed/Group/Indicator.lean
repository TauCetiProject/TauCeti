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
# Norm estimates for indicators and their finite sums

A function `f` with values in a finite set `V` is the sum of the indicators of its level sets
`f ⁻¹' {v}` at the heights `v ∈ V`. Replacing each level set by a subset `G v` produces a function
that differs from `f` only on the union of the differences `f ⁻¹' {v} \ G v`, and there by at most
`∑ v ∈ V, ‖v‖` (`TauCeti.norm_sub_sum_indicator_le`). This controls the error of finite-valued
approximations obtained by shrinking the level sets of `f`.

Over a pairwise disjoint family of sets `Aᵢ` indexed by `s`, a finite sum
`∑ i ∈ s, (A i).indicator (f i) x` is bounded in norm by any nonnegative bound on the `‖f i x‖`
(`Set.PairwiseDisjoint.norm_sum_indicator_le`).

When `f` is replaced by `0` outside a set `s` and compared with `g`, the error at `x` is at most
`|G x| + ‖g x‖` when `‖f‖ ≤ G` on `s` (`TauCeti.norm_indicator_sub_le`). Enlarging `s` to `t`
increases it by at most `|e|`, and only on `t`, if `‖f‖ ≤ e` on `t \ s`
(`TauCeti.norm_indicator_sub_le_add_indicator`).

Replacing the members `f i` of a family of functions by `0` for indices `i ∉ s` keeps a bound on
their norms over `s`, made nonnegative (`TauCeti.norm_indicator_apply_le`).

For a dependent function `s : ∀ i, E i` into normed groups, such as a section of a vector bundle,
the norm of the function equal to `s` on `U` and to `0` off it is the indicator of the norm of `s`
(`TauCeti.norm_piecewise_zero`).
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

section Sub

variable {α E : Type*} [SeminormedAddCommGroup E] {s t : Set α} {f : α → E} {x : α}

/-- If `‖f x‖ ≤ c` when `x ∈ s`, then the distance from `s.indicator f x` to `y` is at most
`|c| + ‖y‖`. -/
theorem norm_indicator_sub_le {c : ℝ} (hf : x ∈ s → ‖f x‖ ≤ c) (y : E) :
    ‖s.indicator f x - y‖ ≤ |c| + ‖y‖ := by
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  by_cases hx : x ∈ s
  · simpa [hx] using (hf hx).trans (le_abs_self _)
  · simp [hx]

/-- Cutting off `f` outside `t` instead of outside `s` increases the distance to `y` at the point
`x` by at most `|e|`, and only if `x ∈ t`, when `‖f x‖ ≤ e` for `x ∈ t \ s`. The inclusion `s ⊆ t`
is only needed at `x`. -/
theorem norm_indicator_sub_le_add_indicator {e : ℝ} {y : E} (hst : x ∈ s → x ∈ t)
    (hf : x ∈ t → x ∉ s → ‖f x‖ ≤ e) :
    ‖t.indicator f x - y‖ ≤ ‖s.indicator f x - y‖ + t.indicator (fun _ ↦ |e|) x := by
  by_cases ht : x ∈ t
  · by_cases hs : x ∈ s
    · simp [ht, hs]
    · simp only [indicator_of_mem ht, indicator_of_notMem hs, zero_sub, norm_neg]
      linarith [norm_sub_le (f x) y, le_abs_self e, hf ht hs]
  · simp [ht, mt hst ht]

end Sub

/-- Replacing the members `f i` of a family of functions by `0` for indices `i ∉ s` keeps a bound
`C` on the value `‖f i y‖` when `i ∈ s`, made nonnegative. -/
theorem norm_indicator_apply_le {ι α E : Type*} [SeminormedAddCommGroup E] {s : Set ι}
    {f : ι → α → E} {C : ℝ} {i : ι} {y : α} (hf : i ∈ s → ‖f i y‖ ≤ C) :
    ‖s.indicator f i y‖ ≤ max C 0 := by
  by_cases hi : i ∈ s
  · rw [indicator_of_mem hi]
    exact (hf hi).trans (le_max_left _ _)
  · simp [indicator_of_notMem hi]

/-- The norm of the dependent function equal to `s` on `U` and to `0` off it is the indicator
function of the norm of `s`. -/
theorem norm_piecewise_zero {ι : Type*} {E : ι → Type*} [∀ i, SeminormedAddGroup (E i)] {U : Set ι}
    [DecidablePred (· ∈ U)] (s : ∀ i, E i) :
    (fun i ↦ ‖U.piecewise s 0 i‖) = U.indicator fun i ↦ ‖s i‖ := by
  funext i
  by_cases hi : i ∈ U
  · rw [piecewise_eq_of_mem _ _ _ hi, indicator_of_mem hi]
  · rw [piecewise_eq_of_notMem _ _ _ hi, indicator_of_notMem hi, Pi.zero_apply, norm_zero]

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
    rw [Finset.sum_indicator_apply_of_mem hd hi hxi f]
    exact hf i hi hxi
  · rw [Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun hxi ↦ hx ⟨i, hi, hxi⟩) _,
      norm_zero]
    exact hC
