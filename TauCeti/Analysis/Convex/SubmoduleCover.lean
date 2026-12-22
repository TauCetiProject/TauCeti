/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Convex sets covered by finitely many submodules

A vector space over an infinite field is not a finite union of proper subspaces
(`Submodule.exists_forall_notMem_of_forall_ne_top`). This file proves the analogue for a nonempty
convex set `s` over a linearly ordered field: if `s` is contained in the union of finitely many
submodules, then it is contained in one of them (`Convex.subset_biUnion_submodule_iff`,
`Convex.subset_iUnion_submodule_iff`).

The proof removes the submodules one at a time. If `s ⊆ p ∪ q₁ ∪ ⋯ ∪ qₖ` and some `y ∈ s` lies
outside `p`, then every `x ∈ s ∩ p` already lies in some `qᵢ`: the infinitely many points of the
open segment from `x` to `y` lie in `s` but not in `p`, so two of them lie in the same `qᵢ`, which
then contains the line through them, and with it `x`. This adapts the proof of Mathlib's
`Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt`, which follows
https://mathoverflow.net/a/14241, from the whole space to a convex set.

This is the linear-algebra step that identifies a map, which agrees pointwise on a convex set with
one of finitely many linear maps, with a single one of them on the span of that set. For instance,
a piecewise-linear function whose values on a convex chamber are given at each point by one of
finitely many integer matrices is given on the whole chamber by one of them.
-/

public section

open Set

namespace Convex

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E}

/-- If a convex set `s` lies in `p ∪ ⋃ i ∈ t, q i` but not in `p`, then it lies in
`⋃ i ∈ t, q i`. -/
private theorem subset_biUnion_of_subset_union (hs : Convex 𝕜 s) {p : Submodule 𝕜 E}
    {t : Finset ι} {q : ι → Submodule 𝕜 E} (h : s ⊆ p ∪ ⋃ i ∈ t, (q i : Set E)) {y : E}
    (hy : y ∈ s) (hyp : y ∉ p) : s ⊆ ⋃ i ∈ t, (q i : Set E) := by
  intro x hx
  by_cases hxp : x ∉ p
  · exact (h hx).resolve_left hxp
  rw [not_not] at hxp
  -- The points `x + τ • (y - x)`, `0 < τ < 1`, lie in `s` and outside `p`.
  have hyx : y - x ∉ p := fun h ↦ hyp (by simpa using p.add_mem h hxp)
  have hseg (τ : 𝕜) (hτ : τ ∈ Ioo 0 1) : ∃ i ∈ t, x + τ • (y - x) ∈ q i := by
    have hmem := h (hs.add_smul_sub_mem hx hy (Ioo_subset_Icc_self hτ))
    have hnp : x + τ • (y - x) ∉ p := fun hp ↦ hyx <| by
      have := p.sub_mem hp hxp
      rwa [add_sub_cancel_left, p.smul_mem_iff hτ.1.ne'] at this
    obtain ⟨i, hi, hq⟩ := mem_iUnion₂.1 (hmem.resolve_left hnp)
    exact ⟨i, hi, hq⟩
  obtain ⟨i₀, -, -⟩ := hseg (1 / 2) ⟨by norm_num, by norm_num⟩
  have : Nonempty ι := ⟨i₀⟩
  choose! f hft hfq using hseg
  -- Two distinct points of the segment lie in the same `q i`.
  obtain ⟨τ₁, hτ₁, τ₂, hτ₂, hne, hf⟩ :=
    (Ioo_infinite (zero_lt_one' 𝕜)).exists_ne_map_eq_of_mapsTo (fun τ hτ ↦ hft τ hτ)
      t.finite_toSet
  have h₁ := hfq τ₁ hτ₁
  have h₂ := hfq τ₂ hτ₂
  rw [hf] at h₁
  have hd : y - x ∈ q (f τ₂) := by
    have := (q (f τ₂)).sub_mem h₁ h₂
    rwa [add_sub_add_left_eq_sub, ← sub_smul, (q (f τ₂)).smul_mem_iff (sub_ne_zero.2 hne)]
      at this
  refine mem_iUnion₂.2 ⟨f τ₂, hft τ₂ hτ₂, ?_⟩
  simpa using (q (f τ₂)).sub_mem h₂ ((q (f τ₂)).smul_mem τ₂ hd)

/-- **A convex set covered by finitely many submodules lies in one of them.** A nonempty convex set
is contained in the union of the submodules `p i`, `i ∈ t`, for a finite set `t`, if and only if it
is contained in one of them. -/
theorem subset_biUnion_submodule_iff (hs : Convex 𝕜 s) (hne : s.Nonempty) {t : Finset ι}
    {p : ι → Submodule 𝕜 E} : s ⊆ ⋃ i ∈ t, (p i : Set E) ↔ ∃ i ∈ t, s ⊆ p i := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hsi⟩ ↦ hsi.trans (subset_biUnion_of_mem (u := fun i ↦
    (p i : Set E)) hi)⟩
  induction t using Finset.induction_on with
  | empty => simp [subset_empty_iff, hne.ne_empty] at h
  | insert j t _ ih =>
    rw [Finset.set_biUnion_insert] at h
    by_cases hsj : s ⊆ p j
    · exact ⟨j, Finset.mem_insert_self j t, hsj⟩
    obtain ⟨y, hy, hyj⟩ := not_subset.1 hsj
    obtain ⟨i, hi, hsi⟩ := ih (subset_biUnion_of_subset_union hs h hy hyj)
    exact ⟨i, Finset.mem_insert_of_mem hi, hsi⟩

/-- **A convex set covered by finitely many submodules lies in one of them.** A nonempty convex set
is contained in the union of a finite family of submodules if and only if it is contained in one of
them. -/
theorem subset_iUnion_submodule_iff [Finite ι] (hs : Convex 𝕜 s) (hne : s.Nonempty)
    {p : ι → Submodule 𝕜 E} : s ⊆ ⋃ i, (p i : Set E) ↔ ∃ i, s ⊆ p i := by
  have := Fintype.ofFinite ι
  simpa using hs.subset_biUnion_submodule_iff hne (t := Finset.univ) (p := p)

end Convex
