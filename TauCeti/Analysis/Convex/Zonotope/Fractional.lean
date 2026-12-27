/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Points of a zonotope with few fractional coefficients

Let `m : κ → E` be a finite family in a real vector space of finite dimension `d`. Every point
`∑ i, v i • m i` of the zonotope `∑ i, [0, m i]`, with all `v i ∈ [0, 1]`, is also of the form
`∑ i, w i • m i` with all `w i ∈ [0, 1]` and at most `d` of the coefficients `w i` strictly
between `0` and `1`.

The coefficient vectors representing the point form a nonempty compact convex subset of the cube
`[0, 1]^κ`, which has an extreme point by the Krein–Milman lemma. If more than `d` coordinates of
that point were fractional, the corresponding vectors `m i` would be linearly dependent, and
moving the point both ways along a dependence would exhibit it as the midpoint of two other
representations.

This is the finite-dimensional rounding step in the proof of Lyapunov's convexity theorem for
the range of an atomless vector measure: on a fine partition of the space, a simple density with
values in `[0, 1]` can be replaced by one with the same integral that takes values in `{0, 1}`
except on at most `d` pieces.

## Main statements

* `TauCeti.exists_sum_smul_eq_card_fractional_le`: every point of the zonotope `∑ i, [0, m i]` is
  `∑ i, w i • m i` with `w ∈ [0, 1]^κ` having at most `finrank ℝ E` fractional coordinates.

## References

* J. Lindenstrauss, *A short proof of Liapounoff's convexity theorem*, J. Math. Mech. 15 (1966),
  971–972.
-/

public section

open Set Finset Module Filter Topology

namespace TauCeti

variable {κ E : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [Fintype κ] in
/-- A point of the cube `[0, 1]^κ` can be moved both ways along a direction `l` that vanishes on
the coordinates where the point is `0` or `1`. -/
private theorem exists_pos_add_mul_mem_Icc [Finite κ] {w l : κ → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1)
    (hl : ∀ i, w i ∉ Ioo (0 : ℝ) 1 → l i = 0) :
    ∃ t > 0, ∀ i, w i + t * l i ∈ Icc (0 : ℝ) 1 ∧ w i + -t * l i ∈ Icc (0 : ℝ) 1 := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, w i + t * l i ∈ Icc (0 : ℝ) 1 := by
    refine eventually_all.2 fun i ↦ ?_
    by_cases hi : w i ∈ Ioo (0 : ℝ) 1
    · have h₁ : Tendsto (fun t : ℝ ↦ w i + t * l i) (𝓝 0) (𝓝 (w i)) := by
        simpa using ((by fun_prop) : Continuous fun t : ℝ ↦ w i + t * l i).tendsto 0
      exact (h₁.eventually (isOpen_Ioo.mem_nhds hi)).mono fun t ht ↦ Set.Ioo_subset_Icc_self ht
    · exact Eventually.of_forall fun t ↦ by simp [hl i hi, hw i]
  have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, w i + -t * l i ∈ Icc (0 : ℝ) 1 :=
    (neg_zero (G := ℝ) ▸ (continuous_neg.tendsto (0 : ℝ))).eventually hev
  obtain ⟨t, ⟨ht, ht'⟩, htpos⟩ := (((hev.and hev').filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  exact ⟨t, htpos, fun i ↦ ⟨ht i, ht' i⟩⟩

/-- Every point `∑ i, v i • m i` of the zonotope spanned by a finite family `m` in a real vector
space of finite dimension `d`, with coefficients `v i ∈ [0, 1]`, can be written as
`∑ i, w i • m i` with coefficients `w i ∈ [0, 1]` of which at most `d` lie strictly between `0`
and `1`. -/
theorem exists_sum_smul_eq_card_fractional_le (m : κ → E) (v : κ → ℝ)
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) :
    ∃ w : κ → ℝ, (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, w i • m i = ∑ i, v i • m i ∧
      #{i | w i ∈ Ioo (0 : ℝ) 1} ≤ finrank ℝ E := by
  classical
  -- The representations of the point form a compact convex set `K` in `κ → ℝ`.
  let L : (κ → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ m
  let K : Set (κ → ℝ) := (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ∩ (· - v) ⁻¹' (LinearMap.ker L)
  have hmemK (w : κ → ℝ) : w ∈ K ↔ (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ L w = L v := by
    simp only [K, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_preimage,
      SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      ((LinearMap.ker L).isClosed_of_finiteDimensional.preimage (continuous_sub_right v))
  obtain ⟨w, hw⟩ := hK.extremePoints_nonempty ⟨v, (hmemK v).2 ⟨hv, rfl⟩⟩
  obtain ⟨hwK, hwext⟩ := mem_extremePoints.1 hw
  obtain ⟨hw01, hwL⟩ := (hmemK w).1 hwK
  refine ⟨w, hw01, by simpa [L, Fintype.linearCombination_apply] using hwL, ?_⟩
  set J : Finset κ := {i | w i ∈ Ioo (0 : ℝ) 1}
  by_contra! hJ
  -- More than `d` fractional coordinates: the corresponding vectors are dependent.
  have hdep : ¬ LinearIndepOn ℝ m (J : Set κ) := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp only [coe_sort_coe, Fintype.card_coe] at this
    omega
  obtain ⟨l, hlJ, hl0, hl⟩ : ∃ l ∈ Finsupp.supported ℝ ℝ (J : Set κ),
      Finsupp.linearCombination ℝ m l = 0 ∧ l ≠ 0 := by
    simpa [linearIndepOn_iff] using hdep
  have hLl : L l = 0 := by
    simpa [L, Fintype.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype] using hl0
  have hlJ' (i : κ) (hi : w i ∉ Ioo (0 : ℝ) 1) : l i = 0 :=
    Finsupp.notMem_support_iff.1 fun h ↦ hi (by simpa [J] using hlJ h)
  obtain ⟨t, htpos, ht⟩ := exists_pos_add_mul_mem_Icc hw01 hlJ'
  have hmem (r : ℝ) (hr : ∀ i, w i + r * l i ∈ Icc (0 : ℝ) 1) : w + r • ⇑l ∈ K :=
    (hmemK _).2 ⟨fun i ↦ by simpa using hr i, by rw [map_add, map_smul, hLl, smul_zero, add_zero,
      hwL]⟩
  have hseg : w ∈ openSegment ℝ (w + t • ⇑l) (w + -t • ⇑l) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, neg_smul, smul_neg, add_neg_cancel,
        add_zero]
      norm_num⟩
  have h := (hwext _ (hmem t fun i ↦ (ht i).1) _ (hmem (-t) fun i ↦ (ht i).2) hseg).1
  rw [add_eq_left, smul_eq_zero] at h
  exact hl (FunLike.coe_zero_iff.1 ((h.resolve_left htpos.ne')))

end TauCeti
