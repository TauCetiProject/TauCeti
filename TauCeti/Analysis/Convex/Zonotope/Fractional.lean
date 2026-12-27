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
import TauCeti.Analysis.Convex.Polyhedron.Extreme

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

open Set Finset Module

namespace TauCeti

variable {κ E : Type*} [Fintype κ] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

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
  -- The cube is a polyhedron, and `l` does not change the constraints active at `w`.
  let f : κ ⊕ κ → Module.Dual ℝ (κ → ℝ) := Sum.elim (LinearMap.proj ·) (-LinearMap.proj ·)
  let c : κ ⊕ κ → ℝ := Sum.elim 0 (-1)
  have hcube (w : κ → ℝ) : w ∈ polyhedron f c ↔ ∀ i, w i ∈ Icc (0 : ℝ) 1 := by
    simp [f, c, forall_and]
  have hact (j) (hj : j ∈ activeSet f c w) : f j l = 0 := by
    rcases j with i | i
    · simpa [f] using hlJ' i (by simp [show w i = 0 by simpa [f, c] using hj])
    · simpa [f] using hlJ' i (by simp [show w i = 1 by simpa [f, c] using hj])
  obtain ⟨t, htpos, ht⟩ := exists_pos_forall_add_smul_mem_polyhedron ((hcube w).2 hw01) ⇑l
  have hmem (r : ℝ) (hr : |r| ≤ t) : w + r • ⇑l ∈ K :=
    (hmemK _).2 ⟨(hcube _).1 (ht r hr fun j hj ↦ by simp [hact j hj]), by
      rw [map_add, map_smul, hLl, smul_zero, add_zero, hwL]⟩
  have hseg : w ∈ openSegment ℝ (w + t • ⇑l) (w + -t • ⇑l) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h := (hwext _ (hmem t (abs_of_pos htpos).le) _
    (hmem (-t) (by rw [abs_neg, abs_of_pos htpos])) hseg).1
  rw [add_eq_left, smul_eq_zero] at h
  exact hl (FunLike.coe_zero_iff.1 ((h.resolve_left htpos.ne')))

end TauCeti
