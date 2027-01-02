/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Infinite intersections of exposed subsets

Mathlib's `IsExposed.sInter` says that a nonempty finite intersection of exposed subsets of a set
`A` is exposed in `A`. In a real seminormed space, when `A` is separable, the same holds for every
nonempty family of exposed subsets, finite or not.

## Main results

* `IsExposed.iInter_of_isSeparable`: the intersection of a nonempty family of exposed subsets of a
  separable set is exposed.
-/

public section

open Set TopologicalSpace

variable {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The intersection of a nonempty, possibly infinite, family of exposed subsets of a separable set
`A` in a real seminormed space is exposed in `A`. -/
theorem IsExposed.iInter_of_isSeparable [Nonempty ι] {A : Set E} {B : ι → Set E}
    (hA : IsSeparable A) (hB : ∀ i, IsExposed ℝ A (B i)) : IsExposed ℝ A (⋂ i, B i) := by
  rintro ⟨w, hw⟩
  rw [mem_iInter] at hw
  choose l hl using fun i ↦ hB i ⟨w, hw i⟩
  have hwA : w ∈ A := (hB (Classical.arbitrary ι)).subset (hw _)
  have hmax (i : ι) : ∀ z ∈ A, l i z ≤ l i w := ((hl i).subset (hw i)).2
  -- By separability, countably many of the functionals `l i` already detect the intersection.
  have := hA.secondCountableTopology
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable (fun i ↦ {z : A | l i z < l i w})
    fun i ↦ isOpen_lt (by fun_prop) continuous_const
  have := hT.to_subtype
  -- A convergent sum of these functionals with positive coefficients exposes the intersection.
  obtain ⟨ε, hε, c, hc, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero T
  have hpos (i : T) : 0 < (ε i : ℝ) / (1 + ‖l i‖) := div_pos (hε i) (by positivity)
  have hsum : Summable fun i : T ↦ ((ε i : ℝ) / (1 + ‖l i‖)) • l i := by
    refine .of_norm_bounded (NNReal.summable_coe.2 hc.summable) fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hpos i).le, div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (NNReal.coe_nonneg _)
      (mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg _))
  set L : StrongDual ℝ E := ∑' i : T, ((ε i : ℝ) / (1 + ‖l i‖)) • l i
  have hL (z : E) : HasSum (fun i : T ↦ (ε i : ℝ) / (1 + ‖l i‖) * (l i w - l i z))
      (L w - L z) := by
    simpa using (ContinuousLinearMap.apply ℝ ℝ (w - z)).hasSum hsum.hasSum
  have hterm (z : E) (hz : z ∈ A) (i : T) :
      0 ≤ (ε i : ℝ) / (1 + ‖l i‖) * (l i w - l i z) :=
    mul_nonneg (hpos i).le (sub_nonneg.2 (hmax i z hz))
  have hLmax (z : E) (hz : z ∈ A) : L z ≤ L w := sub_nonneg.1 ((hL z).nonneg (hterm z hz))
  refine ⟨L, Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ mem_iInter.2 fun i ↦ ?_⟩
  · have hlz (i : ι) : l i z = l i w :=
      (hmax i z ((hB i).subset (mem_iInter.1 hz i))).antisymm
        (((hl i).subset (mem_iInter.1 hz i)).2 w hwA)
    have hLz : L w - L z = 0 := (hL z).unique (by simp [hlz])
    exact ⟨(hB (Classical.arbitrary ι)).subset (mem_iInter.1 hz _),
      fun y hy ↦ (hLmax y hy).trans_eq (sub_eq_zero.1 hLz)⟩
  · have h0 : HasSum (fun i : T ↦ (ε i : ℝ) / (1 + ‖l i‖) * (l i w - l i z)) 0 := by
      simpa only [(hLmax z hz.1).antisymm (hz.2 w hwA), sub_self] using hL z
    have hTz : (⟨z, hz.1⟩ : A) ∉ ⋃ i ∈ T, {z : A | l i z < l i w} := by
      simp only [mem_iUnion₂, not_exists]
      intro i hi hlt
      have := congrFun ((hasSum_zero_iff_of_nonneg (hterm z hz.1)).1 h0) ⟨i, hi⟩
      exact (mul_pos (hpos ⟨i, hi⟩) (sub_pos.2 hlt)).ne' this
    rw [hTU, mem_iUnion] at hTz
    rw [hl i]
    exact ⟨hz.1, fun y hy ↦ (hmax i y hy).trans (not_lt.1 fun h ↦ hTz ⟨i, h⟩)⟩
