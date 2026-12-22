/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Analysis.Normed.Module.FiniteDimension.Closedness
import TauCeti.Analysis.Normed.Module.FiniteSpan

/-!
# Linear independence in normed spaces

In a normed space over a complete normed field, linearly independent families indexed by a
fixed finite type form an open set (`TauCeti.isOpen_setOfPred_linearIndependent`). This holds
even when the norm on the field is trivial.

Over a nontrivially normed complete field, let `g k`, for `k` in a finite type `κ`, be vectors
in the space, and let the subfamily indexed by `s` be linearly independent. Then the coefficients
of a combination `∑ k, a k • g k` with `a` vanishing off `s` are bounded by a fixed multiple of
its norm (`LinearIndepOn.exists_norm_le_mul_norm_sum_smul`). The combination map is injective
on the finite-dimensional space `Pi.spanSubset 𝕜 s` of such coefficient functions and hence
antilipschitz.
-/

public section

namespace TauCeti

/-- In a normed space over any complete normed field, linearly independent families
indexed by a fixed finite type form an open set. -/
theorem isOpen_setOfPred_linearIndependent {𝕜 E ι : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Finite ι] :
    IsOpen {v : ι → E | LinearIndependent 𝕜 v} := by
  rcases NormedField.discreteTopology_or_nontriviallyNormedField 𝕜 with _ | ⟨⟨_, rfl⟩⟩
  · cases nonempty_fintype ι
    rw [isOpen_iff_eventually]
    simp only [Set.mem_ofPred_eq]
    intro v hv
    -- Keep the total perturbation below each vector's distance to the span of the others.
    refine Filter.Eventually.mono (p := fun w ↦ ∀ i, ∑ j, dist (v j) (w j) <
        Metric.infDist (v i)
          (Submodule.span 𝕜 (Set.range fun j : {j // j ≠ i} ↦ v j) : Set E)) ?_ ?_
    · refine Filter.eventually_all.mpr fun i ↦ ?_
      refine (isOpen_lt (continuous_finsetSum _ fun j _ ↦
        continuous_const.dist (continuous_apply j)) continuous_const).eventually_mem ?_
      simp only [Set.mem_ofPred_eq, dist_self, Finset.sum_const_zero]
      rw [Set.range_comp' v, Subtype.range_val_subtype]
      have := FiniteDimensional.span_of_finite 𝕜 ((Set.toFinite {j | j ≠ i}).image v)
      exact Submodule.infDist_pos_of_notMem (hv.notMem_span_image (by simp))
    refine fun w hw ↦ Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    by_contra hi
    -- Every nonzero coefficient has norm one, so a dependence would violate this bound.
    have hd := norm_mul_infDist_span_range_ne_le v c i
    rw [NormedDivisionRing.norm_eq_one_iff_ne_zero_of_discrete.mpr hi, one_mul] at hd
    refine (hw i).not_ge (hd.trans ?_)
    calc
      ‖∑ j, c j • v j‖ = dist (∑ j, c j • v j) (∑ j, c j • w j) := by
        rw [hc, dist_zero_right]
      _ ≤ ∑ j, dist (c j • v j) (c j • w j) := dist_sum_sum_le _ _ _
      _ ≤ ∑ j, dist (v j) (w j) := Finset.sum_le_sum fun j _ ↦
        (dist_smul_le _ _ _).trans (mul_le_of_le_one_left dist_nonneg
          (NormedDivisionRing.norm_le_one_of_discrete _))
  · exact _root_.isOpen_setOfPred_linearIndependent

end TauCeti

variable {κ 𝕜 E : Type*} [Fintype κ] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Coefficients on a linearly independent subfamily are bounded by the norm.** If the vectors
`g k` with `k ∈ s` are linearly independent, there is a constant `K ≥ 0` such that every
coefficient function `a` vanishing off `s` satisfies `‖a‖ ≤ K ‖∑ k, a k • g k‖`. -/
theorem LinearIndepOn.exists_norm_le_mul_norm_sum_smul {g : κ → E} {s : Set κ}
    (hs : LinearIndepOn 𝕜 g s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : κ → 𝕜, (∀ k ∉ s, a k = 0) → ‖a‖ ≤ K * ‖∑ k, a k • g k‖ := by
  let f := (Fintype.linearCombination 𝕜 g).comp (Pi.spanSubset 𝕜 s).subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext <| funext <| Fintype.linearIndepOn_iff.1 hs a
      (Pi.mem_spanSubset_iff.1 a.property) (by simpa [f, Fintype.linearCombination_apply] using ha)
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz f).1 hf
  refine ⟨K, K.val_nonneg, fun a ha ↦ ?_⟩
  simpa [dist_eq_norm, f, Fintype.linearCombination_apply] using
    hK.le_mul_dist ⟨a, Pi.mem_spanSubset_iff.2 ha⟩ 0
