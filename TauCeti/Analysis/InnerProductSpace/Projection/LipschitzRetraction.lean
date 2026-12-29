/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# Lipschitz retractions onto closed convex sets in finite dimension

In a finite-dimensional real normed space `E` there is one constant `L > 0` such that every
nonempty closed convex set `K ⊆ E` is the image of an `L`-Lipschitz retraction `P : E → E`, that
is a map with values in `K` fixing every point of `K`
(`TauCeti.exists_forall_lipschitzWith_retraction_of_isClosed_of_convex`).

The retraction is the metric projection onto `K` for a Euclidean norm on `E`
(`TauCeti.metricProj`, which is `1`-Lipschitz for that norm), and `L` is the product of the norms
of the identity map from `E` to `E` with the Euclidean norm and of its inverse. So `L` depends only
on `E` and its norm, not on `K`. It need not be `1` for the norm of `E`, whose metric projection may
fail to be single-valued or Lipschitz.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-- **Lipschitz retractions onto closed convex sets.** In a finite-dimensional real normed space `E`
there is a constant `L > 0`, depending only on `E`, such that every nonempty closed convex set `K`
admits an `L`-Lipschitz map `P : E → E` with values in `K` that fixes every point of `K`. -/
theorem exists_forall_lipschitzWith_retraction_of_isClosed_of_convex (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ L : ℝ≥0, 0 < L ∧ ∀ {K : Set E}, IsClosed K → Convex ℝ K → K.Nonempty →
      ∃ P : E → E, LipschitzWith L P ∧ (∀ x, P x ∈ K) ∧ ∀ x ∈ K, P x = x := by
  -- Project in the Euclidean norm given by the coordinates `e`.
  let e := toEuclidean (E := E)
  refine ⟨‖e.symm.toContinuousLinearMap‖₊ * (1 * ‖e.toContinuousLinearMap‖₊) + 1, by positivity,
    fun {K} hKc hK hne => ?_⟩
  set K' := e.symm ⁻¹' K
  have hKc' : IsComplete K' := (hKc.preimage e.symm.continuous).isComplete
  have hK' : Convex ℝ K' := hK.linear_preimage e.symm.toContinuousLinearMap.toLinearMap
  have hmem {x} (hx : x ∈ K) : e x ∈ K' := by
    rwa [mem_preimage, e.symm_apply_apply]
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun x => e.symm (metricProj K' (e x)), ?_,
    fun x => metricProj_mem ⟨_, hmem hx₀⟩ hKc' hK' _, fun x hx => ?_⟩
  · exact (e.symm.toContinuousLinearMap.lipschitzWith.comp
      ((hKc'.lipschitzWith_one_metricProj hK').comp e.toContinuousLinearMap.lipschitzWith)).weaken
        (le_add_of_nonneg_right zero_le_one)
  · beta_reduce
    rw [metricProj_eq_self_of_mem (hmem hx), e.symm_apply_apply]

end TauCeti
