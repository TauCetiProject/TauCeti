/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
import TauCeti.Algebra.Order.Field.Basic

/-!
# Uniform equicontinuity of composites of continuous linear maps

A family of continuous linear maps `A i y : F →L[𝕜] G`, depending on an index `i` and a point
`y` of a uniform space, varies uniformly in `y` on a set `S`, uniformly in `i`, when it is uniformly
equicontinuous on `S`. Such families arise as derivatives of families of maps, and the chain rule
composes them.

* `UniformEquicontinuousOn.clm_comp`: the pointwise composite of two bounded families of continuous
  linear maps, each uniformly equicontinuous on `S`, is uniformly equicontinuous on `S`.
-/

public section

open Filter
open scoped NNReal

variable {𝕜 E F G ι β : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] [UniformSpace β]

/-- Composing two bounded families of continuous linear maps, uniformly equicontinuous on a set,
gives a family uniformly equicontinuous on that set. -/
theorem UniformEquicontinuousOn.clm_comp {S : Set β} {A : ι → β → F →L[𝕜] G}
    {B : ι → β → E →L[𝕜] F} {K C : ℝ≥0} (hA : UniformEquicontinuousOn A S)
    (hB : UniformEquicontinuousOn B S) (hK : ∀ i, ∀ y ∈ S, ‖A i y‖ ≤ K)
    (hC : ∀ i, ∀ y ∈ S, ‖B i y‖ ≤ C) :
    UniformEquicontinuousOn (fun i y ↦ (A i y).comp (B i y)) S := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  have hη : 0 < ε / (2 * (C + K + 1)) := by positivity
  filter_upwards [hA _ (Metric.dist_mem_uniformity hη), hB _ (Metric.dist_mem_uniformity hη),
    mem_inf_of_right (mem_principal_self (S ×ˢ S))] with ⟨y, y'⟩ h₁ h₂ hS i
  refine hεU ?_
  have e₁ := (h₁ i).le
  have e₂ := (h₂ i).le
  dsimp only at e₁ e₂ ⊢
  rw [dist_eq_norm] at e₁ e₂ ⊢
  -- The composite varies by the variation of each factor times a bound on the other.
  have hid : (A i y).comp (B i y) - (A i y').comp (B i y') =
      (A i y - A i y').comp (B i y) + (A i y').comp (B i y - B i y') := by ext v; simp
  rw [hid]
  calc _ ≤ _ := norm_add_le_of_le (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ ε / (2 * (C + K + 1)) * C + K * (ε / (2 * (C + K + 1))) := by
        gcongr
        · exact hC i y hS.1
        · exact hK i y' hS.2
    _ ≤ ε / 2 := TauCeti.div_mul_add_mul_div_le_half hε.le (by positivity) (by linarith)
    _ < ε := half_lt_self hε
