/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.Ehrling

/-!
# Continuity of operator families through a compact operator

Let `i : X → Y` be a compact operator and `j : Y → Z` an injective continuous linear map. A family
`f a : E → X` of continuous linear maps, bounded in operator norm on a set `s` of parameters, whose
composites `j ∘ i ∘ f a` depend continuously on `a ∈ s` in operator norm, has composites
`i ∘ f a` that already depend continuously on `a ∈ s` in operator norm
(`IsCompactOperator.continuousOn_comp_of_continuousOn_comp`). This is a consequence of Ehrling's
inequality `‖i x‖ ≤ ε ‖x‖ + C_ε ‖j (i x)‖`
(`IsCompactOperator.exists_norm_le_mul_norm_add_mul_norm`).

The typical instance is a family of operators `f a : E → H^t` into a Sobolev space on a compact
base, bounded uniformly in `a`, which is known to depend continuously on `a` only as operators into
a weaker space `H^r`, `r < t`: then it depends continuously on `a` as operators into every
intermediate space `H^s`, `r ≤ s < t`, since the inclusion `H^t ⊆ H^s` is compact by Rellich's
theorem. Continuity, and hence measurability, of such a family in the parameter is what is needed
to integrate it, as for approximate resolvents depending on a spectral parameter.

## Main declarations

* `IsCompactOperator.continuousOn_comp_of_continuousOn_comp`: continuity through a compact
  operator.
-/

public section

namespace IsCompactOperator

open Filter
open scoped Topology

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
variable [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- **Continuity through a compact operator.** Let `i : X → Y` be compact and `j : Y → Z`
injective, and let `f a : E → X` be continuous linear maps with operator norms at most `C` for
`a ∈ s`. If `a ↦ j ∘ i ∘ f a` is continuous on `s` in operator norm, so is `a ↦ i ∘ f a`. -/
theorem continuousOn_comp_of_continuousOn_comp {E α : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace α] {i : X →L[𝕜] Y} (hi : IsCompactOperator i)
    {j : Y →L[𝕜] Z} (hj : Function.Injective j) {f : α → E →L[𝕜] X} {s : Set α} {C : ℝ}
    (hf : ∀ a ∈ s, ‖f a‖ ≤ C) (hjif : ContinuousOn (fun a ↦ (j ∘L i) ∘L f a) s) :
    ContinuousOn (fun a ↦ i ∘L f a) s := by
  intro a ha
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set C₀ := max C 0
  have : 0 ≤ C₀ := le_max_right C 0
  -- Ehrling's inequality with a constant small enough for the bounded part.
  obtain ⟨D, hD, hEhr⟩ :=
    (hi : IsCompactOperator (i : X →ₗ[𝕜] Y)).exists_norm_le_mul_norm_add_mul_norm
    hj (ε := ε / (4 * (C₀ + 1))) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (hjif a ha) (ε / (2 * (D + 1))) (by positivity),
    self_mem_nhdsWithin] with b hb hbs
  rw [dist_eq_norm] at hb ⊢
  have hfab : ‖f b - f a‖ ≤ 2 * C₀ := (norm_sub_le _ _).trans (by
    linarith [(hf b hbs).trans (le_max_left C 0), (hf a ha).trans (le_max_left C 0)])
  have hle : ‖i ∘L f b - i ∘L f a‖ ≤
      ε / (4 * (C₀ + 1)) * (2 * C₀) + D * (ε / (2 * (D + 1))) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have h1 := hEhr ((f b - f a) v)
    have h2 : ‖(f b - f a) v‖ ≤ 2 * C₀ * ‖v‖ :=
      ((f b - f a).le_opNorm v).trans (mul_le_mul_of_nonneg_right hfab (norm_nonneg v))
    have h3 : ‖j (i ((f b - f a) v))‖ ≤ ε / (2 * (D + 1)) * ‖v‖ := by
      rw [← ContinuousLinearMap.comp_sub] at hb
      exact ((((j ∘L i) ∘L (f b - f a))).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hb.le (norm_nonneg v))
    rw [← ContinuousLinearMap.comp_sub]
    calc ‖i ((f b - f a) v)‖
        ≤ ε / (4 * (C₀ + 1)) * (2 * C₀ * ‖v‖) + D * (ε / (2 * (D + 1)) * ‖v‖) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
            (mul_le_mul_of_nonneg_left h3 hD))
      _ = _ := by ring
  refine hle.trans_lt ?_
  have h1 : ε / (4 * (C₀ + 1)) * (2 * C₀) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : D * (ε / (2 * (D + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end IsCompactOperator
