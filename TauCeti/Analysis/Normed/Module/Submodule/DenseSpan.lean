/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

import TauCeti.Analysis.Normed.Module.Submodule.InfDist

/-!
# Dense spans

Over a nontrivially normed field, a set within bounded distance of every point of a seminormed
space has dense span (`Submodule.dense_span_of_exists_dist_le`): the distance to the span is
bounded and absolutely homogeneous, so it vanishes.
-/

public section

namespace Submodule

open Metric

variable {𝕜 E : Type*} [SeminormedAddCommGroup E]

/-- If closed balls of a fixed radius centered at the points of `s` cover the space, the span of
`s` is dense. -/
theorem dense_span_of_exists_dist_le [NontriviallyNormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {s : Set E} {r : ℝ} (hcover : ∀ x : E, ∃ y ∈ s, dist x y ≤ r) :
    Dense (span 𝕜 s : Set E) := by
  have hle (x : E) : infDist x (span 𝕜 s : Set E) ≤ r := by
    obtain ⟨y, hy, hxy⟩ := hcover x
    exact (infDist_le_dist_of_mem (subset_span hy)).trans hxy
  refine fun x ↦ (mem_closure_iff_infDist_zero ⟨0, zero_mem _⟩).2 <|
    le_antisymm (not_lt.1 fun hpos ↦ ?_) infDist_nonneg
  -- A point at positive distance has multiples at arbitrarily large distance.
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (r / infDist x (span 𝕜 s : Set E))
  exact ((div_lt_iff₀ hpos).1 hc).not_ge ((span 𝕜 s).infDist_smul c x ▸ hle (c • x))

end Submodule
