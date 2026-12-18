/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability of weight normalization

`TauCeti.measurable_normalizeWeights` proves that `TauCeti.normalizeWeights`
is measurable on finite real weight vectors, including at zero total.
-/

public section

namespace TauCeti

/-- Weight normalization is measurable on the whole space of real weight vectors. -/
@[fun_prop]
theorem measurable_normalizeWeights {ι : Type*} [Fintype ι] :
    Measurable (normalizeWeights (R := ℝ) (ι := ι)) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [normalizeWeights_apply]
  exact (measurable_pi_apply i).div
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

end TauCeti
