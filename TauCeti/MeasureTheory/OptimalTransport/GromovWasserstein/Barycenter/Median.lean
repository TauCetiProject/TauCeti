/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Barycenter.Unit
public import TauCeti.Analysis.Convex.WeightedMedian

/-!
# Weighted medians for singleton Gromov–Wasserstein barycenters

A finite weighted sum of absolute deviations is minimized exactly where neither open half-line
has more than half the total weight. Input values may coincide and weights may vanish.
For singleton Gromov–Wasserstein inputs at exponent one, the same condition characterizes
all feasible joint minimizers, for every entropy coefficient.
-/

public section

open Finset Set

namespace TauCeti

/-- For singleton inputs and exponent one, a feasible joint solution minimizes the regularized
GW objective exactly when its kernel value is a weighted median of the input values. -/
theorem isMinOn_finiteGromovWassersteinBarycenterObjective_unique_one_iff {ι J : Type*}
    [Fintype ι] [Unique ι]
    [Fintype J] {η : J → Type*} [∀ j, Fintype (η j)] [∀ j, Unique (η j)] (ε : ℝ)
    (w : PMF J) (μ : PMF ι) (ν : ∀ j, PMF (η j)) (A : ∀ j, η j × η j → ℝ)
    (x : (ι × ι → ℝ) × (∀ j, ι × η j → ℝ)) (hx : ∀ j, x.2 j ∈ RealPlans μ (ν j)) :
    IsMinOn (finiteGromovWassersteinBarycenterObjective 1 ε w μ ν A)
      {y | ∀ j, y.2 j ∈ RealPlans μ (ν j)} x ↔
      (∑ j, if A j default < x.1 default then (w j).toReal else 0) ≤ 1 / 2 ∧
      (∑ j, if x.1 default < A j default then (w j).toReal else 0) ≤ 1 / 2 := by
  rw [isMinOn_finiteGromovWassersteinBarycenterObjective_unique_iff _ _ _ _ _ _ _ hx]
  simp only [Real.rpow_one]
  rw [isMinOn_sum_weighted_abs_iff (fun j ↦ (w j).toReal) (fun j ↦ A j default)
    (fun _ ↦ ENNReal.toReal_nonneg), w.sum_toReal_eq_one]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

end TauCeti
