/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-!
# Regret matching

`TauCeti.rmStrategy` normalizes the positive parts of the regret scores, with a uniform
fallback when their sum is zero. `TauCeti.rmStrategy_mem_simplex` uses
`TauCeti.mem_simplex_iff` to show that this is a mixed strategy on a finite nonempty action type.

## References

* S. Hart and A. Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated Equilibrium*
  (2000), Section 4(c).
-/

public section

open scoped BigOperators

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The regret-matching strategy for scores `R`: play proportionally to `(R i)⁺` when their
sum is positive, and uniformly otherwise. -/
noncomputable def rmStrategy (R : ι → ℝ) (i : ι) : ℝ :=
  if 0 < ∑ j, (R j)⁺ then (R i)⁺ / ∑ j, (R j)⁺ else (Fintype.card ι : ℝ)⁻¹

/-- The probability of action `i` under `rmStrategy R` is its normalized positive regret,
or the uniform weight if the total positive regret vanishes. -/
@[simp]
theorem rmStrategy_apply (R : ι → ℝ) (i : ι) :
    rmStrategy R i = if 0 < ∑ j, (R j)⁺ then (R i)⁺ / ∑ j, (R j)⁺
      else (Fintype.card ι : ℝ)⁻¹ := by
  rfl

/-- On a nonempty finite action type, `rmStrategy R` is a point of `simplex ι`. -/
theorem rmStrategy_mem_simplex [Nonempty ι] (R : ι → ℝ) : rmStrategy R ∈ simplex ι := by
  by_cases h : 0 < ∑ i, (R i)⁺
  · rw [mem_simplex_iff]
    simp only [rmStrategy_apply, ite_eq_left h]
    refine ⟨fun i ↦ div_nonneg (posPart_nonneg (R i)) h.le, ?_⟩
    rw [← Finset.sum_div, div_self h.ne']
  · have hb : (fun i : ι ↦ (Convexity.StdSimplex.barycenter (K := ℝ)).weights i) ∈
        simplex ι := by
      rw [simplex_def]
      exact ⟨Convexity.StdSimplex.barycenter, rfl⟩
    have heq : rmStrategy R = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ :=
      funext fun i ↦ by simp only [rmStrategy_apply, ite_eq_right h]
    rw [heq]
    simpa only [Convexity.StdSimplex.weights_barycenter_apply] using hb

end TauCeti
