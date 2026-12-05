/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.PhaseMeasure

/-!
# The invariant measure of the phase cylinder: checks

Checks for `TauCeti.phaseMeasure`:

* `μ_A(A) = ℓ · ∫₀^π sin δ dδ = 2ℓ` for the phase cylinder `A = AddCircle ℓ × (0, π)`;
* the states leaving at an angle `δ ∈ (0, π/2)` carry half of the mass, `ℓ`;
* the support of `μ_A` is the closed cylinder: a state of the boundary circle `δ = 0` lies in it
  although that circle is null, and a state with `δ = 3π/2` does not.
-/

public section

noncomputable section

open Set MeasureTheory TauCeti

namespace TauCeti.Examples.PhaseMeasure

variable (ℓ : ℝ) [Fact (0 < ℓ)]

/-- `μ_A(A) = 2ℓ`. -/
example : phaseMeasure ℓ (univ ×ˢ Ioo 0 Real.pi) = ENNReal.ofReal (2 * ℓ) := by
  rw [phaseMeasure_univ_prod_Ioo ℓ le_rfl Real.pi_pos.le le_rfl]
  norm_num [mul_comm]

/-- The states leaving at an angle `δ ∈ (0, π/2)` have mass `ℓ`: `∫₀^{π/2} sin δ dδ = 1`. -/
example : phaseMeasure ℓ (univ ×ˢ Ioo 0 (Real.pi / 2)) = ENNReal.ofReal ℓ := by
  rw [phaseMeasure_univ_prod_Ioo ℓ le_rfl (by positivity) (by linarith [Real.pi_pos])]
  simp

/-- The state `(0, 0)` of the boundary circle `δ = 0` lies in the support of `μ_A`, though the
circle itself is a null set. -/
example : ((0 : AddCircle ℓ), (0 : ℝ)) ∈ (phaseMeasure ℓ).support ∧
    phaseMeasure ℓ (univ ×ˢ {0}) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [support_phaseMeasure]
    exact ⟨mem_univ _, le_rfl, Real.pi_pos.le⟩
  · rw [phaseMeasure_prod, sinAngleMeasure_apply (measurableSet_singleton 0)]
    simp

/-- The state `(0, 3π/2)` lies outside the support of `μ_A`. -/
example : ((0 : AddCircle ℓ), 3 * Real.pi / 2) ∉ (phaseMeasure ℓ).support := by
  rw [support_phaseMeasure]
  exact fun h => absurd h.2.2 (by linarith [Real.pi_pos])

end TauCeti.Examples.PhaseMeasure
