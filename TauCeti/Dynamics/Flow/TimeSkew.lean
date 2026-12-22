/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Dynamics.Flow.Basic

/-!
# The time-skew equivalence of a real flow

The time-skew equivalence keeps the time coordinate and advances the state by that time. Its
inverse uses negative time. It commutes with applying any fixed time map to the state coordinate.
-/

public section

open MeasureTheory Function

namespace Flow

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The measurable equivalence taking `(s, x)` to `(s, ϕ s x)`. -/
def flowTimeSkewEquiv (ϕ : Flow ℝ X) : (ℝ × X) ≃ᵐ (ℝ × X) where
  toEquiv := Equiv.prodCongrRight fun s ↦ (ϕ.toHomeomorph s).toEquiv
  measurable_toFun := by
    convert measurable_fst.prodMk ϕ.cont'.measurable using 1
    funext z
    rcases z with ⟨s, x⟩
    simp [Equiv.prodCongrRight_apply]
  measurable_invFun := by
    convert measurable_fst.prodMk
      (ϕ.continuous (continuous_neg.comp continuous_fst) continuous_snd).measurable using 1
    funext z
    rcases z with ⟨s, x⟩
    simp [Equiv.prodCongrRight_symm, Equiv.prodCongrRight_apply, Homeomorph.coe_symm_toEquiv]

/-- Time skew advances the state while retaining the time coordinate. -/
@[simp] theorem flowTimeSkewEquiv_apply (ϕ : Flow ℝ X) (z : ℝ × X) :
    ϕ.flowTimeSkewEquiv z = (z.1, ϕ z.1 z.2) := by
  rcases z with ⟨s, x⟩
  simp [flowTimeSkewEquiv]

/-- The inverse time skew advances the state by negative time. -/
@[simp] theorem flowTimeSkewEquiv_symm_apply (ϕ : Flow ℝ X) (z : ℝ × X) :
    ϕ.flowTimeSkewEquiv.symm z = (z.1, ϕ (-z.1) z.2) := by
  rcases z with ⟨s, x⟩
  rw [← MeasurableEquiv.coe_toEquiv_symm]
  simp [flowTimeSkewEquiv, Equiv.prodCongrRight_symm, Homeomorph.coe_symm_toEquiv]

/-- Projecting the state after time skew evaluates the flow at the two input coordinates. -/
theorem snd_comp_flowTimeSkewEquiv (ϕ : Flow ℝ X) :
    Prod.snd ∘ ϕ.flowTimeSkewEquiv = Function.uncurry ϕ.toFun := by
  funext z
  simp [Function.uncurry]

/-- Time skew commutes with any fixed time map on the state coordinate. -/
theorem flowTimeSkewEquiv_semiconj (ϕ : Flow ℝ X) (t : ℝ) :
    Semiconj ϕ.flowTimeSkewEquiv (Prod.map id (ϕ t)) (Prod.map id (ϕ t)) := by
  intro z
  simp only [flowTimeSkewEquiv_apply, Prod.map_fst, Prod.map_snd, id_eq, Prod.map_apply]
  exact congrArg (Prod.mk z.1) (ϕ.apply_comm z.1 t z.2)

end Flow
