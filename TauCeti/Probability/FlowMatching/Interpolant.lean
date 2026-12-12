/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Interpolants of coupled points

For a pair `z = (x₀, x₁)`, the interpolant with schedules `α`, `β` is
`α t • x₁ + β t • x₀`. The first coordinate is the source and the second is the target.
Pushing a coupling forward by this map gives a path of laws; the coefficients `(0, 1)` and
`(1, 0)` recover its source and target marginals, respectively.
-/

public section

namespace TauCeti

section Algebra

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The scheduled interpolant of a source point `z.1` and a target point `z.2`. -/
def interpolant (α β : ℝ → ℝ) (t : ℝ) (z : E × E) : E :=
  α t • z.2 + β t • z.1

/-- The defining formula of the scheduled interpolant. -/
theorem interpolant_def (α β : ℝ → ℝ) (t : ℝ) (z : E × E) :
    interpolant α β t z = α t • z.2 + β t • z.1 :=
  (rfl)

variable [MeasurableSpace E]

/-- Zero signal and unit source coefficient recover the first marginal of a coupling. -/
@[simp]
theorem map_interpolant_eq_fst (π : MeasureTheory.Measure (E × E)) {α β : ℝ → ℝ} {t : ℝ}
    (hα : α t = 0) (hβ : β t = 1) :
    π.map (interpolant α β t) = π.fst := by
  have h : interpolant (E := E) α β t = Prod.fst := by
    funext z
    simp [interpolant_def, hα, hβ]
  rw [h, MeasureTheory.Measure.fst]

/-- Unit signal and zero source coefficient recover the second marginal of a coupling. -/
@[simp]
theorem map_interpolant_eq_snd (π : MeasureTheory.Measure (E × E)) {α β : ℝ → ℝ} {t : ℝ}
    (hα : α t = 1) (hβ : β t = 0) :
    π.map (interpolant α β t) = π.snd := by
  have h : interpolant (E := E) α β t = Prod.snd := by
    funext z
    simp [interpolant_def, hα, hβ]
  rw [h, MeasureTheory.Measure.snd]

end Algebra

section Topology

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E]

/-- At each time the interpolant is continuous in the coupled points. -/
@[fun_prop]
theorem continuous_interpolant [ContinuousConstSMul ℝ E] (α β : ℝ → ℝ) (t : ℝ) :
    Continuous (interpolant (E := E) α β t) := by
  simp only [funext (interpolant_def α β t)]
  fun_prop

/-- Continuous schedules give an interpolant jointly continuous in time and the coupled points. -/
@[fun_prop]
theorem continuous_uncurry_interpolant [ContinuousSMul ℝ E] {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    Continuous (fun q : ℝ × (E × E) ↦ interpolant α β q.1 q.2) := by
  simp only [interpolant_def]
  fun_prop

end Topology

section Measurability

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
  [MeasurableSpace E] [MeasurableAdd₂ E]

/-- At each time the interpolant is measurable in the coupled points. -/
@[fun_prop]
theorem measurable_interpolant [MeasurableConstSMul ℝ E] (α β : ℝ → ℝ) (t : ℝ) :
    Measurable (interpolant (E := E) α β t) := by
  simp only [funext (interpolant_def α β t)]
  fun_prop

/-- Measurable schedules give an interpolant jointly measurable in time and the coupled points. -/
@[fun_prop]
theorem measurable_uncurry_interpolant [MeasurableSMul₂ ℝ E] {α β : ℝ → ℝ}
    (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun q : ℝ × (E × E) ↦ interpolant α β q.1 q.2) := by
  simp only [interpolant_def]
  fun_prop

end Measurability

end TauCeti
