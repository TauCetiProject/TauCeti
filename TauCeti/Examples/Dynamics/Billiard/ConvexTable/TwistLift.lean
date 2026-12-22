/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.TwistLift
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The billiard map is a twist map: checks

Checks for `TauCeti.ConvexTable.isTwistLift_closedBilliardLift`:

* on the circle of radius `R`, whose exit parameter is `s₁ = s + 2Rδ`
  (`TauCeti.ConvexTable.exitParam_circle`), in the coordinate `y = -cos δ` the twist is
  `∂s₁/∂y = 2R / sin δ > 0`, and in the coordinate `v = cos δ` of the strictly convex billiard
  table it is `∂s₁/∂v = -2R / sin δ < 0`, a negative twist;
* for every convex table, composing `F'` with a deck translation `τ_ℓ^m` gives a twist lift, and
  the lift `τ_ℓ⁻¹ ∘ F'` is the translation `(s, 0) ↦ (s - ℓ, 0)` on `δ = 0` and the identity on
  `δ = π`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableTwistLift

attribute [local instance] Complex.finrank_real_complex_fact

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- On the circle, the exit parameter at the angle `arccos x` is `s + 2R arccos x`. -/
theorem exitParam_arccos_circle (s x : ℝ) :
    (circle R).exitParam s (Real.arccos x) = s + 2 * R * Real.arccos x :=
  exitParam_circle R s ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- On the circle, `∂s₁/∂y = 2R / sin δ` at `y = -cos δ`: a positive twist. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun y => (circle R).exitParam s (Real.arccos (-y)))
      (2 * R / Real.sin δ) (-Real.cos δ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have hc : Real.cos δ ∈ Ioo (-1) 1 := Real.mapsTo_cos_Ioo hδ
  have h₁ : HasDerivAt Real.arccos (-(1 / √(1 - Real.cos δ ^ 2))) (-(-Real.cos δ)) := by
    rw [neg_neg]
    exact Real.hasDerivAt_arccos hc.1.ne' hc.2.ne
  have hd := ((h₁.comp (-Real.cos δ) (hasDerivAt_neg (-Real.cos δ))).const_mul
    (2 * R)).const_add s
  have hev : (fun y => (circle R).exitParam s (Real.arccos (-y))) =
      fun y => s + 2 * R * Real.arccos (-y) :=
    funext fun y => exitParam_arccos_circle R s (-y)
  rw [hev]
  refine hd.congr_deriv ?_
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq hδ.1.le hδ.2.le]
  field_simp

/-- On the circle, `∂s₁/∂v = -2R / sin δ` at `v = cos δ`: in the coordinate `v` the twist is
negative. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun v => (circle R).exitParam s (Real.arccos v))
      (-(2 * R / Real.sin δ)) (Real.cos δ) := by
  have hc : Real.cos δ ∈ Ioo (-1) 1 := Real.mapsTo_cos_Ioo hδ
  have hev : (fun v => (circle R).exitParam s (Real.arccos v)) =
      fun v => s + 2 * R * Real.arccos v :=
    funext (exitParam_arccos_circle R s)
  have hd := ((Real.hasDerivAt_arccos (x := Real.cos δ) hc.1.ne' hc.2.ne).const_mul
    (2 * R)).const_add s
  rw [hev]
  refine hd.congr_deriv ?_
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq hδ.1.le hδ.2.le]
  ring

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- Composing the extended billiard lift with a deck translation `τ_ℓ^m` gives a twist lift. -/
example (m : ℤ) : IsTwistLift ℓ (T.closedBilliardLift.trans (stripDeck ℓ m (Icc 0 Real.pi))) :=
  T.isTwistLift_closedBilliardLift.trans_stripDeck m

/-- The lift `τ_ℓ⁻¹ ∘ F'` translates the line `δ = 0` by `-ℓ`. -/
example (s : ℝ) :
    (T.closedBilliardLift.trans (stripDeck ℓ (-1) (Icc 0 Real.pi)))
        (s, ⟨0, le_rfl, Real.pi_pos.le⟩) =
      (s - ℓ, ⟨0, le_rfl, Real.pi_pos.le⟩) := by
  simp [sub_eq_add_neg]

/-- The lift `τ_ℓ⁻¹ ∘ F'` is the identity on the line `δ = π`. -/
example (s : ℝ) :
    (T.closedBilliardLift.trans (stripDeck ℓ (-1) (Icc 0 Real.pi)))
        (s, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) =
      (s, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩) := by
  simp

end TauCeti.Examples.ConvexTableTwistLift
