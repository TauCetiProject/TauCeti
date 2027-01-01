/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.PerimeterVariation
public import TauCeti.Dynamics.Billiard.ConvexTable.SecondOrbit
import TauCeti.Examples.Dynamics.Billiard.ConvexTable.PeriodicConfiguration

/-!
# Birkhoff's second periodic orbit: checks

Checks for `TauCeti.ConvexTable.exists_two_periodic_orbits` and
`TauCeti.ConvexTable.perimeterVariation`.

* A table of class `C¹` has two periodic configurations of the type `(2, 4)`, which is not coprime.
* On the unit circle the configurations of type `(1, 2)` with equal gaps `π` starting at `0` and at
  `π/2`, two perpendicular diameters, are periodic and are not related by a shift and a translation.
* At the wholly collapsed configuration of type `(1, 3)` with gaps `0`, `0`, `ℓ`, the first
  variation of the perimeter towards the configuration with equal gaps is `4ℓ/3`. So this
  configuration is not stationary, although all its chords vanish.
-/

public section

noncomputable section

open Set TauCeti ConvexTable
open scoped RealInnerProductSpace

namespace TauCeti.Examples.ConvexTableSecondOrbit

variable {ℓ : ℝ} [Fact (0 < ℓ)]

/-- A table of class `C¹` and a type which is not coprime. -/
example (T : ConvexTable 1 ℓ) :
    ∃ s s' : ℤ → ℝ, T.IsPeriodicConfiguration 2 4 s ∧ T.IsPeriodicConfiguration 2 4 s' ∧
      ∀ m n : ℤ, ∃ j : ℤ, s' j ≠ s (j + m) + n * ℓ :=
  T.exists_two_periodic_orbits two_pos (by norm_num)

/-- The unit circle has positive perimeter. -/
local instance fact_two_pi_mul_one_pos : Fact (0 < 2 * Real.pi * 1) := ⟨by positivity⟩

/-- Two perpendicular diameters of the unit circle are geometrically distinct periodic
configurations of type `(1, 2)`. -/
example : let s := equalGapConfiguration (2 * Real.pi * 1) 1 2
    (circle 1).IsPeriodicConfiguration 1 2 (s 0) ∧
      (circle 1).IsPeriodicConfiguration 1 2 (s (Real.pi / 2)) ∧
      ∀ m n : ℤ, ∃ j : ℤ, s (Real.pi / 2) j ≠ s 0 (j + m) + n * (2 * Real.pi * 1) := by
  intro s
  have hper (c : ℝ) : (circle 1).IsPeriodicConfiguration 1 2 (s c) :=
    (ConvexTablePeriodicConfiguration.isPeriodicConfiguration_circle_iff 1 one_pos one_lt_two).2
      ⟨c, rfl⟩
  refine ⟨hper _, hper _, fun m n => ⟨0, fun h => ?_⟩⟩
  simp only [s, equalGapConfiguration_apply] at h
  push_cast at h
  have h' : Real.pi * (1 : ℤ) = Real.pi * (2 * (m + 2 * n) : ℤ) := by
    push_cast
    linarith
  have h'' : (1 : ℤ) = 2 * (m + 2 * n) := by
    exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero h'
  omega

/-- The first variation at a wholly collapsed configuration of type `(1, 3)`, towards equal gaps. -/
example {k : ℕ∞} (T : ConvexTable k ℓ) :
    let s := quasiPeriodicExtend ℓ 1 (0 : Fin 3 → ℝ)
    T.perimeterVariation 3 s (equalGapConfiguration ℓ 1 3 0 - s) = 4 * ℓ / 3 := by
  intro s
  have hs (j : ℤ) : s j = (j / 3 : ℤ) * ℓ := by simp [s, quasiPeriodicExtend_apply]
  have h₀ : s 0 = 0 := by simp [hs]
  have h₁ : s 1 = 0 := by simp [hs]
  have h₂ : s 2 = 0 := by simp [hs]
  have h₃ : s 3 = ℓ := by simp [hs]
  have hone : ⟪deriv T 0, deriv T 0⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, T.norm_deriv, one_pow]
  have hD : T.closedChordDir 0 ℓ = -deriv T 0 := by
    simpa only [zero_add] using T.closedChordDir_self_add_period 0
  have hτ : deriv T ℓ = deriv T 0 := by simpa only [zero_add] using T.periodic_deriv 0
  rw [perimeterVariation_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, one_add_one_eq_two,
    show (2 : ℤ) + 1 = 3 by norm_num, Pi.sub_apply, h₀, h₁, h₂, h₃, closedChordDir_self, hD,
    hτ, inner_neg_right, hone, equalGapConfiguration_apply]
  push_cast
  ring

end TauCeti.Examples.ConvexTableSecondOrbit
