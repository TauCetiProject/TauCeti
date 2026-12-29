/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import TauCeti.Dynamics.Billiard.ConvexTable.RotationNumber
import TauCeti.Examples.Dynamics.Billiard.ConvexTable.RotationalInvariantCurve

/-!
# Rotation numbers of the rotational invariant curves of the circular billiard

Checks for `TauCeti.ConvexTable.exists_tendsto_of_isRotationalInvariantCurve` on the circle of
radius `R`: the curve `δ = c`, `0 < c < π`, has rotation number `2Rc / ℓ = c / π`, where `ℓ = 2πR`.
For `c = π / 3` this is `1 / 3`.
-/

public section

open Filter Set Topology TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableRotationNumber

variable {R : ℝ} [Fact (0 < 2 * Real.pi * R)] {c : ℝ}

/-- On the circular table, the billiard lift moves a state with angle `c` by `2Rc` at each
collision. -/
theorem iterate_billiardLift_circle (hc : c ∈ Ioo 0 Real.pi) (s : ℝ) (n : ℕ) :
    (circle R).billiardLift^[n] (s, c) = (s + n * (2 * R * c), c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, billiardLift_circle R _ hc]
    push_cast
    ring_nf

/-- Along the curve `δ = c` of the circular table, the average displacement per collision, measured
in perimeters, tends to `c / π`. -/
theorem tendsto_iterate_billiardLift_circle (hc : c ∈ Ioo 0 Real.pi) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (((circle R).billiardLift^[n] (s, c)).1 - s) / (n * (2 * Real.pi * R)))
      atTop (𝓝 (c / Real.pi)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hR : R ≠ 0 := (Real.pos_of_fact_two_pi_mul_pos (R := R)).ne'
  rw [iterate_billiardLift_circle hc]
  field_simp
  ring

/-- The number that the theorem gives for the curve `δ = c` of the circular table is `c / π`. -/
example (hc : c ∈ Ioo 0 Real.pi) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ρ = c / Real.pi ∧ ∀ s : ℝ,
      Tendsto (fun n : ℕ ↦ (((circle R).billiardLift^[n] (s, c)).1 - s) / (n * (2 * Real.pi * R)))
        atTop (𝓝 ρ) := by
  obtain ⟨ρ, hρ, h⟩ := (circle R).exists_tendsto_of_isRotationalInvariantCurve le_top
    (by rintro ⟨θ, δ⟩ rfl; exact ⟨mem_univ _, hc⟩)
    (ConvexTableRotationalInvariantCurve.isRotationalInvariantCurve_circle hc)
  exact ⟨ρ, hρ, tendsto_nhds_unique (h 0 c rfl) (tendsto_iterate_billiardLift_circle hc 0),
    fun s ↦ h s c rfl⟩

/-- The curve `δ = π / 3` of the circular table has rotation number `1 / 3`. -/
example (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (((circle R).billiardLift^[n] (s, Real.pi / 3)).1 - s) /
      (n * (2 * Real.pi * R))) atTop (𝓝 (1 / 3)) := by
  have h := tendsto_iterate_billiardLift_circle (R := R) (c := Real.pi / 3)
    ⟨by positivity, div_lt_self Real.pi_pos (by norm_num)⟩ s
  rwa [div_div_cancel_left₀ Real.pi_ne_zero, ← one_div] at h

end TauCeti.Examples.ConvexTableRotationNumber
