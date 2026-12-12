/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Bilinear maps defined by interval integrals

The evaluation maps can describe ordinary continuous paths or weighted paths vanishing at zero.
-/

public section

open MeasureTheory

namespace TauCeti

/-- Assemble a bounded bilinear map from its interval-integral evaluations. The input evaluation
may extend paths off the interval, and the output evaluation may include a time-dependent weight. -/
theorem exists_bilinear_of_intervalIntegral {V X Y ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (t : ι → ℝ)
    (ev : ι → V →ₗ[ℝ] X) (sep : ∀ {w z}, (∀ i, ev i w = ev i z) → w = z)
    (input : ℝ → V →ₗ[ℝ] X) (B : X →L[ℝ] X →L[ℝ] Y) (S : ℝ → Y →L[ℝ] X)
    (weight : ι → ℝ) (J : V → V → V)
    (hJ : ∀ w z i, ev i (J w z) = weight i •
      ∫ s in 0..t i, S (t i - s) (B (input s w) (input s z)))
    (hint : ∀ w z i, IntervalIntegrable (fun s ↦ S (t i - s) (B (input s w) (input s z)))
      volume 0 (t i)) {C : ℝ} (hC : ∀ w z, ‖J w z‖ ≤ C * ‖w‖ * ‖z‖) :
    ∃ D : V →L[ℝ] V →L[ℝ] V, (∀ w z, ‖D w z‖ ≤ C * ‖w‖ * ‖z‖) ∧
      ∀ w z i, ev i (D w z) = weight i •
        ∫ s in 0..t i, S (t i - s) (B (input s w) (input s z)) := by
  let L : V →ₗ[ℝ] V →ₗ[ℝ] V := LinearMap.mk₂ ℝ J
    (fun w v z ↦ sep fun i ↦ by
      simp only [map_add, hJ, add_apply, intervalIntegral.integral_add (hint w z i) (hint v z i),
        smul_add])
    (fun c w z ↦ sep fun i ↦ by
      simp only [map_smul, hJ, smul_apply, intervalIntegral.integral_smul, smul_comm c])
    (fun w z v ↦ sep fun i ↦ by
      simp only [map_add, hJ, intervalIntegral.integral_add (hint w z i) (hint w v i), smul_add])
    (fun c w z ↦ sep fun i ↦ by
      simp only [map_smul, hJ, intervalIntegral.integral_smul, smul_comm c])
  exact ⟨L.mkContinuous₂ C hC, hC, hJ⟩

end TauCeti
