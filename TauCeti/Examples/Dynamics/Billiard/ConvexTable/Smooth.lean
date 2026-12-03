/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
import TauCeti.Examples.Dynamics.Billiard.ConvexTable.ChordLength

/-!
# Regularity of the billiard lift of the circle: checks

Checks for `TauCeti.ConvexTable.contDiffOn_billiardLift` on the circle
`TauCeti.ConvexTable.circle R` of radius `R`, a table of class `C^∞`, whose lift is
`F(s, δ) = (s + 2Rδ, δ)` on the open strip:

* the lift of the circle is smooth on the open strip;
* the partial derivatives of `s₁` are `∂s₁/∂δ = 2R` and `∂s₁/∂s = 1`;
* the general formula `∂s₁/∂s = (κL − sin δ) / sin δ₁`
  (`TauCeti.ConvexTable.hasDerivAt_exitParam_left`) gives `(2 sin δ − sin δ) / sin δ = 1`, with
  `κ = 1/R` and `L = 2R sin δ`.
-/

public section

noncomputable section

open Set Filter Topology TauCeti ConvexTable
open scoped ContDiff

namespace TauCeti.Examples.ConvexTableSmooth

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- The billiard lift of the circle, a table of class `C^∞`, is smooth on the open strip. -/
example : ContDiffOn ℝ ∞ (circle R).billiardLift (univ ×ˢ Ioo 0 Real.pi) :=
  (circle R).contDiffOn_billiardLift (n := ∞) (by simp)

/-- On the circle, `∂s₁/∂δ = 2R`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun δ' => ((circle R).billiardLift (s, δ')).1) (2 * R) δ := by
  have h : (fun δ' => s + 2 * R * δ') =ᶠ[𝓝 δ] fun δ' => ((circle R).billiardLift (s, δ')).1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with δ' hδ'
    rw [billiardLift_circle R s hδ']
  simpa using ((hasDerivAt_id δ).const_mul (2 * R)).const_add s |>.congr_of_eventuallyEq h.symm

/-- On the circle, `∂s₁/∂s = 1`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => ((circle R).billiardLift (s', δ)).1) 1 s := by
  have h : (fun s' => s' + 2 * R * δ) = fun s' => ((circle R).billiardLift (s', δ)).1 := by
    funext s'
    rw [billiardLift_circle R s' hδ]
  rw [← h]
  exact (hasDerivAt_id s).add_const _

/-- On the circle the general formula `∂s₁/∂s = (κL − sin δ) / sin δ₁`, with `κ = 1/R`,
`L = 2R sin δ` and `δ₁ = δ`, evaluates to `(2 sin δ − sin δ) / sin δ = 1`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    ((circle R).curvature s * ‖circle R ((circle R).billiardLift (s, δ)).1 - circle R s‖ -
      Real.sin δ) / Real.sin ((circle R).billiardLift (s, δ)).2 = 1 := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'
  have hL := ConvexTableChordLength.chordLength_circle_billiardLift R s hδ
  rw [chordLength_def] at hL
  rw [hL, curvature_circle, billiardLift_circle R s hδ]
  field_simp
  ring

/-- On the circle the exit parameter has derivative `1` in the base point, obtained from the
general formula `TauCeti.ConvexTable.hasDerivAt_exitParam_left`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => (circle R).exitParam s' δ) 1 s := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'
  have h := (circle R).hasDerivAt_exitParam_left (s := s) le_top hδ
  have hL := ConvexTableChordLength.chordLength_circle_billiardLift R s hδ
  rw [chordLength_def] at hL
  rw [hL, curvature_circle, billiardLift_circle R s hδ] at h
  convert h using 1
  field_simp
  ring

end TauCeti.Examples.ConvexTableSmooth
