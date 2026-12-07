/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength

/-!
# The chord length of the circle: checks

Checks for `TauCeti.ConvexTable.chordLength` on the circle `TauCeti.ConvexTable.circle R` of
radius `R`, whose billiard lift is `F(s, δ) = (s + 2Rδ, δ)`:

* `L(s, s₁) = 2R sin((s₁ − s)/(2R))` for `s ≤ s₁ ≤ s + 2πR`;
* `∂L/∂s₁ = cos δ` at `s₁ = s + 2Rδ`;
* `∂_{s₁}∂_s L = sin²δ / L = sin δ / (2R)` at `s₁ = s + 2Rδ`;
* on the diagonal `L` is not differentiable, with one-sided derivative `+1` in `s₁` from the right.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableChordLength

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- On the circle, `L(s, s₁) = 2R sin((s₁ − s)/(2R))` for `s ≤ s₁ ≤ s + 2πR`. -/
theorem chordLength_circle {s s₁ : ℝ} (h : s₁ ∈ Icc s (s + 2 * Real.pi * R)) :
    (circle R).chordLength s s₁ = 2 * R * Real.sin ((s₁ - s) / (2 * R)) := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hn := StrictConvexBilliardTable.norm_circle_sub (hR := hR) s s₁
  rw [StrictConvexBilliardTable.circle_apply, StrictConvexBilliardTable.circle_apply] at hn
  rw [chordLength_def, circle_apply, circle_apply, hn, abs_of_nonneg]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact div_nonneg (sub_nonneg.2 h.1) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith [h.2]

/-- On the circle the chord leaving at the angle `δ` has length `L = 2R sin δ`. -/
theorem chordLength_circle_billiardLift (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (circle R).chordLength s ((circle R).billiardLift (s, δ)).1 = 2 * R * Real.sin δ := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  rw [billiardLift_circle R s hδ, chordLength_circle R ⟨by nlinarith [hδ.1], by nlinarith [hδ.2]⟩]
  congr 2
  field_simp
  ring

/-- On the circle, `∂L/∂s₁ = cos δ` at `s₁ = s + 2Rδ`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt ((circle R).chordLength s) (Real.cos δ) (s + 2 * R * δ) := by
  simpa [billiardLift_circle R s hδ] using (circle R).hasDerivAt_chordLength_right (s := s) hδ

/-- On the circle, `∂_{s₁}∂_s L = sin²δ / L = sin δ / (2R)` at `s₁ = s + 2Rδ`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t => deriv (fun s' => (circle R).chordLength s' t) s)
      (Real.sin δ / (2 * R)) (s + 2 * R * δ) := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2
  have h := (circle R).hasDerivAt_deriv_chordLength_left (s := s) hδ
  rw [chordLength_circle_billiardLift R s hδ, billiardLift_circle R s hδ] at h
  convert h using 1
  field_simp

/-- On the diagonal, the one-sided derivative of `L(s, ·)` from the right is `+1`, and `L(s, ·)`
is not differentiable at `s`. -/
example (s : ℝ) :
    HasDerivWithinAt ((circle R).chordLength s) 1 (Ici s) s ∧
      ¬DifferentiableAt ℝ ((circle R).chordLength s) s :=
  ⟨(circle R).hasDerivWithinAt_chordLength_Ici s,
    (circle R).not_differentiableAt_chordLength_self s⟩

end TauCeti.Examples.ConvexTableChordLength
