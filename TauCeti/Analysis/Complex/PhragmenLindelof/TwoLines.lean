/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Complex.Coordinates

/-!
# Entire functions of exponential type bounded on two lines

A bound on the real axis and on a second line through the origin extends to the whole
plane. This is useful for detecting unbounded rays of even entire functions, for example
the zonal Bessel functions. We iterate the horizontal estimate
`TauCeti.PhragmenLindelof.norm_le_mul_exp_abs_im_of_norm_le_exp` in the two directions.
At every point of the unit circle at least one of the distances to the lines is strictly
less than one, so compactness gives a uniform contraction of the exponential type.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti.PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {C : ℝ}

/-- An entire function of exponential type bounded by `C` on the real axis and on the line
`u ℝ` with `u` nonreal is bounded by `C` everywhere. -/
theorem norm_le_of_norm_le_on_two_lines {u : ℂ} {a B : ℝ} (hu : u.im ≠ 0)
    (hf : Differentiable ℂ f) (hg : ∀ z, ‖f z‖ ≤ B * Real.exp (a * ‖z‖))
    (hr : ∀ x : ℝ, ‖f x‖ ≤ C) (hl : ∀ x : ℝ, ‖f (u * x)‖ ≤ C) (z : ℂ) :
    ‖f z‖ ≤ C := by
  have hu₀ : u ≠ 0 := fun h => hu (by simp [h])
  have hC := (norm_nonneg _).trans (hr 0)
  obtain ⟨q, hq, hq₁, hd⟩ := exists_min_abs_im_le_mul_norm hu
  -- Apply the horizontal bound in both coordinates and use the nearer line.
  have step {b D : ℝ} (hb : 0 ≤ b) (h : ∀ w, ‖f w‖ ≤ D * Real.exp (b * ‖w‖)) (w : ℂ) :
      ‖f w‖ ≤ C * Real.exp (b * q * ‖w‖) := by
    have h₁ := norm_le_mul_exp_abs_im_of_norm_le_exp hf h hr w
    have h₂ := norm_le_mul_exp_abs_im_of_norm_le_exp (f := fun v => f (u * v))
      (a := b * ‖u‖) (B := D) (hf.comp (differentiable_id.const_mul u))
      (fun v => by simpa only [norm_mul, mul_assoc] using h (u * v)) hl (w / u)
    rw [mul_div_cancel₀ _ hu₀, mul_assoc] at h₂
    rw [mul_assoc]
    rcases min_le_iff.mp (hd w) with hw | hw
    · exact h₁.trans (by gcongr)
    · exact h₂.trans (by gcongr)
  -- Each iteration keeps the same prefactor C and reduces the type by q.
  have bound (k : ℕ) (w : ℂ) : ‖f w‖ ≤ C * Real.exp (|a| * q ^ k * ‖w‖) := by
    induction k generalizing w with
    | zero =>
      rw [pow_zero, mul_one]
      refine (step (abs_nonneg a) (D := B) ?_ w).trans ?_
      · have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hg 0)
        exact fun v => (hg v).trans (by gcongr; exact le_abs_self _)
      · gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hq₁.le
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact step (by positivity) ih w
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁
  simpa using ge_of_tendsto
    (((ht.const_mul |a|).mul_const ‖z‖).rexp.const_mul C) (Eventually.of_forall fun k => bound k z)

end TauCeti.PhragmenLindelof
