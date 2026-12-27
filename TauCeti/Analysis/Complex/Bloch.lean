/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Hofer

/-!
# Bloch's theorem

**Bloch's theorem**: a function `f` holomorphic on the disc of radius `R` about `c` takes, on that
disc, all the values in some disc of radius `R ‖f'(c)‖ / 128`
(`DifferentiableOn.exists_ball_subset_image_ball`). The centre of the disc of values is `f(z)` for
some `z` in the disc, which need not be `c`: the functions `(exp (n z) - 1) / n` have derivative `1`
at `0` and omit the values `-1 / n`. The best constant is not known; `1 / 128` is not close to it.

The proof first treats the case in which `‖f'‖ ≤ 2 ‖f'(c)‖` on the disc
(`DifferentiableOn.ball_subset_image_ball_of_norm_deriv_le`). There the Schwarz lemma for `f'` shows
that `f` is close to its linearization on the disc of radius `R / 8`, so that `f` moves the boundary
circle of that disc away from `f(c)`, and the quantitative open mapping theorem applies; this gives
the constant `1 / 32`. Hofer's lemma, applied with radius `R / 4`, moves the centre to a point `z`
at distance at most `R / 2` from `c` at which the additional hypothesis holds on a disc of some
radius `ε ≤ R / 4` with `ε ‖f'(z)‖ ≥ R ‖f'(c)‖ / 4`. This costs the factor `4` between `1 / 32`
and `1 / 128`.

## References

* J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Graduate Texts in Mathematics
  **11**, Springer, 1978, Chapter XII, §1.
-/

public section

open Metric Set

namespace TauCeti

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- If `‖f'‖ ≤ 2 ‖f'(c)‖` on the disc of radius `R` about `c`, then on the disc of radius `R / 8`
the function `f` moves away from `f(c)` at the rate `‖f'(c)‖ / 2` at least. -/
private theorem half_norm_deriv_mul_norm_sub_le (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hbound : ∀ z ∈ ball c R, ‖deriv f z‖ ≤ 2 * ‖deriv f c‖) {z : ℂ}
    (hz : z ∈ closedBall c (R / 8)) : ‖deriv f c‖ / 2 * ‖z - c‖ ≤ ‖f z - f c‖ := by
  have hsub : closedBall c (R / 8) ⊆ ball c R := closedBall_subset_ball (by linarith)
  -- The Schwarz lemma bounds the variation of `f'` on the disc of radius `R / 8`.
  have hschwarz {w : ℂ} (hw : w ∈ closedBall c (R / 8)) :
      ‖deriv f w - deriv f c‖ ≤ 3 / 8 * ‖deriv f c‖ := by
    have hmaps : MapsTo (deriv f) (ball c R) (closedBall (deriv f c) (3 * ‖deriv f c‖)) :=
      fun w hw ↦ by
        rw [mem_closedBall_iff_norm]
        linarith [norm_sub_le (deriv f w) (deriv f c), hbound w hw]
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.deriv isOpen_ball) hmaps (hsub hw)
    rw [dist_eq_norm] at h
    refine h.trans ?_
    calc 3 * ‖deriv f c‖ / R * dist w c ≤ 3 * ‖deriv f c‖ / R * (R / 8) := by gcongr; exact hw
      _ = 3 / 8 * ‖deriv f c‖ := by field_simp
  -- So `f` is close to its linearization there.
  have hlin : ‖f z - f c - deriv f c * (z - c)‖ ≤ 3 / 8 * ‖deriv f c‖ * ‖z - c‖ := by
    have h := (convex_closedBall c (R / 8)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w ↦ f w - deriv f c * w) (f' := fun w ↦ deriv f w - deriv f c)
      (fun w hw ↦ ((hf.differentiableAt (isOpen_ball.mem_nhds (hsub hw))).hasDerivAt.sub
        (by simpa using (hasDerivAt_id w).const_mul (deriv f c))).hasDerivWithinAt)
      (fun w hw ↦ hschwarz hw) (mem_closedBall_self (by positivity)) hz
    convert h using 2
    ring
  have h1 : ‖deriv f c‖ * ‖z - c‖ - ‖f z - f c‖ ≤ ‖f z - f c - deriv f c * (z - c)‖ := by
    rw [← norm_mul, norm_sub_rev (f z - f c)]
    exact norm_sub_norm_le _ _
  have h2 : 0 ≤ ‖deriv f c‖ * ‖z - c‖ := by positivity
  linarith

/-- **Bloch's theorem under a derivative bound.** If `f` is holomorphic on the disc of radius `R`
about `c` and `‖f'‖ ≤ 2 ‖f'(c)‖` there, then `f` takes on that disc all the values in the disc of
radius `R ‖f'(c)‖ / 32` about `f(c)`. -/
theorem _root_.DifferentiableOn.ball_subset_image_ball_of_norm_deriv_le
    (hf : DifferentiableOn ℂ f (ball c R))
    (hbound : ∀ z ∈ ball c R, ‖deriv f z‖ ≤ 2 * ‖deriv f c‖) :
    ball (f c) (R * ‖deriv f c‖ / 32) ⊆ f '' ball c R := by
  rcases le_or_gt (R * ‖deriv f c‖) 0 with h0 | h0
  · rw [ball_eq_empty.2 (by linarith)]
    exact empty_subset _
  have hR : 0 < R := pos_of_mul_pos_left h0 (norm_nonneg _)
  have hM : 0 < ‖deriv f c‖ := pos_of_mul_pos_right h0 hR.le
  have hsub : closedBall c (R / 8) ⊆ ball c R := closedBall_subset_ball (by linarith)
  have hlow {z : ℂ} (hz : z ∈ closedBall c (R / 8)) :=
    half_norm_deriv_mul_norm_sub_le hR hf hbound hz
  have hball : ball (f c) (‖deriv f c‖ / 2 * (R / 8) / 2) ⊆ f '' closedBall c (R / 8) := by
    refine DiffContOnCl.ball_subset_image_closedBall (hf.mono ?_).diffContOnCl (by positivity)
      (fun z hz ↦ ?_) ?_
    · exact closure_ball_subset_closedBall.trans hsub
    · rw [← mem_sphere_iff_norm.1 hz]
      exact hlow (sphere_subset_closedBall hz)
    · have hev : ∀ᶠ z in nhdsWithin c {c}ᶜ, f z ≠ f c := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (closedBall_mem_nhds c (by positivity : 0 < R / 8))] with z hz hzc h
        have h' := hlow hzc
        rw [h, sub_self, norm_zero] at h'
        exact h'.not_gt (mul_pos (half_pos hM) (norm_pos_iff.2 (sub_ne_zero.2 hz)))
      exact hev.frequently.filter_mono nhdsWithin_le_nhds
  refine (ball_subset_ball (le_of_eq ?_)).trans (hball.trans (image_mono hsub))
  ring

/-- **Bloch's theorem.** A function holomorphic on the disc of radius `R` about `c` takes on that
disc all the values in some disc of radius `R ‖f'(c)‖ / 128`, centred at one of its values. -/
theorem _root_.DifferentiableOn.exists_ball_subset_image_ball
    (hf : DifferentiableOn ℂ f (ball c R)) (hR : 0 < R) :
    ∃ z ∈ ball c R, ball (f z) (R * ‖deriv f c‖ / 128) ⊆ f '' ball c R := by
  have hsub : closedBall c (3 * (R / 4)) ⊆ ball c R := closedBall_subset_ball (by linarith)
  obtain ⟨ε, hε, z, hεR, hzc, hle, hbound⟩ := hofer_of_continuousOn_closedBall c
    (by positivity : 0 < R / 4) (ϕ := fun w ↦ ‖deriv f w‖)
    ((hf.deriv isOpen_ball).continuousOn.norm.mono hsub) fun _ _ ↦ norm_nonneg _
  have hball : ball z ε ⊆ ball c R := ball_subset_ball' (by linarith)
  refine ⟨z, hball (mem_ball_self hε), ?_⟩
  refine (ball_subset_ball (by linarith)).trans
    (((hf.mono hball).ball_subset_image_ball_of_norm_deriv_le fun w hw ↦ ?_).trans
      (image_mono hball))
  exact hbound w (by rw [dist_comm]; exact (mem_ball.1 hw).le)

end TauCeti
