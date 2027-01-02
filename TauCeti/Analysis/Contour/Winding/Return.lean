/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Contour.Winding.Integrand
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Returning to a ray

If a complex path turns at a rate bounded below by a positive constant, the imaginary part of a
primitive of its logarithmic derivative increases through a full turn. The real part gives the
change of scale at that time.
-/

public section

open Set

namespace TauCeti.Contour

/-- A full positive turn brings a path back to its original ray. A uniform positive lower
bound on the angular velocity already rules out zeros of the path. -/
theorem exists_pos_eq_smul_of_le_realWindingIntegrand {w v A : ℝ → ℂ} {m : ℝ}
    (hm : 0 < m) (hw : ∀ t, HasDerivAt w (v t) t)
    (hA : ∀ t, HasDerivAt A ((w t)⁻¹ * v t) t)
    (h : ∀ t, m ≤ realWindingIntegrand (w t) (v t)) :
    ∃ T : ℝ, 0 < T ∧ (A T - A 0).im = 2 * Real.pi ∧
      w T = Real.exp (A T - A 0).re • w 0 := by
  have hθ (t : ℝ) : m ≤ deriv (fun s ↦ (A s).im) t := by
    refine (h t).trans_eq ?_
    rw [realWindingIntegrand_def]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hA t)).deriv.symm
  have hmono := strictMono_of_deriv_pos (fun t ↦ hm.trans_le (hθ t))
  obtain ⟨T, hT⟩ := surjective_of_le_abs_deriv hm
    (fun t ↦ (hθ t).trans (le_abs_self _)) ((A 0).im + 2 * Real.pi)
  change (A T).im = _ at hT
  have hpos : 0 < T := hmono.lt_iff_lt.mp ((lt_add_of_pos_right _ Real.two_pi_pos).trans_eq hT.symm)
  have him : (A T - A 0).im = 2 * Real.pi := by
    rw [Complex.sub_im, hT, add_sub_cancel_left]
  have hd (t : ℝ) : HasDerivAt w (((w t)⁻¹ * v t) • w t) t := by
    have hn : w t ≠ 0 := by
      intro he
      have := hm.trans_le (h t)
      rw [he, realWindingIntegrand_zero_left] at this
      exact lt_irrefl _ this
    rw [smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
    exact hw t
  refine ⟨T, hpos, him, ?_⟩
  have he := isPreconnected_univ.eq_exp_sub_smul_of_hasDerivWithinAt
    (fun t _ ↦ (hA t).hasDerivWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
    (mem_univ 0) (mem_univ T)
  rw [← Complex.re_add_im (A T - A 0), him, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one, ← Complex.ofReal_exp] at he
  exact he

end TauCeti.Contour
