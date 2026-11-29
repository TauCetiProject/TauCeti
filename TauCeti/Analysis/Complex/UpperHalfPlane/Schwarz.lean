/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Schwarz lemma at the cusp

For a holomorphic function `f : ℍ → ℂ` of period `h > 0` tending to `c : ℂ` along
`UpperHalfPlane.atImInfty` and satisfying `‖f z - c‖ ≤ M` for all `z : ℍ`, passing to the cusp
coordinate `q = exp (2πi τ / h)` defines a holomorphic function `UpperHalfPlane.cuspFunction h f`
on the open unit disc sending `0` to `c` and mapping the disc into the closed ball of radius `M`
around `c`. Applying the Schwarz lemma on the unit disc gives the exponential bound
`‖f τ - c‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h))`
(`UpperHalfPlane.norm_sub_le_mul_exp_of_periodic`), and when `f` vanishes at `i∞` this specializes
to `‖f τ‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h))`
(`UpperHalfPlane.IsZeroAtImInfty.norm_le_mul_exp_of_periodic`).

## Main results

* `UpperHalfPlane.norm_sub_le_mul_exp_of_periodic`: Schwarz lemma at the cusp for any period
  `h > 0`, arbitrary cusp limit `c : ℂ`, and any `τ : ℍ`.
* `UpperHalfPlane.IsZeroAtImInfty.norm_le_mul_exp_of_periodic`: specialization for functions
  vanishing at `i∞`.

## Attribution

Adapted from `New.Rows.norm_I_le_of_periodic` in
`src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
arbitrary period `h > 0`, arbitrary cusp limit `c : ℂ`, and arbitrary point `τ : ℍ`.
-/

public section

namespace UpperHalfPlane

/-- **Schwarz lemma at the cusp.** A holomorphic function `f : ℍ → ℂ` of period `h > 0` tending
to `c : ℂ` along `atImInfty` and satisfying `‖f z - c‖ ≤ M` for all `z : ℍ` obeys
`‖f τ - c‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h))` for every `τ : ℍ`. -/
theorem norm_sub_le_mul_exp_of_periodic {f : ℍ → ℂ} {h M : ℝ} {c : ℂ} (hh : 0 < h)
    (hf_per : Function.Periodic (f ∘ ofComplex) h)
    (hf_hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f)
    (hf_lim : Filter.Tendsto f atImInfty (nhds c)) (hf_bdd : ∀ z : ℍ, ‖f z - c‖ ≤ M) (τ : ℍ) :
    ‖f τ - c‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h)) := by
  have hf_bdd_im : IsBoundedAtImInfty f :=
    isBoundedAtImInfty_iff.mpr ⟨M + ‖c‖, 0, fun z _ ↦ by
      calc ‖f z‖ = ‖(f z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖f z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ M + ‖c‖ := by linarith [hf_bdd z]⟩
  have hdiff : DifferentiableOn ℂ (cuspFunction h f) (Metric.ball 0 1) :=
    differentiableOn_cuspFunction_ball hh hf_per hf_hol hf_bdd_im
  have hzero : cuspFunction h f 0 = c := by
    rw [cuspFunction_apply_zero hh (hdiff.analyticAt (Metric.ball_mem_nhds 0 one_pos)) hf_per,
      valueAtInfty, hf_lim.limUnder_eq]
  have hmaps : Set.MapsTo (cuspFunction h f) (Metric.ball 0 1)
      (Metric.closedBall (cuspFunction h f 0) M) := fun q _ ↦ by
    rcases ne_or_eq q 0 with hq | rfl
    · rw [hzero, Metric.mem_closedBall, dist_eq_norm, cuspFunction,
        Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq]
      exact hf_bdd _
    · exact Metric.mem_closedBall_self ((norm_nonneg _).trans (hf_bdd τ))
  have hdist : dist (cuspFunction h f (Function.Periodic.qParam h τ))
        (cuspFunction h f 0) ≤ M / 1 * dist (Function.Periodic.qParam h τ) 0 :=
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps
      (by simpa [Metric.mem_ball, dist_zero_right] using
        Function.Periodic.norm_qParam_lt_one hh τ.im_pos)
  rw [eq_cuspFunction _ hh.ne' hf_per, hzero, dist_eq_norm] at hdist
  simpa [Function.Periodic.norm_qParam, neg_div] using hdist

/-- **Schwarz lemma at the cusp for functions vanishing at `i∞`.** A holomorphic function
`f : ℍ → ℂ` of period `h > 0` that vanishes at `i∞` and is bounded by `M` satisfies
`‖f τ‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h))` for every `τ : ℍ`. -/
theorem IsZeroAtImInfty.norm_le_mul_exp_of_periodic {f : ℍ → ℂ} {h M : ℝ}
    (hf_zero : IsZeroAtImInfty f) (hh : 0 < h)
    (hf_per : Function.Periodic (f ∘ ofComplex) h)
    (hf_hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f)
    (hf_bdd : ∀ z : ℍ, ‖f z‖ ≤ M) (τ : ℍ) :
    ‖f τ‖ ≤ M * Real.exp (-(2 * Real.pi * τ.im / h)) := by
  simpa using norm_sub_le_mul_exp_of_periodic hh hf_per hf_hol hf_zero (by simpa using hf_bdd) τ

end UpperHalfPlane
