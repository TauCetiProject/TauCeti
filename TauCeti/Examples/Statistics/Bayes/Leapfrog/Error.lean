/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Statistics.Bayes.Leapfrog.Error
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples: the error of the leapfrog method

* For the harmonic oscillator `U q = q ^ 2 / 2`, started at `(0, 1)`, the position error of one step
  is `h - sin h`, and `(h - sin h) / h ^ 3` tends to `1 / 6`. Here `L = V = 1`: the constant `1 / 6`
  of `TauCeti.norm_fst_sub_leapfrogStep_le` is optimal.
* Started at `(1, 0)`, the oscillator has a positive position error `cos h - 1 + h ^ 2 / 2` although
  its initial momentum is `0`: in the bounds, `V` cannot be replaced by the norm of the initial
  momentum.
* For the pendulum `U q = -cos q` the hypotheses hold with `L = M = 1` and `m = -1`.
-/

public section

open Filter Topology

namespace TauCeti.Examples.LeapfrogError

/-- `(sin t, cos t)` solves the equations of the harmonic oscillator. -/
theorem hasDerivAt_sin_cos (t : ℝ) : HasDerivAt (fun s ↦ (Real.sin s, Real.cos s))
    (separableHamiltonianField (fun q : ℝ ↦ q) (Real.sin t, Real.cos t)) t := by
  exact (HasDerivAt.prodMk (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t)).congr_deriv (by simp)

/-- `(cos t, -sin t)` solves the equations of the harmonic oscillator. -/
theorem hasDerivAt_cos_neg_sin (t : ℝ) : HasDerivAt (fun s ↦ (Real.cos s, -Real.sin s))
    (separableHamiltonianField (fun q : ℝ ↦ q) (Real.cos t, -Real.sin t)) t := by
  exact (HasDerivAt.prodMk (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t).neg).congr_deriv
    (by simp)

/-- The position error of one step of the oscillator from `(0, 1)`, divided by `h ^ 3`, tends to
`1 / 6`, the constant of `TauCeti.norm_fst_sub_leapfrogStep_le`. -/
theorem tendsto_position_error_div_pow_three :
    Tendsto (fun h : ℝ ↦ ((leapfrogStep (fun q : ℝ ↦ q) h (Real.sin 0, Real.cos 0)).1 -
      Real.sin h) / h ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  have hbound : ∀ᶠ h : ℝ in 𝓝[≠] 0, dist (((leapfrogStep (fun q : ℝ ↦ q) h
      (Real.sin 0, Real.cos 0)).1 - Real.sin h) / h ^ 3) (1 / 6) ≤ h ^ 2 / 100 := by
    have h1 : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 := nhdsWithin_le_nhds <|
      (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (ge_mem_nhds one_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with h hh (h0 : h ≠ 0)
    have h3 : 0 < |h| ^ 3 := by positivity
    have hdiv : ((leapfrogStep (fun q : ℝ ↦ q) h (Real.sin 0, Real.cos 0)).1 - Real.sin h) / h ^ 3 -
        1 / 6 = -(Real.sin h - (h - h ^ 3 / 6)) / h ^ 3 := by
      simp only [leapfrogStep_apply, Real.sin_zero, Real.cos_zero, smul_eq_mul]
      field
    rw [Real.dist_eq, hdiv, abs_div, abs_neg, abs_pow, div_le_iff₀ h3]
    exact (Real.sin_bound hh).trans_eq (by rw [← sq_abs h]; ring)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) hbound ?_)
  exact (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds

/-- Although the oscillator starts from `(1, 0)` without momentum, one step has a positive position
error. -/
theorem position_error_pos {h : ℝ} (hh : h ≠ 0) :
    0 < Real.cos h - (leapfrogStep (fun q : ℝ ↦ q) h (Real.cos 0, -Real.sin 0)).1 := by
  have := Real.one_sub_sq_div_two_lt_cos hh
  simp only [leapfrogStep_apply, Real.sin_zero, Real.cos_zero, smul_eq_mul]
  linarith

/-- **The pendulum.** For the potential `-cos q` the energy error of the leapfrog method is bounded
by `TauCeti.leapfrogErrorBound` with `L = M = 1`, where `V = √(2 * (H (γ 0) + 1))`. -/
theorem abs_pendulum_energy_error_le {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField Real.sin (γ t)) t) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : hamiltonian (fun q ↦ -Real.cos q) (γ 0) ≤ -1 + V ^ 2 / 2) (h : ℝ) (n : ℕ) :
    |hamiltonian (fun q ↦ -Real.cos q) ((leapfrogStep Real.sin h)^[n] (γ 0)) -
        hamiltonian (fun q ↦ -Real.cos q) (γ 0)| ≤
      V * (1 + √(1 + h ^ 2 / 4)) * leapfrogErrorBound 1 1 V h n +
        (1 + √(1 + h ^ 2 / 4) ^ 2) * leapfrogErrorBound 1 1 V h n ^ 2 / 2 := by
  have hlip {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h1 : ∀ x, |f' x| ≤ 1) :
      LipschitzWith 1 f :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hf x).differentiableAt) fun x ↦ by
      rw [(hf x).deriv, ← NNReal.coe_le_coe]
      simpa using h1 x
  have hU (q : ℝ) : HasFDerivAt (fun q ↦ -Real.cos q) (innerSL ℝ (Real.sin q)) q := by
    refine (Real.hasDerivAt_cos q).neg.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hM : LipschitzWith 1 fun q ↦ ContinuousLinearMap.toSpanSingleton ℝ (Real.cos q) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, ← ContinuousLinearMap.toSpanSingleton_sub,
        ContinuousLinearMap.norm_toSpanSingleton, ← dist_eq_norm]
      exact (hlip Real.hasDerivAt_cos (by simp [Real.abs_sin_le_one])).dist_le_mul x y
  simpa using abs_hamiltonian_iterate_leapfrogStep_sub_le (m := -1) hU
    (hlip Real.hasDerivAt_sin Real.abs_cos_le_one) (fun q ↦ (Real.hasDerivAt_sin q).hasFDerivAt) hM
    (fun q ↦ neg_le_neg (Real.cos_le_one q)) hγ hV0 hV h n

end TauCeti.Examples.LeapfrogError
