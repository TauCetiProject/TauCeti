/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Statistics.Bayes.Leapfrog.Error
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Geometry.Symplectic.Hamiltonian.Oscillator.Basic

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
  simpa [oscillatorEvolution_apply] using hasDerivAt_oscillatorEvolution t (0, 1)

/-- `(cos t, -sin t)` solves the equations of the harmonic oscillator. -/
theorem hasDerivAt_cos_neg_sin (t : ℝ) : HasDerivAt (fun s ↦ (Real.cos s, -Real.sin s))
    (separableHamiltonianField (fun q : ℝ ↦ q) (Real.cos t, -Real.sin t)) t := by
  simpa [oscillatorEvolution_apply] using hasDerivAt_oscillatorEvolution t (1, 0)

/-- The position error of one step of the oscillator from `(0, 1)`, divided by `h ^ 3`, tends to
`1 / 6`, the constant of `TauCeti.norm_fst_sub_leapfrogStep_le`. -/
theorem tendsto_position_error_div_pow_three :
    Tendsto (fun h : ℝ ↦ ((leapfrogStep (fun q : ℝ ↦ q) h (Real.sin 0, Real.cos 0)).1 -
      Real.sin h) / h ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  refine Real.tendsto_one_sub_sinc_div_sq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (h0 : h ≠ 0)
  simp only [leapfrogStep_apply, Real.sin_zero, Real.cos_zero, smul_eq_mul,
    Real.sinc_of_ne_zero h0]
  field

/-- Although the oscillator starts from `(1, 0)` without momentum, one step has a positive position
error. -/
theorem position_error_pos {h : ℝ} (hh : h ≠ 0) :
    0 < Real.cos h - (leapfrogStep (fun q : ℝ ↦ q) h (Real.cos 0, -Real.sin 0)).1 := by
  have := Real.one_sub_sq_div_two_lt_cos hh
  simp only [leapfrogStep_apply, Real.sin_zero, Real.cos_zero, smul_eq_mul]
  linarith

/-- **The pendulum.** For the potential `-cos q` the energy error of the leapfrog method is at
most `V * (1 + s) * B + (1 + s ^ 2) * B ^ 2 / 2`, where `s = √(1 + h ^ 2 / 4)` and
`B = TauCeti.leapfrogErrorBound 1 1 V h n`. The least admissible `V` is `√(2 * (H (γ 0) + 1))`. -/
theorem abs_pendulum_energy_error_le {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField Real.sin (γ t)) t) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : hamiltonian (fun q ↦ -Real.cos q) (γ 0) ≤ -1 + V ^ 2 / 2) (h : ℝ) (n : ℕ) :
    |hamiltonian (fun q ↦ -Real.cos q) ((leapfrogStep Real.sin h)^[n] (γ 0)) -
        hamiltonian (fun q ↦ -Real.cos q) (γ 0)| ≤
      V * (1 + √(1 + h ^ 2 / 4)) * leapfrogErrorBound 1 1 V h n +
        (1 + √(1 + h ^ 2 / 4) ^ 2) * leapfrogErrorBound 1 1 V h n ^ 2 / 2 := by
  have hU (q : ℝ) : HasFDerivAt (fun q ↦ -Real.cos q) (innerSL ℝ (Real.sin q)) q := by
    refine (Real.hasDerivAt_cos q).neg.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  have hM : LipschitzWith 1 fun q ↦ ContinuousLinearMap.toSpanSingleton ℝ (Real.cos q) :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).isometry.lipschitzWith_iff 1).2
      Real.lipschitzWith_cos
  simpa using abs_hamiltonian_iterate_leapfrogStep_sub_le (m := -1) hU
    Real.lipschitzWith_sin (fun q ↦ (Real.hasDerivAt_sin q).hasFDerivAt) hM
    (fun q ↦ neg_le_neg (Real.cos_le_one q)) hγ hV0 hV h n

end TauCeti.Examples.LeapfrogError
