/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fourier moments of the circle Poisson kernel

For a pole in the open unit disk, the nonnegative Fourier moments of its Poisson kernel
are powers of the pole, and the negative moments are their conjugates. This holds for
normalized Haar measure on every positive-period additive circle. The identity computes
both the multiplier of Poisson dilation and the Fourier moments of wrapped Cauchy densities.

The argument uses Mathlib's Poisson integral formula for the analytic monomials and
conjugation for negative frequencies, generalizing the calculation in
`TauCeti.Probability.Distributions.WrappedCauchy.Density`.
-/

public noncomputable section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

/-- The integer Fourier moments of the Poisson kernel are powers of the pole for
nonnegative frequencies and powers of its conjugate for negative frequencies. -/
theorem integral_poissonKernel_toCircle_smul_fourier {T : ℝ} [Fact (0 < T)]
    {w : ℂ} (hw : ‖w‖ < 1) (n : ℤ) :
    (∫ t : AddCircle T, poissonKernel 0 w (AddCircle.toCircle t) • AddCircle.fourier n t
      ∂AddCircle.haarAddCircle) = (if 0 ≤ n then w else conj w) ^ n.natAbs := by
  have hnat (k : ℕ) :
      (∫ t : AddCircle T, poissonKernel 0 w (AddCircle.toCircle t) •
        AddCircle.fourier (k : ℤ) t ∂AddCircle.haarAddCircle) = w ^ k := by
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := T)
      (poissonKernel 0 w • fun z : ℂ ↦ z ^ k) 0 1
    simp only [ofReal_one, one_mul, add_zero, Pi.smul_apply',
      AddCircle.fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast] at *
    exact h.trans ((differentiable_id.pow k).diffContOnCl.circleAverage_poissonKernel_smul
      (by simpa only [Metric.mem_ball, dist_zero_right] using hw))
  cases n with
  | ofNat k => simpa using hnat k
  | negSucc k =>
      have hn : (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
      calc
        _ = conj (∫ t : AddCircle T, poissonKernel 0 w (AddCircle.toCircle t) •
            AddCircle.fourier (k + 1 : ℕ) t ∂AddCircle.haarAddCircle) := by
          rw [← integral_conj]
          apply integral_congr_ae
          filter_upwards with t
          rw [hn, AddCircle.fourier_neg, Complex.real_smul, Complex.real_smul,
            map_mul, conj_ofReal]
        _ = _ := by rw [hnat, map_pow]; simp

end TauCeti
