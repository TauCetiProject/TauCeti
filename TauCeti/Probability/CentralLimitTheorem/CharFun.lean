/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem

/-!
# The central limit theorem for characteristic functions, rescaled

Mathlib's `ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow` states that the characteristic
function `ψ` of a real random variable with mean `0` and second moment `1` satisfies
`ψ(t / √n)ⁿ → exp (-t² / 2)`. Applied at `σ u`, this says that `ψ(σ u / √n)ⁿ` tends to the
characteristic function of the centred normal law of variance `σ²` at `u`; this is the form in
which the limit enters the Fourier-analytic proofs of local limit theorems, after the summands
`X - m` are written as `σ Z` for a standardized `Z`.

## Main results

* `TauCeti.Probability.tendsto_charFun_mul_div_sqrt_pow`: `ψ(σ u / √n)ⁿ` tends to
  `charFun (gaussianReal 0 σ²) u`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The central limit theorem for characteristic functions, rescaled: if `Z` has mean `0` and
second moment `1` and `ψ` is the characteristic function of its law, then `ψ(σ u / √n)ⁿ` tends to
the characteristic function `exp (-σ² u² / 2)` of the centred normal law of variance `σ²`. -/
theorem tendsto_charFun_mul_div_sqrt_pow {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (h0 : P[Z] = 0)
    (h1 : P[Z ^ 2] = 1) (σ u : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (P.map Z) (σ * (u / √n)) ^ n) atTop
      (𝓝 (charFun (gaussianReal 0 (σ ^ 2).toNNReal) u)) := by
  rw [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  convert tendsto_charFun_inv_sqrt_mul_pow hZ h0 h1 (σ * u) using 3 with n
  · ring_nf
  · push_cast
    ring_nf

end TauCeti.Probability
