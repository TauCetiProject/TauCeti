/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Holomorphy

/-!
# Joint holomorphy of Euler's integral in its parameters

Euler's integral `∫₀¹ t^(b-1) (1-t)^(c-b-1) (1-zt)^(-a) dt` (DLMF 15.6.1) is holomorphic in
`(a, b, c, z)` jointly, as a function on `ℂ × ℂ × ℂ × ℂ`, on the region where `0 < re b < re c`
and `1 - z ∈ Complex.slitPlane`. So is its normalization `Complex.eulerIntegral` by
`(Γ(b) Γ(c - b))⁻¹`, whose prefactor is entire. For fixed `b`, `c` the holomorphy in `(a, z)` is
`Complex.analyticOnNhd_eulerIntegral`.

Euler's integral is a Beta-weighted integral
`∫₀¹ t^(b q - 1) (1-t)^(c q - b q - 1) K q t dt` with the kernel `(1 - zt)^(-a)`, so its holomorphy
is an instance of `Complex.analyticOnNhd_integral_betaIntegrand_mul`.

The proof is adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/ParameterHolomorphy.lean`.

## Main results

* `Complex.analyticOnNhd_integral_eulerIntegrand_joint`: the unnormalized integral is jointly
  holomorphic in `(a, b, c, z)`.
* `Complex.analyticOnNhd_eulerIntegral_joint`: so is `Complex.eulerIntegral`.

## References

* NIST Digital Library of Mathematical Functions, §15.6, equation 15.6.1.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Complex

/-- Euler's integral `∫₀¹ t^(b-1) (1-t)^(c-b-1) (1-zt)^(-a) dt` is jointly holomorphic in
`(a, b, c, z)` on the region `0 < re b < re c`, `1 - z ∈ slitPlane`. -/
theorem analyticOnNhd_integral_eulerIntegrand_joint :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ ↦ ∫ t : ℝ in 0..1, (t : ℂ) ^ (q.2.1 - 1) *
        (1 - (t : ℂ)) ^ (q.2.2.1 - q.2.1 - 1) * (1 - q.2.2.2 * t) ^ (-q.1))
      {q | 0 < q.2.1.re ∧ q.2.1.re < q.2.2.1.re ∧ 1 - q.2.2.2 ∈ slitPlane} := by
  refine analyticOnNhd_integral_betaIntegrand_mul (b := fun q : ℂ × ℂ × ℂ × ℂ ↦ q.2.1)
    (c := fun q ↦ q.2.2.1) (K := fun q t ↦ (1 - q.2.2.2 * t) ^ (-q.1))
    (U := {q | 1 - q.2.2.2 ∈ slitPlane})
    (by fun_prop) (by fun_prop) (isOpen_slitPlane.preimage (by fun_prop)) ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
    exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
      (one_sub_mul_ofReal_mem_slitPlane hp.2 hp.1)
  · intro t ht q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.cpow (by fun_prop) (by fun_prop)
      (one_sub_mul_ofReal_mem_slitPlane hq (Ioo_subset_Icc_self ht))

/-- Euler's normalized integral `Complex.eulerIntegral` is jointly holomorphic in `(a, b, c, z)`
on the region `0 < re b < re c`, `1 - z ∈ slitPlane`. -/
theorem analyticOnNhd_eulerIntegral_joint :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ ↦ eulerIntegral q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | 0 < q.2.1.re ∧ q.2.1.re < q.2.2.1.re ∧ 1 - q.2.2.2 ∈ slitPlane} := by
  have hG : Differentiable ℂ fun q : ℂ × ℂ × ℂ × ℂ ↦ (Gamma q.2.1 * Gamma (q.2.2.1 - q.2.1))⁻¹ := by
    simp only [mul_inv]
    exact (differentiable_one_div_Gamma.comp (by fun_prop)).mul
      (differentiable_one_div_Gamma.comp (by fun_prop))
  simp only [eulerIntegral_def]
  exact ((hG.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono
    (subset_univ _)).mul analyticOnNhd_integral_eulerIntegrand_joint

end Complex
