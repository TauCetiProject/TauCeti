/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Tails of circular Gaussian moduli and their products

A standard circular Gaussian has squared modulus with rate-one exponential law. Thus its
modulus exceeds `t ≥ 0` with probability `exp (-t²)`. For two independent such variables,
requiring both moduli to exceed `√t` gives the lower bound `exp (-2t)` on the probability
that the modulus of their product exceeds `t`. This estimate supplies logarithmic lower
bounds for maxima of independent Gaussian products.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- The modulus of a standard circular Gaussian has tail `exp (-t²)` for `t ≥ 0`. -/
theorem measureReal_norm_gt_properComplexGaussianScalar {t : ℝ} (ht : 0 ≤ t) :
    properComplexGaussianScalar.real {z | t < ‖z‖} = Real.exp (-(t ^ 2)) := by
  have hset : {z : ℂ | t < ‖z‖} = (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Ioi (t ^ 2) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]
    exact (sq_lt_sq₀ ht (norm_nonneg z)).symm
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    map_norm_sq_properComplexGaussianScalar, measureReal_Ioi_expMeasure one_pos]
  simp [sq_nonneg t]

/-- Two independent standard circular Gaussians have product-modulus tail at least
`exp (-2t)` for `t ≥ 0`. -/
theorem exp_neg_two_mul_le_measureReal_norm_mul_gt_properComplexGaussianScalar {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (-(2 * t)) ≤
      (properComplexGaussianScalar.prod properComplexGaussianScalar).real
        {z : ℂ × ℂ | t < ‖z.1 * z.2‖} := by
  have hsub : {z : ℂ | Real.sqrt t < ‖z‖} ×ˢ {z : ℂ | Real.sqrt t < ‖z‖} ⊆
      {z : ℂ × ℂ | t < ‖z.1 * z.2‖} := by
    intro z hz
    rw [mem_ofPred_eq, norm_mul, ← Real.sq_sqrt ht, pow_two]
    exact mul_lt_mul_of_nonneg_of_pos hz.1 hz.2.le (Real.sqrt_nonneg t)
      ((Real.sqrt_nonneg t).trans_lt hz.2)
  have h := measureReal_mono
    (μ := properComplexGaussianScalar.prod properComplexGaussianScalar) hsub
  rw [measureReal_prod_prod,
    measureReal_norm_gt_properComplexGaussianScalar (Real.sqrt_nonneg t),
    Real.sq_sqrt ht, ← Real.exp_add] at h
  convert h using 1
  congr 1
  ring

end TauCeti.Probability
