/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RateReversal
public import TauCeti.LinearAlgebra.Matrix.UniformRate

/-!
# Propagators of uniform rates

The **uniform rates** on a finite set `S` with `n` elements are `β r • Matrix.uniformRate S`,
where `Matrix.uniformRate S = J - n • 1` and `J` is the matrix of ones: at rate `β r`, the chain
jumps from every state to every other state. These are the rates of the uniform noising chain of
discrete-state diffusion models. Since `J - n • 1 = -n • H` for the idempotent centering matrix
`H = 1 - n⁻¹ • J`, the propagator of rates proportional to an idempotent
(`TauCeti.Probability.propagator_smul_of_isIdempotentElem`) gives the closed form
`P(s, t) = n⁻¹ • J + exp (-n ∫ₛᵗ β) • H`
(`TauCeti.Probability.propagator_smul_uniformRate`). For a row vector `p` of masses the entry `j`
of `p ᵥ* P(s, t)` is therefore `m + exp (-n ∫ₛᵗ β) (p j - m)`, where `m = n⁻¹ ∑ₖ p k`; when
`β ≥ 0` and `s ≤ t`, `p` relaxes exponentially to its mean. With masses `p`, the reversed uniform
rates are `β (T - s) * p (T - s) j / p (T - s) i` off the diagonal: the ratios of marginal masses
that discrete-state diffusion models learn.

## Main results

* `TauCeti.Probability.propagator_smul_uniformRate`: the closed form of the propagator of the
  uniform rates; `TauCeti.Probability.vecMul_propagator_smul_uniformRate_apply` evaluates it on
  a row vector.
* `TauCeti.Probability.reversedRate_smul_uniformRate_apply_of_ne`: the off-diagonal reversed
  rates of the uniform rates are `β (T - s)` times ratios of masses.

## References

* A. Campbell et al., *A continuous time framework for discrete denoising models*,
  NeurIPS 2022, arXiv:2205.14987v2, §4.1, pp. 4–5 (the uniform rates `β(t) (J - n • 1)`).
-/

public section

open Matrix Set

namespace TauCeti.Probability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **The propagator of uniform rates.** On a finite set with `n` elements, if `β` is continuous
on the interval between `s` and `t`, the uniform rates `β r • uniformRate S` have the propagator
`P(s, t) = n⁻¹ • J + exp (-n ∫ₛᵗ β) • H`, where `J` is the matrix of ones and `H = 1 - n⁻¹ • J`
is the centering matrix. -/
theorem propagator_smul_uniformRate {β : ℝ → ℝ} {s t : ℝ} (hβ : ContinuousOn β (uIcc s t)) :
    propagator (fun r ↦ β r • uniformRate S) s t =
      (Fintype.card S : ℝ)⁻¹ • (of fun _ _ ↦ (1 : ℝ)) +
        Real.exp (-(Fintype.card S : ℝ) * ∫ r in s..t, β r) • centeringMatrix S := by
  have hrates : (fun r ↦ β r • uniformRate S) =
      fun r ↦ (-(Fintype.card S : ℝ) * β r) • centeringMatrix S := by
    funext r
    rw [uniformRate_eq_neg_smul_centeringMatrix, smul_smul, mul_comm]
  rw [hrates, propagator_smul_of_isIdempotentElem (a := fun r ↦ -(Fintype.card S : ℝ) * β r)
      (continuousOn_const.mul hβ) (centeringMatrix_mul_self (ι := S)),
    intervalIntegral.integral_const_mul, centeringMatrix_def, sub_sub_cancel, add_comm]

/-- **Marginals under uniform rates.** If `β` is continuous on the interval between `s` and `t`,
then for the propagator `P(s, t)` of the uniform rates `β r • uniformRate S` and a row vector `p`
with mean `m = n⁻¹ ∑ₖ p k`, the entry `j` of `p ᵥ* P(s, t)` is `m + exp (-n ∫ₛᵗ β) (p j - m)`.
When `β ≥ 0` and `s ≤ t`, the factor `exp (-n ∫ₛᵗ β)` lies in `(0, 1]`, so `p` moves towards its
mean. -/
theorem vecMul_propagator_smul_uniformRate_apply {β : ℝ → ℝ} {s t : ℝ}
    (hβ : ContinuousOn β (uIcc s t)) (p : S → ℝ) (j : S) :
    (p ᵥ* propagator (fun r ↦ β r • uniformRate S) s t) j =
      (Fintype.card S : ℝ)⁻¹ * ∑ k, p k +
        Real.exp (-(Fintype.card S : ℝ) * ∫ r in s..t, β r) *
          (p j - (Fintype.card S : ℝ)⁻¹ * ∑ k, p k) := by
  simp only [propagator_smul_uniformRate hβ, vecMul_add, vecMul_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, vecMul_centeringMatrix_apply]
  simp [vecMul, dotProduct]

/-- **Reversed uniform rates.** Off the diagonal, the reversed rates of the uniform rates
`β r • uniformRate S` at masses `p` are `β (T - s)` times the ratio `p (T - s) j / p (T - s) i` of
the masses of the target and the source. -/
theorem reversedRate_smul_uniformRate_apply_of_ne (β : ℝ → ℝ) (p : ℝ → S → ℝ) (T s : ℝ)
    {i j : S} (hij : i ≠ j) :
    reversedRate (fun r ↦ β r • uniformRate S) p T s i j =
      β (T - s) * p (T - s) j / p (T - s) i := by
  rw [reversedRate_def, Matrix.reversedRate_apply_of_ne _ _ hij, Matrix.smul_apply,
    uniformRate_apply_of_ne hij.symm, smul_eq_mul, mul_one, mul_comm]

end TauCeti.Probability
