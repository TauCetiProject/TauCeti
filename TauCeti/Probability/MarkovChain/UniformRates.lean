/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RateReversal
public import TauCeti.LinearAlgebra.Matrix.UniformRate
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Order.ProjIcc

/-!
# Propagators of rates proportional to a fixed matrix, and uniform rates

If the rates `Q r = a r • A` are a scalar function times a fixed matrix, all the rates commute
and the propagator is the exponential of the integrated rates,
`P(s, t) = exp ((∫ r in s..t, a r) • A)` (`TauCeti.Probability.propagator_smul_const`). For an
idempotent `A` this exponential is `exp (∫ₛᵗ a) • A + (1 - A)`.

The **uniform rates** on a finite set `S` with `n` elements are `β r • Matrix.uniformRate S`,
where `Matrix.uniformRate S = J - n • 1` and `J` is the matrix of ones: at rate `β r`, the chain
jumps from every state to every other state. These are the rates of the uniform noising chain of
discrete-state diffusion models. Since `J - n • 1 = -n • H` for the idempotent centering matrix
`H = 1 - n⁻¹ • J`, their propagator has the closed form
`P(s, t) = n⁻¹ • J + exp (-n ∫ₛᵗ β) • H`
(`TauCeti.Probability.propagator_smul_uniformRate`). A row vector `p` of masses therefore
relaxes exponentially to its mean: the entry `j` of `p ᵥ* P(s, t)` is
`m + exp (-n ∫ₛᵗ β) (p j - m)`, where `m = n⁻¹ ∑ₖ p k`. With masses `p`, the reversed uniform
rates are `β (T - s) * p (T - s) j / p (T - s) i` off the diagonal: the ratios of marginal masses
that discrete-state diffusion models learn.

## Main results

* `TauCeti.Probability.propagator_smul_const`: rates `a r • A` with `a` continuous between `s`
  and `t` have the propagator `exp ((∫ r in s..t, a r) • A)`.
* `TauCeti.Probability.propagator_smul_of_isIdempotentElem`: for an idempotent `A`, the
  propagator is `exp (∫ₛᵗ a) • A + (1 - A)`.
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

section Normed

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Rates proportional to a fixed matrix.** If `a` is continuous on the interval between `s`
and `t`, the rates `a r • A` have the propagator `P(s, t) = exp ((∫ r in s..t, a r) • A)`. The
rates commute with each other, so the time-ordered exponential is an ordinary exponential. -/
theorem propagator_smul_const {a : ℝ → ℝ} {s t : ℝ} (ha : ContinuousOn a (uIcc s t))
    (A : Matrix S S ℝ) :
    propagator (fun r ↦ a r • A) s t = NormedSpace.exp ((∫ r in s..t, a r) • A) := by
  -- Replace `a` by a continuous extension from the interval between `s` and `t`.
  obtain ⟨a', ha', heq⟩ := ContinuousOn.exists_continuous_eqOn_Icc (a := s ⊓ t) (b := s ⊔ t) ha
  rw [propagator_congr (Q' := fun r ↦ a' r • A) fun r hr ↦ by rw [← heq hr],
    intervalIntegral.integral_congr (heq : EqOn a' a (uIcc s t)).symm]
  have hQ : Continuous fun r ↦ a' r • A := ha'.smul continuous_const
  refine congrFun (TauCeti.eq_of_hasDerivAt_mul hQ (hasDerivAt_propagator_right hQ s)
    (g := fun t ↦ NormedSpace.exp ((∫ r in s..t, a' r) • A)) (fun t ↦ ?_) (t₀ := s)
    (by simp)) t
  have hint : HasDerivAt (fun t ↦ ∫ r in s..t, a' r) (a' t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha'.intervalIntegrable _ _)
      (ha'.stronglyMeasurableAtFilter _ _) ha'.continuousAt
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (∫ r in s..t, a' r)).scomp t hint
  simp only [Function.comp_def] at h
  rw [mul_smul_comm]
  exact h

/-- **Rates proportional to an idempotent.** If `A` is idempotent and `a` is continuous on the
interval between `s` and `t`, the rates `a r • A` have the propagator
`P(s, t) = exp (∫ r in s..t, a r) • A + (1 - A)`: on the range of `A` the masses are multiplied
by the scalar exponential, and on the range of `1 - A` they are unchanged. -/
theorem propagator_smul_of_isIdempotentElem {a : ℝ → ℝ} {s t : ℝ}
    (ha : ContinuousOn a (uIcc s t)) {A : Matrix S S ℝ} (hA : IsIdempotentElem A) :
    propagator (fun r ↦ a r • A) s t = Real.exp (∫ r in s..t, a r) • A + (1 - A) := by
  have h := hA.exp_smul (𝕂 := ℝ) (∫ r in s..t, a r)
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [propagator_smul_const ha]
  exact h

end Normed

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
the uniform rates `β r • uniformRate S` move a row vector `p` towards its mean
`m = n⁻¹ ∑ₖ p k` exponentially fast: the entry `j` of `p ᵥ* P(s, t)` is
`m + exp (-n ∫ₛᵗ β) (p j - m)`. -/
theorem vecMul_propagator_smul_uniformRate_apply {β : ℝ → ℝ} {s t : ℝ}
    (hβ : ContinuousOn β (uIcc s t)) (p : S → ℝ) (j : S) :
    (p ᵥ* propagator (fun r ↦ β r • uniformRate S) s t) j =
      (Fintype.card S : ℝ)⁻¹ * ∑ k, p k +
        Real.exp (-(Fintype.card S : ℝ) * ∫ r in s..t, β r) *
          (p j - (Fintype.card S : ℝ)⁻¹ * ∑ k, p k) := by
  rw [propagator_smul_uniformRate hβ, vecMul_add, vecMul_smul, vecMul_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, vecMul_centeringMatrix_apply]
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
