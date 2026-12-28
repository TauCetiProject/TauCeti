/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.StochasticApproximation.Gain.Cesaro
public import TauCeti.Probability.StochasticApproximation.IterateAverage
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.StochasticApproximation.AveragedNoise

/-!
# Asymptotic linearity of the averaged stochastic approximation iterate

Stochastic approximation looks for a zero `x⋆` of a vector field `R` on `EuclideanSpace ℝ n`,
observed with noise, through the recursion `x (t + 1) = x t - γ t • (R (x t) + ξ t)`. Let `A` be
a positively stable matrix (the Jacobian of `R` at `x⋆`) and `γ` an admissible step schedule. The
theorem of Polyak and Juditsky proved here says that the averaged iterate
`xbar t = t⁻¹ • ∑_{i < t} x (i + 1)` is asymptotically linear in the noise:
`√t (xbar t - x⋆) + A⁻¹ t^(-1/2) ∑_{i < t} ξ i → 0` in probability, as soon as the start is
measurable, the noise is a martingale difference sequence with bounded second moments, and the
nonlinearity of `R` is small along the iterates in the averaged sense
`t^(-1/2) ∑_{i < t} ‖R (x i) - A (x i - x⋆)‖ → 0` in probability. For linear `R`, the last
quantity vanishes identically. Hence any limit law of `-A⁻¹ t^(-1/2) ∑_{i < t} ξ i`, such as the
Gaussian law given by the central limit theorem for independent identically distributed noise, is
the limit law of `√t (xbar t - x⋆)`.

The proof unrolls the recursion: with the gain matrices `Bᵗᵢ` and the initial gains `Bₜ`,
`t (xbar t - x⋆) = Bₜ (x 0 - x⋆) - ∑_{i < t} Bᵗᵢ (ξ i + R (x i) - A (x i - x⋆))`
(`TauCeti.sum_range_sub_eq_of_stochasticApproximation_recursion`). Scaled by `t^(-1/2)`, the
quantity of the conclusion splits into three terms:
* the initial-error term `t^(-1/2) Bₜ (x 0 - x⋆)`, which tends to `0` because the initial gains are
  bounded and the start is measurable;
* the noise term `t^(-1/2) ∑_{i < t} (Bᵗᵢ - A⁻¹) ξ i`, which tends to `0` in `L²` because the
  gains tend to `A⁻¹` in Cesàro mean and the martingale differences are orthogonal;
* the linearization term `t^(-1/2) ∑_{i < t} Bᵗᵢ (R (x i) - A (x i - x⋆))`, which is dominated by
  a constant times the quantity of the hypothesis on `R`.
The bounds on the gains are the gain lemma
(`Matrix.IsAdmissibleStepSize.gainMatrix_bounded_and_cesaro_tendsto`). No measurability of `R` or
of the later iterates is needed.

## Main results

* `TauCeti.sum_range_sub_eq_of_stochasticApproximation_recursion`: the sum of the errors of the
  iterates through the gain matrices.
* `TauCeti.tendstoInMeasure_sqrt_smul_averagedIterate_sub_add`: asymptotic linearity of the
  averaged iterate.

## References

* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*,
  SIAM J. Control Optim. **30** (1992), 838–855, Theorem 2.
* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, Theorem B.1,
  first display, and its proof.
-/

public section

open Filter Finset MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {γ : ℕ → ℝ}
  {R : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {xstar : EuclideanSpace ℝ n}

/-- **The errors of stochastic approximation through the gains.** If
`x (t + 1) = x t - γ t • (R (x t) + ξ t)`, then the sum of the errors `x (j + 1) - x⋆` over
`j < t` is the initial gain `Bₜ` applied to `x 0 - x⋆` minus the sum of the gain matrices `Bᵗᵢ`
applied to the noise plus the linearization residual `R (x i) - A (x i - x⋆)`. -/
theorem sum_range_sub_eq_of_stochasticApproximation_recursion {x ξ : ℕ → EuclideanSpace ℝ n}
    (hrec : ∀ t, x (t + 1) = x t - γ t • (R (x t) + ξ t)) (t : ℕ) :
    ∑ j ∈ range t, (x (j + 1) - xstar) =
      Matrix.toEuclideanLin (A.initialGain γ t) (x 0 - xstar) -
        ∑ i ∈ range t, Matrix.toEuclideanLin (A.gainMatrix γ t i)
          (ξ i + (R (x i) - Matrix.toEuclideanLin A (x i - xstar))) := by
  have hy (t : ℕ) : WithLp.ofLp (x (t + 1) - xstar) =
      (1 - γ t • A) *ᵥ WithLp.ofLp (x t - xstar) -
        γ t • WithLp.ofLp (ξ t + (R (x t) - Matrix.toEuclideanLin A (x t - xstar))) := by
    rw [hrec t]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.ofLp_toLpLin,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_sub, smul_add]
    abel
  apply WithLp.ofLp_injective 2
  simpa only [WithLp.ofLp_sum, WithLp.ofLp_sub, Matrix.ofLp_toLpLin] using
    Matrix.sum_succ_eq_initialGain_sub_sum_gainMatrix (y := fun j ↦ WithLp.ofLp (x j - xstar))
      (u := fun i ↦ WithLp.ofLp (ξ i + (R (x i) - Matrix.toEuclideanLin A (x i - xstar)))) hy t

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ m₀} {x ξ : ℕ → Ω → EuclideanSpace ℝ n}

/-- **Asymptotic linearity of the averaged iterate** (Polyak–Juditsky). Let `A` be positively
stable and `γ` admissible for `A`, and let `x t` follow the stochastic approximation recursion
`x (t + 1) = x t - γ t • (R (x t) + ξ t)` from an almost everywhere strongly measurable start.
Let the noise `ξ` be a martingale difference sequence for `ℱ` (each `ξ t` is
`ℱ (t + 1)`-measurable and square-integrable, with `P[ξ t | ℱ t] = 0`) with bounded second
moments. If `t^(-1/2) ∑_{i < t} ‖R (x i) - A (x i - x⋆)‖ → 0` in probability, then
`√t (xbar t - x⋆) + A⁻¹ t^(-1/2) ∑_{i < t} ξ i → 0` in probability. -/
theorem tendstoInMeasure_sqrt_smul_averagedIterate_sub_add (hA : A.IsPositivelyStable)
    (hγ : A.IsAdmissibleStepSize γ) (hx₀ : AEStronglyMeasurable (x 0) P)
    (hrec : ∀ t ω, x (t + 1) ω = x t ω - γ t • (R (x t ω) + ξ t ω))
    (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) (hξ₂ : ∀ t, MemLp (ξ t) 2 P)
    (hc : ∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) (hbdd : ∃ C, ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂P ≤ C)
    (hlin : TendstoInMeasure P (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ *
      ∑ i ∈ range t, ‖R (x i ω) - Matrix.toEuclideanLin A (x i ω - xstar)‖) atTop 0) :
    TendstoInMeasure P (fun (t : ℕ) ω ↦ √(t : ℝ) • (averagedIterate x t ω - xstar) +
      (√(t : ℝ))⁻¹ • Matrix.toEuclideanLin A⁻¹ (∑ i ∈ range t, ξ i ω)) atTop 0 := by
  obtain ⟨⟨C, hC⟩, hB, hcesaro⟩ := hγ.gainMatrix_bounded_and_cesaro_tendsto hA
  -- The initial-error term.
  have h₀ := tendstoInMeasure_inv_sqrt_smul_toEuclideanLin (M := A.initialGain γ)
    (X := fun ω ↦ x 0 ω - xstar) hB (hx₀.sub aestronglyMeasurable_const)
  -- The noise term.
  have h₁ := tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin hξ hξ₂ hc hbdd
    (M := fun t i ↦ A.gainMatrix γ t i - A⁻¹)
    ⟨C + ‖A⁻¹‖, fun t i _ ↦ (norm_sub_le _ _).trans (by grw [hC t i])⟩ hcesaro
  -- The linearization term.
  have h₂ := tendstoInMeasure_inv_sqrt_smul_sum_range_toEuclideanLin_of_norm_le
    (M := A.gainMatrix γ) ⟨C, fun t i _ ↦ hC t i⟩ hlin
  have key (t : ℕ) (ω : Ω) : √(t : ℝ) • (averagedIterate x t ω - xstar) +
      (√(t : ℝ))⁻¹ • Matrix.toEuclideanLin A⁻¹ (∑ i ∈ range t, ξ i ω) =
      (√(t : ℝ))⁻¹ • Matrix.toEuclideanLin (A.initialGain γ t) (x 0 ω - xstar) -
        (√(t : ℝ))⁻¹ • ∑ i ∈ range t,
          Matrix.toEuclideanLin (A.gainMatrix γ t i - A⁻¹) (ξ i ω) -
        (√(t : ℝ))⁻¹ • ∑ i ∈ range t, Matrix.toEuclideanLin (A.gainMatrix γ t i)
          (R (x i ω) - Matrix.toEuclideanLin A (x i ω - xstar)) := by
    rw [sqrt_smul_averagedIterate_sub, sum_range_sub_eq_of_stochasticApproximation_recursion
      (x := fun i ↦ x i ω) (ξ := fun i ↦ ξ i ω) (A := A) (fun t ↦ hrec t ω)]
    simp only [map_sub, map_add, map_sum, LinearMap.sub_apply, sum_add_distrib, sum_sub_distrib,
      smul_sub, smul_add]
    abel
  have h := (h₀.sub h₁).sub h₂
  simp only [Pi.zero_apply, sub_zero] at h
  simp_rw [key]
  exact h

end TauCeti
