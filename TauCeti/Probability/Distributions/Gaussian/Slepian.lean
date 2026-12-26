/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Product
import TauCeti.Probability.Distributions.Gaussian.Interpolation

/-!
# Slepian's lemma

Let `S` and `T` be positive semidefinite matrices with equal diagonals, and suppose that the
increments of `N(0, S)` are dominated by those of `N(0, T)`:
`S i i + S j j - 2 S i j ≤ T i i + T j j - 2 T i j` for all `i, j`. Then for all real
thresholds `τ i`, the `N(0, S)`-probability that some coordinate `x i` reaches `τ i` is at most the
same `N(0, T)`-probability.

## Main statements

* `TauCeti.Probability.sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg`: for the
  smooth cutoff `x ↦ ∏ k, ψ (c (τ k - x k))` on Euclidean space, the sum
  `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f` of the Gaussian interpolation formula is nonnegative under the
  hypotheses of Slepian's lemma.
* `TauCeti.Probability.slepian`: Slepian's lemma.

## Implementation notes

Under equal variances the increment hypothesis says `T i j ≤ S i j`. For `n : ℕ` the cutoff
`fₙ x = ∏ k, ψ ((n + 1) (τ k - x k))`, with `ψ = Real.smoothTransition`, is a product of
nonincreasing factors, so its mixed partial derivatives `∂ᵢ∂ⱼ fₙ`, `i ≠ j`, are nonnegative
(`TauCeti.fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg`), and the diagonal
terms carry the factor `S i i - T i i = 0`. The comparison principle
`TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg` then gives
`∫ fₙ dN(0, T) ≤ ∫ fₙ dN(0, S)`. As `n → ∞`, `fₙ` tends pointwise to the indicator of
`{x | ∀ k, x k < τ k}` (`Real.smoothTransition.tendsto_prod_indicator`), with `|fₙ| ≤ 1`, so
dominated convergence compares the probabilities of this orthant; the claim is the complement.

## References

* Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, Theorem 7.2.1 (p. 161) and Theorem 7.2.9 (p. 165).
* Kenneth R. Davidson and Stanislaw J. Szarek, *Local operator theory, random matrices and Banach
  spaces*, in *Handbook of the Geometry of Banach Spaces*, Vol. I, North-Holland, 2001, Remark
  II.10 of the preprint *Banach space theory and local operator theory*.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **The Slepian sign condition for a product of smooth cutoffs.** If `S` and `T` have equal
diagonals and `S i i + S j j - 2 S i j ≤ T i i + T j j - 2 T i j`, then for every real `c` the
cutoff `f x = ∏ k, ψ (c (τ k - x k))` satisfies `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f(x) ≥ 0` at every
`x`. -/
theorem sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg [DecidableEq ι]
    {S T : Matrix ι ι ℝ} (hdiag : ∀ i, S i i = T i i)
    (hinc : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j)
    (c : ℝ) (τ : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, (S i j - T i j) * iteratedFDeriv ℝ 2
      (fun x : EuclideanSpace ℝ ι ↦ ∏ k, Real.smoothTransition (c * (τ k - x k))) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  refine mul_nonneg (by linarith [hinc i j, hdiag i, hdiag j]) ?_
  rw [iteratedFDeriv_two_comp_ofLp_apply
      (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ k - z k))),
    PiLp.ofLp_single, PiLp.ofLp_single]
  exact fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg c τ _ hij

/-- **Slepian's lemma.** If two centred Gaussian vectors have equal variances and the increments
of the first are dominated by those of the second, then for all real thresholds `τ i` the
probability that some coordinate `i` of the first reaches `τ i` is at most the same probability for
the second (Vershynin, *High-Dimensional Probability*, Theorem 7.2.1 and Theorem 7.2.9, for one
common threshold). -/
theorem slepian [DecidableEq ι] {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hdiag : ∀ i, S i i = T i i)
    (hinc : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) (τ : ι → ℝ) :
    (multivariateGaussian 0 S).real {x | ∃ i, τ i ≤ x i} ≤
      (multivariateGaussian 0 T).real {x | ∃ i, τ i ≤ x i} := by
  set A : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i < τ i}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) measurable_const
  have hc : {x : EuclideanSpace ℝ ι | ∃ i, τ i ≤ x i} = Aᶜ := by
    ext x
    simp [A]
  rw [hc, measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ]
  suffices (multivariateGaussian 0 T).real A ≤ (multivariateGaussian 0 S).real A by linarith
  -- The integrals of the smooth cutoffs converge to the measure of `A`.
  have hlim (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
      Tendsto (fun n : ℕ ↦ ∫ x, ∏ k, Real.smoothTransition ((n + 1) * (τ k - x k)) ∂μ)
        atTop (𝓝 (μ.real A)) := by
    simpa only [sub_zero, sub_pos] using Real.smoothTransition.tendsto_integral_prod μ
      (u := fun k (x : EuclideanSpace ℝ ι) ↦ τ k - x k)
      (fun k ↦ (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ τ k - x k).measurable)
      (fun _ ↦ 0)
  refine le_of_tendsto_of_tendsto' (hlim _) (hlim _) fun n ↦ ?_
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le
    (fun k ↦ (EuclideanSpace.proj k : StrongDual ℝ (EuclideanSpace ℝ ι))) ((n : ℝ) + 1) τ 2
  exact integral_le_integral_multivariateGaussian_of_sum_nonneg hS hT
    (contDiff_prod fun k _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop))
    ⟨C, fun x ↦ by simpa using hC 2 le_rfl x⟩
    (sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg hdiag hinc _ τ)

end TauCeti.Probability
