/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Interpolation
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.IteratedFDeriv.CoordinateProd
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Orthant

/-!
# Slepian's lemma

`Matrix.PosSemidef.slepian` compares the tails of the coordinate maxima of two centred Gaussian
vectors with equal variances: if `X ~ N(0, S)` and `Y ~ N(0, T)` have `E Xᵢ² = E Yᵢ²` for every
`i` and `E (Xᵢ - Xⱼ)² ≤ E (Yᵢ - Yⱼ)²` for all `i, j`, then for every real `τ`,
`P(∃ i, τ ≤ Xᵢ) ≤ P(∃ i, τ ≤ Yᵢ)`.

## Implementation notes

The proof follows Vershynin's route through the Gaussian comparison principle
`TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`. For `n : ℕ`, the
function `Fₙ(x) = ∏ₖ h(n (τ - xₖ))`, where `h` is `Real.smoothTransition`, is smooth with bounded
second derivative (`TauCeti.exists_bound_iteratedFDeriv_two_prod_comp_eval`). Its mixed partials
`∂ᵢ∂ⱼ Fₙ = hₙ'(xᵢ) hₙ'(xⱼ) ∏_{k ≠ i, j} hₙ(xₖ)`, `i ≠ j`
(`TauCeti.iteratedFDeriv_two_prod_comp_eval_apply_single_of_ne`), are nonnegative because each
factor `hₙ(t) = h(n (τ - t))` is nonincreasing. Equal variances make the increment hypothesis
equivalent to `T i j ≤ S i j`, while the diagonal coefficients `S i i - T i i` vanish, so the
comparison principle gives `∫ Fₙ dN(0, T) ≤ ∫ Fₙ dN(0, S)`. As `n → ∞`, `Fₙ` tends pointwise to the
indicator of `{x | ∀ i, xᵢ < τ}`, with values in `[0, 1]`, and dominated convergence
(`TauCeti.tendsto_integral_prod_smoothTransition`) turns this into the comparison of the
probabilities of that event; its complement is `{x | ∃ i, τ ≤ xᵢ}`.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018, Theorem 7.2.1
  and its proof, Theorem 7.2.9.
* D. Slepian, *The one-sided barrier problem for Gaussian noise*, Bell System Tech. J. 41 (1962),
  463–501.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Slepian's lemma** (Vershynin, Theorem 7.2.1). Let `S` and `T` be positive semidefinite with
equal diagonals, `S i i = T i i`, and with the increments of `N(0, S)` dominated by those of
`N(0, T)`: `S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j`. Then for every real `τ` the
`N(0, S)`-probability that some coordinate is at least `τ` is at most the `N(0, T)`-probability of
the same event. The equality of the variances cannot be dropped: for one coordinate with
variances `1` and `4`, the event `{x | -1 ≤ x}` has probabilities about `0.841` and `0.691`. -/
theorem Matrix.PosSemidef.slepian {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hdiag : ∀ i, S i i = T i i)
    (h : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) (τ : ℝ) :
    (multivariateGaussian 0 S).real {x | ∃ i, τ ≤ x i} ≤
      (multivariateGaussian 0 T).real {x | ∃ i, τ ≤ x i} := by
  have hcompl : {x : EuclideanSpace ℝ ι | ∃ i, τ ≤ x i} = (⋂ i, {x | x i < τ})ᶜ := by
    ext x; simp
  have hA : MeasurableSet (⋂ i, {x : EuclideanSpace ℝ ι | x i < τ}) :=
    (isOpen_iInter_of_finite fun i ↦
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const).measurableSet
  rw [hcompl, measureReal_compl hA, measureReal_compl hA, ← Set.ofPred_forall]
  suffices (multivariateGaussian 0 T).real {x | ∀ i, x i < τ} ≤
      (multivariateGaussian 0 S).real {x | ∀ i, x i < τ} by
    simp only [probReal_univ]
    linarith
  refine le_of_tendsto_of_tendsto' (tendsto_integral_prod_smoothTransition (fun _ ↦ τ))
    (tendsto_integral_prod_smoothTransition (fun _ ↦ τ)) fun n ↦ ?_
  have hg : ContDiff ℝ 2 fun t : ℝ ↦ Real.smoothTransition (n * (τ - t)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hg' (t : ℝ) : deriv (fun t : ℝ ↦ Real.smoothTransition (n * (τ - t))) t ≤ 0 :=
    Antitone.deriv_nonpos fun a b hab ↦
      Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg)
  have hb (m : ℕ) : ∃ C, ∀ t, ‖iteratedFDeriv ℝ m
      (fun t : ℝ ↦ Real.smoothTransition (n * (τ - t))) t‖ ≤ C := by
    have hlin : (fun t : ℝ ↦ Real.smoothTransition (n * (τ - t))) =
        fun t ↦ Real.smoothTransition (-n * t + n * τ) :=
      funext fun t ↦ congrArg _ (by ring)
    rw [hlin]
    exact Real.smoothTransition.exists_bound_iteratedFDeriv_comp_mul_add _ _ m
  refine integral_le_integral_multivariateGaussian_of_sum_nonneg hS hT
    (contDiff_prod fun k _ ↦ hg.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι) k).contDiff)
    (exists_bound_iteratedFDeriv_two_prod_comp_eval
      (φ := fun _ ↦ fun t ↦ Real.smoothTransition (n * (τ - t))) (fun _ ↦ hg)
      fun _ m _ ↦ hb m) fun x ↦ sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  refine mul_nonneg (by linarith [h i j, hdiag i, hdiag j]) ?_
  rw [iteratedFDeriv_two_prod_comp_eval_apply_single_of_ne
    (φ := fun _ ↦ fun t ↦ Real.smoothTransition (n * (τ - t))) (fun _ ↦ hg.contDiffAt) hij]
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (hg' _) (hg' _))
    (prod_nonneg fun k _ ↦ Real.smoothTransition.nonneg _)
