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
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Probability.Distributions.Gaussian.Interpolation

/-!
# Slepian's lemma

Let `S` and `T` be positive semidefinite matrices with equal diagonals, and suppose that the
increments of `N(0, S)` are dominated by those of `N(0, T)`:
`S i i + S j j - 2 S i j ≤ T i i + T j j - 2 T i j` for all `i, j`. Then for every real `τ`, the
`N(0, S)`-probability that some coordinate reaches `τ` is at most the same `N(0, T)`-probability.

## Main statements

* `TauCeti.Probability.sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg`: for the
  smooth cutoff `x ↦ ∏ k, ψ (c (τ - x k))`, the sum `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f` of the
  Gaussian interpolation formula is nonnegative under the hypotheses of Slepian's lemma.
* `TauCeti.Probability.exists_forall_norm_iteratedFDeriv_two_prod_smoothTransition_le`: the same
  cutoff has a bounded second derivative.
* `TauCeti.Probability.slepian`: Slepian's lemma.

## Implementation notes

Under equal variances the increment hypothesis says `T i j ≤ S i j`. For `n : ℕ` the cutoff
`fₙ x = ∏ k, ψ ((n + 1) (τ - x k))`, with `ψ = Real.smoothTransition`, is a product of
nonincreasing factors, so its mixed partial derivatives `∂ᵢ∂ⱼ fₙ`, `i ≠ j`, are nonnegative, and
the diagonal terms carry the factor `S i i - T i i = 0`. The comparison principle
`TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg` then gives
`∫ fₙ dN(0, T) ≤ ∫ fₙ dN(0, S)`. As `n → ∞`, `fₙ` tends pointwise to the indicator of
`{x | ∀ k, x k < τ}` (`Real.smoothTransition.tendsto_prod_indicator`), with `|fₙ| ≤ 1`, so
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
cutoff `f x = ∏ k, ψ (c (τ - x k))` satisfies `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f(x) ≥ 0` at every
`x`. -/
theorem sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg [DecidableEq ι]
    {S T : Matrix ι ι ℝ} (hdiag : ∀ i, S i i = T i i)
    (hinc : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j)
    (c τ : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ ∑ i, ∑ j, (S i j - T i j) * iteratedFDeriv ℝ 2
      (fun x : EuclideanSpace ℝ ι ↦ ∏ k, Real.smoothTransition (c * (τ - x k))) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  set φ : ι → ℝ → ℝ := fun _ s ↦ Real.smoothTransition (c * (τ - s))
  have hφ : ∀ k, ContDiffAt ℝ 2 (φ k) (x k) := fun k ↦
    (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt
  have hφ' (k : ι) (t : ℝ) :
      deriv (φ k) t = deriv Real.smoothTransition (c * (τ - t)) * (c * -1) :=
    (((hasDerivAt_id' t).const_sub τ).const_mul c).smoothTransition.deriv
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  refine mul_nonneg (by linarith [hinc i j, hdiag i, hdiag j]) ?_
  rw [EuclideanSpace.iteratedFDeriv_two_comp_ofLp_apply_single (fun z : ι → ℝ ↦ ∏ k, φ k (z k)),
    fderiv_fderiv_prod_comp_eval_apply_single_single hφ i j, Function.update_of_ne hij]
  set g : ι → ℝ := fun k ↦
    Function.update (Function.update φ j (deriv (φ j))) i (deriv (φ i)) k (x k)
  -- The product is `∏ k, g k` with the factor `g k` written out.
  change 0 ≤ ∏ k, g k
  have hg : ∀ k ∈ (Finset.univ.erase i).erase j, 0 ≤ g k := fun k hk ↦ by
    obtain ⟨hkj, hk⟩ := Finset.mem_erase.1 hk
    simp only [g, Function.update_of_ne (Finset.ne_of_mem_erase hk), Function.update_of_ne hkj, φ]
    exact Real.smoothTransition.nonneg _
  rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
  refine mul_nonneg ?_ (Finset.prod_nonneg hg)
  -- The two derivative factors have the sign of `-c` each, so their product is nonnegative.
  simp only [g, Function.update_self, Function.update_of_ne hij.symm, hφ']
  nlinarith [mul_nonneg (mul_nonneg (Real.smoothTransition.deriv_nonneg (c * (τ - x i)))
    (Real.smoothTransition.deriv_nonneg (c * (τ - x j)))) (sq_nonneg c)]

/-- The smooth cutoff `x ↦ ∏ k, ψ (c (τ - x k))` on Euclidean space has a bounded second
derivative. -/
theorem exists_forall_norm_iteratedFDeriv_two_prod_smoothTransition_le (c τ : ℝ) :
    ∃ C, ∀ x : EuclideanSpace ℝ ι, ‖iteratedFDeriv ℝ 2
      (fun x : EuclideanSpace ℝ ι ↦ ∏ k, Real.smoothTransition (c * (τ - x k))) x‖ ≤ C := by
  set h : ℝ → ℝ := fun s ↦ Real.smoothTransition (c * (τ - s))
  have hh : ContDiff ℝ 2 h := Real.smoothTransition.contDiff.comp (by fun_prop)
  -- Every derivative of the one-variable cutoff is bounded.
  have hB : ∀ l, ∃ C, ∀ t, ‖iteratedFDeriv ℝ l h t‖ ≤ C := fun l ↦ by
    obtain ⟨A, hA⟩ := Real.smoothTransition.exists_forall_norm_iteratedDeriv_le l
    have hh' : h = fun s ↦ Real.smoothTransition (c * τ + (-c) • s) := by
      funext s
      simp only [h, smul_eq_mul]
      congr 1
      ring
    refine ⟨‖-c‖ ^ l * A, fun t ↦ ?_⟩
    rw [hh', norm_iteratedFDeriv_comp_add_const_smul, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    gcongr
    exact hA _
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_of_forall_exists_bound (𝕜 := ℝ) (f := h) 2
    fun l _ ↦ hB l
  let P (k : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj k
  refine ⟨2 ^ (2 * Fintype.card ι) * ∏ k, B * max 1 ‖P k‖ ^ 2, fun x ↦ ?_⟩
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num) 0)
  refine norm_iteratedFDeriv_prod_le_of_forall_le (f := fun k ↦ h ∘ P k) Finset.univ
    (fun k _ ↦ hh.comp (P k).contDiff) (k := 2) (by norm_num) (fun k _ l hl ↦ ?_) 2 le_rfl
  refine ((P k).norm_iteratedFDeriv_comp_right_le hh x (by exact_mod_cast hl)).trans ?_
  gcongr
  · exact hB l hl _
  · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) l).trans
      (pow_le_pow_right₀ (le_max_left _ _) hl)

/-- **Slepian's lemma.** If two centred Gaussian vectors have equal variances and the increments
of the first are dominated by those of the second, then for every real `τ` the probability that
some coordinate of the first reaches `τ` is at most the same probability for the second
(Vershynin, *High-Dimensional Probability*, Theorem 7.2.1 and Theorem 7.2.9). -/
theorem slepian [DecidableEq ι] {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hdiag : ∀ i, S i i = T i i)
    (hinc : ∀ i j, S i i + S j j - 2 * S i j ≤ T i i + T j j - 2 * T i j) (τ : ℝ) :
    (multivariateGaussian 0 S).real {x | ∃ i, τ ≤ x i} ≤
      (multivariateGaussian 0 T).real {x | ∃ i, τ ≤ x i} := by
  set A : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i < τ}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) measurable_const
  have hc : {x : EuclideanSpace ℝ ι | ∃ i, τ ≤ x i} = Aᶜ := by
    ext x
    simp [A]
  rw [hc, measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ]
  suffices (multivariateGaussian 0 T).real A ≤ (multivariateGaussian 0 S).real A by linarith
  -- The smooth cutoffs converge to the indicator of `A`, with the bound `1`.
  have hlim (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
      Tendsto (fun n : ℕ ↦ ∫ x, ∏ k, Real.smoothTransition ((n + 1) * (τ - x k)) ∂μ)
        atTop (𝓝 (μ.real A)) := by
    rw [← integral_indicator_one hA]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · exact (continuous_finsetProd _ fun k _ ↦
        Real.smoothTransition.continuous.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
        Real.smoothTransition.abs_le_one _
    · simpa only [sub_zero, sub_pos] using Real.smoothTransition.tendsto_prod_indicator
        (fun k (x : EuclideanSpace ℝ ι) ↦ τ - x k) (fun _ ↦ 0) x
  refine le_of_tendsto_of_tendsto' (hlim _) (hlim _) fun n ↦ ?_
  exact integral_le_integral_multivariateGaussian_of_sum_nonneg hS hT
    (contDiff_prod fun k _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop))
    (exists_forall_norm_iteratedFDeriv_two_prod_smoothTransition_le _ τ)
    (sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg hdiag hinc _ τ)

end TauCeti.Probability
