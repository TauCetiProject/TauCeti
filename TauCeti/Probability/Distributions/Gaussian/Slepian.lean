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
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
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

* `TauCeti.Probability.fderiv_prod_smoothTransition_apply_single`: the partial derivatives of the
  smooth cutoff `z ↦ ∏ k, ψ (c (τ - z k))`.
* `TauCeti.Probability.fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg`: the
  mixed second partial derivatives of the smooth cutoff `z ↦ ∏ k, ψ (c (τ - z k))` are
  nonnegative.
* `TauCeti.Probability.sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg`: for the
  same cutoff on Euclidean space, the sum `∑ᵢ ∑ⱼ (S i j - T i j) ∂ᵢ∂ⱼ f` of the Gaussian
  interpolation formula is nonnegative under the hypotheses of Slepian's lemma.
* `TauCeti.Probability.exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le`: a product
  `x ↦ ∏ k, ψ (c (τ - ℓ k x))` of cutoffs of continuous linear functionals has bounded
  derivatives of every order.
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

/-- **The partial derivatives of a product of smooth cutoffs.** Differentiating the cutoff
`z ↦ ∏ k, ψ (c (τ - z k))` on `ι → ℝ` in the `i`-th variable gives
`-c ψ' (c (τ - z i)) ∏ k ≠ i, ψ (c (τ - z k))`, of the sign of `-c`. -/
theorem fderiv_prod_smoothTransition_apply_single [DecidableEq ι] (c τ : ℝ) (y : ι → ℝ)
    (i : ι) :
    fderiv ℝ (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ - z k))) y (Pi.single i 1) =
      -c * (deriv Real.smoothTransition (c * (τ - y i)) *
        ∏ k ∈ Finset.univ.erase i, Real.smoothTransition (c * (τ - y k))) := by
  set φ : ι → ℝ → ℝ := fun _ s ↦ Real.smoothTransition (c * (τ - s))
  have hφ' : deriv (φ i) (y i) = deriv Real.smoothTransition (c * (τ - y i)) * (c * -1) :=
    (((hasDerivAt_id' (y i)).const_sub τ).const_mul c).smoothTransition.deriv
  rw [fderiv_prod_comp_eval_apply_single (φ := φ) (fun k ↦
      (Real.smoothTransition.contDiff.comp (by fun_prop) : ContDiff ℝ 1 (φ k)).differentiable
        one_ne_zero _) i,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, hφ',
    Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
  ring

/-- **The mixed partial derivatives of a product of smooth cutoffs are nonnegative.** For every
real `c`, the cutoff `z ↦ ∏ k, ψ (c (τ - z k))` on `ι → ℝ` has nonnegative mixed second partial
derivatives `∂ᵢ∂ⱼ`, `i ≠ j`: each of the two differentiated factors has the sign of `-c`. -/
theorem fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg [DecidableEq ι]
    (c τ : ℝ) (y : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ - z k)))) y
      (Pi.single i 1) (Pi.single j 1) := by
  set φ : ι → ℝ → ℝ := fun _ s ↦ Real.smoothTransition (c * (τ - s))
  have hφ : ∀ k, ContDiffAt ℝ 2 (φ k) (y k) := fun k ↦
    (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt
  have hφ' (k : ι) (t : ℝ) :
      deriv (φ k) t = deriv Real.smoothTransition (c * (τ - t)) * (c * -1) :=
    (((hasDerivAt_id' t).const_sub τ).const_mul c).smoothTransition.deriv
  rw [fderiv_fderiv_prod_comp_eval_apply_single_single hφ i j, Function.update_of_ne hij]
  set g : ι → ℝ := fun k ↦
    Function.update (Function.update φ j (deriv (φ j))) i (deriv (φ i)) k (y k)
  have hg : ∀ k ∈ (Finset.univ.erase i).erase j, 0 ≤ g k := fun k hk ↦ by
    obtain ⟨hkj, hk⟩ := Finset.mem_erase.1 hk
    simp only [g, Function.update_of_ne (Finset.ne_of_mem_erase hk), Function.update_of_ne hkj, φ]
    exact Real.smoothTransition.nonneg _
  rw [← Finset.mul_prod_erase _ g (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
  refine mul_nonneg ?_ (Finset.prod_nonneg hg)
  -- The two derivative factors have the sign of `-c` each, so their product is nonnegative.
  simp only [g, Function.update_self, Function.update_of_ne hij.symm, hφ']
  nlinarith [mul_nonneg (mul_nonneg (Real.smoothTransition.deriv_nonneg (c * (τ - y i)))
    (Real.smoothTransition.deriv_nonneg (c * (τ - y j)))) (sq_nonneg c)]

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
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hdiag]
  refine mul_nonneg (by linarith [hinc i j, hdiag i, hdiag j]) ?_
  rw [iteratedFDeriv_two_comp_ofLp_apply
      (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ - z k))),
    PiLp.ofLp_single, PiLp.ofLp_single]
  exact fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg c τ _ hij

/-- A product `x ↦ ∏ k, ψ (c (τ - ℓ k x))` of smooth cutoffs of continuous linear functionals
`ℓ k` has bounded derivatives: for every `m` there is one bound on its derivatives of all orders
at most `m`. -/
theorem exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : ι → StrongDual ℝ E) (c τ : ℝ) (m : ℕ) :
    ∃ C, ∀ l ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ l
      (fun x : E ↦ ∏ k, Real.smoothTransition (c * (τ - ℓ k x))) x‖ ≤ C := by
  set h : ℝ → ℝ := fun s ↦ Real.smoothTransition (c * (τ - s))
  have hh : ContDiff ℝ m h := Real.smoothTransition.contDiff.comp (by fun_prop)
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
  obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_of_forall_exists_bound (𝕜 := ℝ) (f := h) m
    fun l _ ↦ hB l
  refine ⟨2 ^ (m * Fintype.card ι) * ∏ k, B * max 1 ‖ℓ k‖ ^ m, fun l hl x ↦ ?_⟩
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  refine norm_iteratedFDeriv_prod_le_of_forall_le (f := fun k ↦ h ∘ ℓ k) Finset.univ
    (fun k _ ↦ hh.comp (ℓ k).contDiff) (k := m) le_rfl (fun k _ l hl ↦ ?_) l hl
  refine ((ℓ k).norm_iteratedFDeriv_comp_right_le hh x (by exact_mod_cast hl)).trans ?_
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
  -- The integrals of the smooth cutoffs converge to the measure of `A`.
  have hlim (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
      Tendsto (fun n : ℕ ↦ ∫ x, ∏ k, Real.smoothTransition ((n + 1) * (τ - x k)) ∂μ)
        atTop (𝓝 (μ.real A)) := by
    simpa only [sub_zero, sub_pos] using Real.smoothTransition.tendsto_integral_prod μ
      (u := fun k (x : EuclideanSpace ℝ ι) ↦ τ - x k)
      (fun k ↦ (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ τ - x k).measurable)
      (fun _ ↦ 0)
  refine le_of_tendsto_of_tendsto' (hlim _) (hlim _) fun n ↦ ?_
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le
    (fun k ↦ (EuclideanSpace.proj k : StrongDual ℝ (EuclideanSpace ℝ ι))) ((n : ℝ) + 1) τ 2
  exact integral_le_integral_multivariateGaussian_of_sum_nonneg hS hT
    (contDiff_prod fun k _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop))
    ⟨C, fun x ↦ by simpa using hC 2 le_rfl x⟩
    (sum_sum_mul_iteratedFDeriv_two_prod_smoothTransition_nonneg hdiag hinc _ τ)

end TauCeti.Probability
