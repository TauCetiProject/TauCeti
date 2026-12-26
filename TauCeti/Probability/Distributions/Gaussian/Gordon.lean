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
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Product
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Interpolation
import TauCeti.Probability.StochasticOrder.Integral

/-!
# Gordon's inequality

Let `S` and `T` be positive semidefinite matrices indexed by pairs `(u, t) ∈ κ × ι`, thought of
as the covariances of two centred Gaussian families arranged in rows `u`. Suppose that they have
equal diagonals, that within each row the increments of `N(0, S)` are dominated by those of
`N(0, T)`,
`S (u, t) (u, t) + S (u, s) (u, s) - 2 S (u, t) (u, s) ≤` the same expression for `T`,
and that across distinct rows the increments of `N(0, T)` are dominated by those of `N(0, S)`.
Then for all real thresholds `τ u t`, the `N(0, S)`-probability that every row `u` has a coordinate
`x (u, t) ≥ τ u t` is at most the same `N(0, T)`-probability. For one common threshold `τ` this is
the event `minᵤ maxₜ x (u, t) ≥ τ`.

For a single row this is Slepian's lemma, `TauCeti.Probability.slepian`.

## Main statements

* `TauCeti.Probability.sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg`:
  for the smooth cutoff `x ↦ ∏ u, (1 - ∏ t, ψ (c (τ u t - x (u, t))))`, the sum
  `∑ p, ∑ q, (T p q - S p q) ∂_p∂_q f` of the Gaussian interpolation formula is nonnegative under
  the hypotheses of Gordon's inequality.
* `TauCeti.Probability.gordon`: Gordon's inequality for tails.
* `TauCeti.Probability.gordon_integral`: Gordon's inequality for expectations,
  `∫ minᵤ maxₜ x (u, t) dN(0, S) ≤ ∫ minᵤ maxₜ x (u, t) dN(0, T)`.

## Implementation notes

Write `ψ = Real.smoothTransition` and `h u t s = ψ (c (τ u t - s))` with `c > 0`, smooth
nonincreasing cutoffs. The cutoff `f x = ∏ u, (1 - ∏ t, h u t (x (u, t)))` is a separated product
over the rows `u`, each factor depending on the row `x (u, ·)` only, so its second partial
derivatives are given by
`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase` and
`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase`. For distinct
coordinates `(u, t) ≠ (u, s)` within a row, `∂∂ f ≤ 0`, since the mixed partial derivatives of
`∏ t, h u t (x (u, t))` are nonnegative
(`TauCeti.fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg`); the diagonal terms
`p = q` carry the factor `T p p - S p p = 0` and cancel under equal variances. Across distinct
rows, `∂∂ f ≥ 0`, as a product of two first partial derivatives of the sign of `c`
(`TauCeti.fderiv_prod_smoothTransition_apply_single`). Under equal variances the hypotheses say
`S - T ≥ 0` between distinct coordinates of a row and `S - T ≤ 0` across rows, so the
comparison principle `TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`
applied with the roles of `S` and `T` exchanged gives `∫ f dN(0, S) ≤ ∫ f dN(0, T)`. For
`c = n + 1 → ∞`, `f` tends pointwise to the indicator of `{x | ∀ u, ∃ t, τ u t ≤ x (u, t)}`, with
`|f| ≤ 1`, and dominated convergence concludes
(`MeasureTheory.Measure.tendsto_integral_prod_one_sub_prod_smoothTransition`); the second
derivative of `f` is bounded by
`TauCeti.exists_forall_norm_iteratedFDeriv_prod_one_sub_prod_smoothTransition_le`.

For the expectations, the tail inequality for all constant thresholds `τ` says that
`Z = minᵤ maxₜ x (u, t)` is stochastically larger under `N(0, T)` than under `N(0, S)`, which
orders its expectations
(`MeasureTheory.Integrable.integral_le_integral_of_forall_measureReal_le`); `Z` is integrable
because finite maxima and minima preserve integrability.

## References

* Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, Exercise 7.2.14 (pp. 167–168), stated there for
  one threshold `τ ≥ 0`; the proof does not use the sign of `τ`.
* Yehoram Gordon, *Some inequalities for Gaussian processes and applications*, Israel Journal of
  Mathematics 50 (1985), 265–289.

The tail inequality with one threshold for each coordinate is as in LML
(https://github.com/anhhuyalex/LML at commit 93778672ff3007b90105bd134be23350752feb30, Apache 2.0),
file `LeanMachineLearning/ForMathlib/Probability/Distributions/Gaussian/Matrix/GordonProcess.lean`
(`measureReal_multivariateGaussian_forall_exists_le_of_covariance`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- **The Gordon sign condition for a product of smooth cutoffs.** If `S` and `T` have equal
diagonals, the increments of `S` within each row are dominated by those of `T`, and the
increments of `T` across distinct rows are dominated by those of `S`, then for every real `c` the
cutoff `f x = ∏ u, (1 - ∏ t, ψ (c (τ u t - x (u, t))))` satisfies
`∑ p, ∑ q, (T p q - S p q) ∂_p∂_q f(x) ≥ 0` at every `x`. -/
theorem sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg
    [DecidableEq κ] [DecidableEq ι] {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s))
    (c : ℝ) (τ : κ → ι → ℝ) (x : EuclideanSpace ℝ (κ × ι)) :
    0 ≤ ∑ p, ∑ q, (T p q - S p q) * iteratedFDeriv ℝ 2
      (fun x : EuclideanSpace ℝ (κ × ι) ↦
        ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ u t - x (u, t))))) x
        ![EuclideanSpace.single p 1, EuclideanSpace.single q 1] := by
  set Φ : κ → (ι → ℝ) → ℝ := fun u y ↦ 1 - ∏ k, Real.smoothTransition (c * (τ u k - y k))
  -- The coordinates of `x`, arranged in rows, so that the cutoff is a separated product of rows.
  let e : EuclideanSpace ℝ (κ × ι) ≃L[ℝ] (κ → ι → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ × ι ↦ ℝ).trans
      (LinearEquiv.curry ℝ ℝ κ ι).toContinuousLinearEquiv
  have hfe : (fun x : EuclideanSpace ℝ (κ × ι) ↦
      ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ u t - x (u, t))))) =
      (fun z : κ → ι → ℝ ↦ ∏ u, Φ u (z u)) ∘ e := funext fun x ↦ by simp [e, Φ]
  have he (p : κ × ι) : e (EuclideanSpace.single p 1) = Pi.single p.1 (Pi.single p.2 1) := by
    ext v s
    by_cases hv : v = p.1 <;> by_cases hs : s = p.2 <;> simp [e, Prod.ext_iff, hv, hs]
  have hΦ (u : κ) : ContDiff ℝ 2 (Φ u) := contDiff_const.sub (contDiff_prod fun t _ ↦
    Real.smoothTransition.contDiff.comp
      (by fun_prop : ContDiff ℝ 2 fun y : ι → ℝ ↦ c * (τ u t - y t)))
  have hΦ₀ (u : κ) (y : ι → ℝ) : 0 ≤ Φ u y :=
    sub_nonneg.2 (Finset.prod_le_one₀ (fun _ _ ↦ Real.smoothTransition.nonneg _)
      fun _ _ ↦ Real.smoothTransition.le_one _)
  have hDΦ (u : κ) : fderiv ℝ (Φ u) = fun y ↦
      -fderiv ℝ (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ u k - z k))) y :=
    funext fun y ↦ fderiv_const_sub _
  -- The first partial derivatives of a row factor are `c` times these nonnegative numbers.
  have hD₀ (u : κ) (y : ι → ℝ) (t : ι) : 0 ≤ deriv Real.smoothTransition (c * (τ u t - y t)) *
      ∏ k ∈ Finset.univ.erase t, Real.smoothTransition (c * (τ u k - y k)) :=
    mul_nonneg (Real.smoothTransition.deriv_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ Real.smoothTransition.nonneg _)
  refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ ?_
  obtain ⟨u, t⟩ := p
  obtain ⟨v, s⟩ := q
  rw [iteratedFDeriv_two_apply, hfe]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply, he, he]
  rcases eq_or_ne u v with rfl | huv
  · -- Within a row: `S - T ≥ 0` and the mixed partial derivative of the row factor is `≤ 0`.
    rcases eq_or_ne t s with rfl | hts
    · simp [hdiag]
    rw [fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase
      (fun u ↦ (hΦ u).contDiffAt)]
    simp only [hDΦ, fderiv_fun_neg, neg_apply]
    exact mul_nonneg_of_nonpos_of_nonpos
      (by linarith [hrow u t s, hdiag (u, t), hdiag (u, s)])
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2
          (fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg c (τ u) _ hts))
        (Finset.prod_nonneg fun _ _ ↦ hΦ₀ _ _))
  · -- Across rows: `S - T ≤ 0` and the mixed partial derivative is a product of two first
    -- partial derivatives of the sign of `c`.
    rw [fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase
      (fun u ↦ (hΦ u).contDiffAt) huv]
    simp only [hDΦ, neg_apply, fderiv_prod_smoothTransition_apply_single]
    refine mul_nonneg (by linarith [hcross u v huv t s, hdiag (u, t), hdiag (v, s)])
      (mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ hΦ₀ _ _))
    nlinarith [mul_nonneg (mul_nonneg (hD₀ u (e x u) t) (hD₀ v (e x v) s)) (sq_nonneg c)]

/-- **Gordon's inequality.** Let two centred Gaussian families indexed by `κ × ι`, arranged in
rows `u ∈ κ`, have equal variances; suppose that within each row the increments of the first are
dominated by those of the second, and across distinct rows the increments of the second are
dominated by those of the first. Then for all real thresholds `τ u t` the probability that every
row `u` of the first family has a coordinate `(u, t)` at least `τ u t` is at most the same
probability for the second (Vershynin, *High-Dimensional Probability*, Exercise 7.2.14, for one
common threshold; Gordon 1985). -/
theorem gordon [DecidableEq κ] [DecidableEq ι] {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s)) (τ : κ → ι → ℝ) :
    (multivariateGaussian 0 S).real {x | ∀ u, ∃ t, τ u t ≤ x (u, t)} ≤
      (multivariateGaussian 0 T).real {x | ∀ u, ∃ t, τ u t ≤ x (u, t)} := by
  have hf (u : κ) (t : ι) : Measurable fun x : EuclideanSpace ℝ (κ × ι) ↦ x (u, t) := by
    fun_prop
  refine le_of_tendsto_of_tendsto'
    (Measure.tendsto_integral_prod_one_sub_prod_smoothTransition _ hf τ)
    (Measure.tendsto_integral_prod_one_sub_prod_smoothTransition _ hf τ) fun n ↦ ?_
  obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_prod_one_sub_prod_smoothTransition_le
    (fun u t ↦ (EuclideanSpace.proj (u, t) : StrongDual ℝ (EuclideanSpace ℝ (κ × ι))))
    ((n : ℝ) + 1) τ 2
  exact integral_le_integral_multivariateGaussian_of_sum_nonneg hT hS
    (contDiff_prod fun u _ ↦ contDiff_const.sub
      (contDiff_prod fun t _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop)))
    ⟨C, fun x ↦ by simpa using hC 2 le_rfl x⟩
    (sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg hdiag hrow hcross
      _ τ)

/-- **Gordon's inequality for expectations.** Under the hypotheses of Gordon's inequality
`TauCeti.Probability.gordon`, with both index types nonempty, the expected min–max
`E minᵤ maxₜ X (u, t)` of the first family is at most that of the second (Vershynin,
*High-Dimensional Probability*, Exercise 7.2.14, (7.12)). -/
theorem gordon_integral [DecidableEq κ] [DecidableEq ι] [Nonempty κ] [Nonempty ι]
    {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s)) :
    ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
        ∂multivariateGaussian 0 S ≤
      ∫ x, Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
        ∂multivariateGaussian 0 T := by
  set Z : EuclideanSpace ℝ (κ × ι) → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty
    (fun u ↦ Finset.univ.sup' Finset.univ_nonempty fun t ↦ x (u, t))
  have hint (A : Matrix (κ × ι) (κ × ι) ℝ) : Integrable Z (multivariateGaussian 0 A) :=
    integrable_finset_inf' _ fun u _ ↦ integrable_finset_sup' _ fun t _ ↦
      IsGaussian.integrable_id.eval_piLp (u, t)
  refine (hint S).integral_le_integral_of_forall_measureReal_le (hint T) fun τ ↦ ?_
  -- The event of Gordon's inequality is `{τ ≤ Z}`.
  have hA : {x : EuclideanSpace ℝ (κ × ι) | τ ≤ Z x} = {x | ∀ u, ∃ t, τ ≤ x (u, t)} := by
    ext x
    simp [Z, Finset.le_inf'_iff, Finset.le_sup'_iff]
  rw [hA]
  exact gordon hS hT hdiag hrow hcross fun _ _ ↦ τ

end TauCeti.Probability
