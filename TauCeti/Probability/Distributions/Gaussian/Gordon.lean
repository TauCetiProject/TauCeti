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
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Probability.Distributions.Gaussian.Interpolation
import TauCeti.Probability.Distributions.Gaussian.Slepian
import TauCeti.Probability.StochasticOrder.Integral

/-!
# Gordon's inequality

Let `S` and `T` be positive semidefinite matrices indexed by pairs `(u, t) ∈ κ × ι`, thought of
as the covariances of two centred Gaussian families arranged in rows `u`. Suppose that they have
equal diagonals, that within each row the increments of `N(0, S)` are dominated by those of
`N(0, T)`,
`S (u, t) (u, t) + S (u, s) (u, s) - 2 S (u, t) (u, s) ≤` the same expression for `T`,
and that across distinct rows the increments of `N(0, T)` are dominated by those of `N(0, S)`.
Then for every real `τ`, the `N(0, S)`-probability that every row has a coordinate at least `τ`,
that is `minᵤ maxₜ x (u, t) ≥ τ`, is at most the same `N(0, T)`-probability.

For a single row this is Slepian's lemma, `TauCeti.Probability.slepian`.

## Main statements

* `TauCeti.Probability.sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg`:
  for the smooth cutoff `x ↦ ∏ u, (1 - ∏ t, ψ (c (τ - x (u, t))))`, the sum
  `∑ p, ∑ q, (T p q - S p q) ∂_p∂_q f` of the Gaussian interpolation formula is nonnegative under
  the hypotheses of Gordon's inequality.
* `TauCeti.Probability.exists_forall_norm_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_le`:
  the same cutoff has a bounded second derivative.
* `TauCeti.Probability.tendsto_integral_prod_one_sub_prod_smoothTransition`: the integrals of
  these cutoffs converge to the probability of the event `minᵤ maxₜ x (u, t) ≥ τ`.
* `TauCeti.Probability.gordon`: Gordon's inequality for tails.
* `TauCeti.Probability.gordon_integral`: Gordon's inequality for expectations,
  `∫ minᵤ maxₜ x (u, t) dN(0, S) ≤ ∫ minᵤ maxₜ x (u, t) dN(0, T)`.

## Implementation notes

Write `ψ = Real.smoothTransition` and `h s = ψ (c (τ - s))` with `c > 0`, a smooth nonincreasing
cutoff. The cutoff `f x = ∏ u, (1 - ∏ t, h (x (u, t)))` is a separated product over the rows
`u`, each factor depending on the row `x (u, ·)` only, so its second partial derivatives are given
by `TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase` and
`TauCeti.fderiv_fderiv_prod_comp_eval_apply_single_self_eq_mul_prod_erase`. Within a row,
`∂∂ f ≤ 0`, since the mixed partial derivatives of `∏ t, h (x (u, t))` are nonnegative
(`TauCeti.Probability.fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg`). Across
distinct rows, `∂∂ f ≥ 0`, as a product of two first partial derivatives of the sign of `c`. Under
equal variances the hypotheses say `S - T ≥ 0` within rows and `S - T ≤ 0` across rows, so the
comparison principle `TauCeti.Probability.integral_le_integral_multivariateGaussian_of_sum_nonneg`
applied with the roles of `S` and `T` exchanged gives `∫ f dN(0, S) ≤ ∫ f dN(0, T)`. For
`c = n + 1 → ∞`, `f` tends pointwise to the indicator of `{x | ∀ u, ∃ t, τ ≤ x (u, t)}`, with
`|f| ≤ 1`, and dominated convergence concludes.

For the expectations, the tail inequality for all real `τ` says that `Z = minᵤ maxₜ x (u, t)` is
stochastically larger under `N(0, T)` than under `N(0, S)`, which orders its expectations
(`MeasureTheory.Measure.integral_le_integral_of_forall_measureReal_le`); `Z` is integrable, as
`|Z x| ≤ ‖x‖`.

## References

* Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, 2018, Exercise 7.2.14 (pp. 167–168), stated there for
  `τ ≥ 0`; the proof does not use the sign of `τ`.
* Yehoram Gordon, *Some inequalities for Gaussian processes and applications*, Israel Journal of
  Mathematics 50 (1985), 265–289.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Probability

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- **The Gordon sign condition for a product of smooth cutoffs.** If `S` and `T` have equal
diagonals, the increments of `S` within each row are dominated by those of `T`, and the
increments of `T` across distinct rows are dominated by those of `S`, then for every real `c` the
cutoff `f x = ∏ u, (1 - ∏ t, ψ (c (τ - x (u, t))))` satisfies
`∑ p, ∑ q, (T p q - S p q) ∂_p∂_q f(x) ≥ 0` at every `x`. -/
theorem sum_sum_mul_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_nonneg
    [DecidableEq κ] [DecidableEq ι] {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s))
    (c τ : ℝ) (x : EuclideanSpace ℝ (κ × ι)) :
    0 ≤ ∑ p, ∑ q, (T p q - S p q) * iteratedFDeriv ℝ 2
      (fun x : EuclideanSpace ℝ (κ × ι) ↦
        ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ - x (u, t))))) x
        ![EuclideanSpace.single p 1, EuclideanSpace.single q 1] := by
  set Φ : (ι → ℝ) → ℝ := fun y ↦ 1 - ∏ k, Real.smoothTransition (c * (τ - y k))
  -- The coordinates of `x`, arranged in rows, so that the cutoff is a separated product of rows.
  let e : EuclideanSpace ℝ (κ × ι) ≃L[ℝ] (κ → ι → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ × ι ↦ ℝ).trans
      (LinearEquiv.curry ℝ ℝ κ ι).toContinuousLinearEquiv
  have hfe : (fun x : EuclideanSpace ℝ (κ × ι) ↦
      ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ - x (u, t))))) =
      (fun z : κ → ι → ℝ ↦ ∏ u, Φ (z u)) ∘ e := rfl
  have he (p : κ × ι) : e (EuclideanSpace.single p 1) = Pi.single p.1 (Pi.single p.2 1) := by
    ext v s
    by_cases hv : v = p.1 <;> by_cases hs : s = p.2 <;> simp [e, Prod.ext_iff, hv, hs]
  have hΦ : ContDiff ℝ 2 Φ := contDiff_const.sub (contDiff_prod fun t _ ↦
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 2 fun y : ι → ℝ ↦ c * (τ - y t)))
  have hΦ₀ (y : ι → ℝ) : 0 ≤ Φ y :=
    sub_nonneg.2 (Finset.prod_le_one₀ (fun _ _ ↦ Real.smoothTransition.nonneg _)
      fun _ _ ↦ Real.smoothTransition.le_one _)
  have hDΦ : fderiv ℝ Φ = fun y ↦
      -fderiv ℝ (fun z : ι → ℝ ↦ ∏ k, Real.smoothTransition (c * (τ - z k))) y :=
    funext fun y ↦ fderiv_const_sub _
  -- The first partial derivatives of a row factor are `c` times these nonnegative numbers.
  have hD₀ (y : ι → ℝ) (t : ι) : 0 ≤ deriv Real.smoothTransition (c * (τ - y t)) *
      ∏ k ∈ Finset.univ.erase t, Real.smoothTransition (c * (τ - y k)) :=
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
      (fun _ ↦ hΦ.contDiffAt), hDΦ, fderiv_fun_neg, neg_apply, neg_apply]
    exact mul_nonneg_of_nonpos_of_nonpos
      (by linarith [hrow u t s, hdiag (u, t), hdiag (u, s)])
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (fderiv_fderiv_prod_smoothTransition_apply_single_single_nonneg c τ _ hts))
        (Finset.prod_nonneg fun _ _ ↦ hΦ₀ _))
  · -- Across rows: `S - T ≤ 0` and the mixed partial derivative is a product of two first
    -- partial derivatives of the sign of `c`.
    rw [fderiv_fderiv_prod_comp_eval_apply_single_single_eq_mul_prod_erase
      (fun _ ↦ hΦ.contDiffAt) huv, hDΦ, neg_apply, neg_apply,
      fderiv_prod_smoothTransition_apply_single, fderiv_prod_smoothTransition_apply_single]
    refine mul_nonneg (by linarith [hcross u v huv t s, hdiag (u, t), hdiag (v, s)])
      (mul_nonneg ?_ (Finset.prod_nonneg fun _ _ ↦ hΦ₀ _))
    nlinarith [mul_nonneg (mul_nonneg (hD₀ (e x u) t) (hD₀ (e x v) s)) (sq_nonneg c)]

/-- The smooth cutoff `x ↦ ∏ u, (1 - ∏ t, ψ (c (τ - x (u, t))))` on Euclidean space has a
bounded second derivative. -/
theorem exists_forall_norm_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_le
    (c τ : ℝ) :
    ∃ C, ∀ x : EuclideanSpace ℝ (κ × ι), ‖iteratedFDeriv ℝ 2
      (fun x : EuclideanSpace ℝ (κ × ι) ↦
        ∏ u, (1 - ∏ t, Real.smoothTransition (c * (τ - x (u, t))))) x‖ ≤ C := by
  -- Each row factor has bounded derivatives of order at most two.
  have hrow (u : κ) : ∃ C, ∀ l ≤ 2, ∀ x : EuclideanSpace ℝ (κ × ι), ‖iteratedFDeriv ℝ l
      (fun x : EuclideanSpace ℝ (κ × ι) ↦
        1 - ∏ t, Real.smoothTransition (c * (τ - x (u, t)))) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_prod_smoothTransition_le
      (fun t ↦ (EuclideanSpace.proj (u, t) : StrongDual ℝ (EuclideanSpace ℝ (κ × ι)))) c τ 2
    have hG : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (κ × ι) ↦
        ∏ t, Real.smoothTransition (c * (τ - x (u, t))) :=
      contDiff_prod fun t _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop)
    refine ⟨1 + C, fun l hl x ↦ ?_⟩
    rw [fun_iteratedFDeriv_sub_apply contDiffAt_const
      (hG.contDiffAt.of_le (by exact_mod_cast hl))]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (by simpa using hC l hl x))
    rcases l with _ | l
    · simp
    · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l)]
  choose C hC using hrow
  refine ⟨2 ^ (2 * Fintype.card κ) * ∏ u, C u, fun x ↦ ?_⟩
  exact norm_iteratedFDeriv_prod_le_of_forall_le Finset.univ
    (fun u _ ↦ contDiff_const.sub
      (contDiff_prod fun t _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop)))
    (k := 2) le_rfl (fun u _ l hl ↦ hC u l hl x) 2 le_rfl

/-- **Smoothing the min–max event.** For a finite measure `μ`, the integrals of the smooth
cutoffs `x ↦ ∏ u, (1 - ∏ t, ψ ((n + 1) (τ - x (u, t))))` converge to the measure of
`{x | ∀ u, ∃ t, τ ≤ x (u, t)}`, the event `minᵤ maxₜ x (u, t) ≥ τ`. -/
theorem tendsto_integral_prod_one_sub_prod_smoothTransition
    (μ : Measure (EuclideanSpace ℝ (κ × ι))) [IsFiniteMeasure μ] (τ : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ x, ∏ u, (1 - ∏ t, Real.smoothTransition ((n + 1) * (τ - x (u, t)))) ∂μ) atTop
      (𝓝 (μ.real {x | ∀ u, ∃ t, τ ≤ x (u, t)})) := by
  set A : Set (EuclideanSpace ℝ (κ × ι)) := {x | ∀ u, ∃ t, τ ≤ x (u, t)}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iUnion fun t ↦
      measurableSet_le measurable_const (by fun_prop)
  -- The smooth cutoffs converge pointwise to the indicator of `A`.
  have hpt (x : EuclideanSpace ℝ (κ × ι)) :
      Tendsto (fun n : ℕ ↦ ∏ u, (1 - ∏ t, Real.smoothTransition ((n + 1) * (τ - x (u, t)))))
        atTop (𝓝 (A.indicator 1 x)) := by
    have hu (u : κ) := (Real.smoothTransition.tendsto_prod_indicator
      (fun t (x : EuclideanSpace ℝ (κ × ι)) ↦ τ - x (u, t)) (fun _ ↦ 0) x).const_sub 1
    simp only [sub_zero] at hu
    convert tendsto_finsetProd Finset.univ fun u _ ↦ hu u using 2
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      refine (Finset.prod_eq_one fun u _ ↦ ?_).symm
      obtain ⟨t, ht⟩ := hx u
      rw [Set.indicator_of_notMem (by simpa using ⟨t, ht⟩), sub_zero]
    · rw [Set.indicator_of_notMem hx]
      simp only [A, Set.mem_ofPred_eq, not_forall, not_exists, not_le] at hx
      obtain ⟨u, hu⟩ := hx
      refine (Finset.prod_eq_zero (Finset.mem_univ u) ?_).symm
      rw [Set.indicator_of_mem (by simpa using hu), Pi.one_apply, sub_self]
  -- The cutoffs take values in `[0, 1]`, so dominated convergence applies.
  rw [← integral_indicator_one hA]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
    (integrable_const 1) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ hpt)
  · exact (continuous_finsetProd _ fun u _ ↦ continuous_const.sub
      (continuous_finsetProd _ fun t _ ↦
        Real.smoothTransition.continuous.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun u _ ↦ ?_
    have h₀ := Finset.prod_nonneg fun t (_ : t ∈ Finset.univ) ↦
      Real.smoothTransition.nonneg ((n + 1) * (τ - x (u, t)))
    have h₁ := Finset.prod_le_one₀ (fun t (_ : t ∈ Finset.univ) ↦
      Real.smoothTransition.nonneg ((n + 1) * (τ - x (u, t))))
        fun t _ ↦ Real.smoothTransition.le_one _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith

/-- **Gordon's inequality.** Let two centred Gaussian families indexed by `κ × ι`, arranged in
rows `u ∈ κ`, have equal variances; suppose that within each row the increments of the first are
dominated by those of the second, and across distinct rows the increments of the second are
dominated by those of the first. Then for every real `τ` the probability that every row of the
first family has a coordinate at least `τ` is at most the same probability for the second
(Vershynin, *High-Dimensional Probability*, Exercise 7.2.14; Gordon 1985). -/
theorem gordon [DecidableEq κ] [DecidableEq ι] {S T : Matrix (κ × ι) (κ × ι) ℝ}
    (hS : S.PosSemidef) (hT : T.PosSemidef) (hdiag : ∀ p, S p p = T p p)
    (hrow : ∀ u t s, S (u, t) (u, t) + S (u, s) (u, s) - 2 * S (u, t) (u, s) ≤
      T (u, t) (u, t) + T (u, s) (u, s) - 2 * T (u, t) (u, s))
    (hcross : ∀ u v, u ≠ v → ∀ t s, T (u, t) (u, t) + T (v, s) (v, s) - 2 * T (u, t) (v, s) ≤
      S (u, t) (u, t) + S (v, s) (v, s) - 2 * S (u, t) (v, s)) (τ : ℝ) :
    (multivariateGaussian 0 S).real {x | ∀ u, ∃ t, τ ≤ x (u, t)} ≤
      (multivariateGaussian 0 T).real {x | ∀ u, ∃ t, τ ≤ x (u, t)} := by
  refine le_of_tendsto_of_tendsto' (tendsto_integral_prod_one_sub_prod_smoothTransition _ τ)
    (tendsto_integral_prod_one_sub_prod_smoothTransition _ τ) fun n ↦ ?_
  exact integral_le_integral_multivariateGaussian_of_sum_nonneg hT hS
    (contDiff_prod fun u _ ↦ contDiff_const.sub
      (contDiff_prod fun t _ ↦ Real.smoothTransition.contDiff.comp (by fun_prop)))
    (exists_forall_norm_iteratedFDeriv_two_prod_one_sub_prod_smoothTransition_le _ τ)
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
  have hZ : Continuous Z :=
    Continuous.finset_inf'_apply _ fun u _ ↦ Continuous.finset_sup'_apply _ fun t _ ↦ by fun_prop
  -- The min–max is integrable, since it is bounded by the norm.
  have hint (A : Matrix (κ × ι) (κ × ι) ℝ) : Integrable Z (multivariateGaussian 0 A) := by
    refine IsGaussian.integrable_id.norm.mono' hZ.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    obtain ⟨u₀⟩ := ‹Nonempty κ›
    obtain ⟨t₀⟩ := ‹Nonempty ι›
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨Finset.le_inf' _ _ fun u _ ↦ ?_, (Finset.inf'_le _ (Finset.mem_univ u₀)).trans
      (Finset.sup'_le _ _ fun t _ ↦ (le_abs_self _).trans (PiLp.norm_apply_le x (u₀, t)))⟩
    exact (neg_le.1 ((neg_le_abs _).trans (PiLp.norm_apply_le x (u, t₀)))).trans
      (Finset.le_sup' (fun t ↦ x (u, t)) (Finset.mem_univ t₀))
  refine Measure.integral_le_integral_of_forall_measureReal_le (hint S) (hint T) fun τ ↦ ?_
  -- The event of Gordon's inequality is `{τ ≤ Z}`.
  have hA : {x : EuclideanSpace ℝ (κ × ι) | τ ≤ Z x} = {x | ∀ u, ∃ t, τ ≤ x (u, t)} := by
    ext x
    simp [Z, Finset.le_inf'_iff, Finset.le_sup'_iff]
  rw [hA]
  exact gordon hS hT hdiag hrow hcross τ

end TauCeti.Probability
