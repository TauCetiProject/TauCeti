/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Marcinkiewicz
import TauCeti.Probability.Independence.FinTwo
import TauCeti.Probability.Independence.LinearForms
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The Kac–Bernstein theorem

Let `X` and `Y` be independent real random variables. Then `X + Y` and `X - Y` are independent if
and only if `X` and `Y` are normal with equal variances. No moment is assumed, and point masses
count as normal.

For the forward direction, `X + Y` and `X - Y` are linear forms in two independent variables with
two distinct ratios of coefficients, so by
`ProbabilityTheory.iIndepFun.exists_polynomial_charFun_sum_eventuallyEq_cexp` the characteristic
functions of `X` and `Y` equal `exp Q` near `0` with `Q` a polynomial. By Marcinkiewicz's theorem
`TauCeti.isGaussian_of_charFun_eventuallyEq_cexp_eval` both laws are normal.
The variances agree because the covariance of `X + Y` and `X - Y` is `Var[X] - Var[Y]`; conversely,
this covariance vanishes for equal variances, and uncorrelated jointly normal variables are
independent.

## Main results

* `ProbabilityTheory.IndepFun.indepFun_add_sub_iff`: the Kac–Bernstein theorem.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Page numbers are those of the revised version. Thm 5.1.1, p. 61,
  attributed there to S. N. Bernstein (1941); the statement is attributed to M. Kac (1939) on p. 2.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If the sum and the difference of two independent real random variables are independent, then
the first variable is normal. -/
private lemma hasGaussianLaw_of_indepFun_add_sub {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) [IsProbabilityMeasure P]
    (h : (fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω) : HasGaussianLaw X P := by
  have hm : ∀ i, AEMeasurable ((![X, Y] : Fin 2 → Ω → ℝ) i) P := by
    simpa [Fin.forall_fin_two] using ⟨hX, hY⟩
  have hind : iIndepFun (![X, Y] : Fin 2 → Ω → ℝ) P := Probability.iIndepFun_fin_two_iff.2 hXY
  obtain ⟨Q, -, hQX⟩ := hind.exists_polynomial_charFun_sum_eventuallyEq_cexp hm (a := ![1, 1])
    (b := ![1, -1]) (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two])
    (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using h) 0
  have hfilter : (Finset.univ.filter fun i : Fin 2 ↦
      (![1, -1] : Fin 2 → ℝ) i / (![1, 1] : Fin 2 → ℝ) i =
        (![1, -1] : Fin 2 → ℝ) 0 / (![1, 1] : Fin 2 → ℝ) 0) = {0} := by
    ext i
    fin_cases i <;> norm_num
  rw [hfilter] at hQX
  simp only [Finset.sum_singleton, Matrix.cons_val_zero, one_mul] at hQX
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  have := isGaussian_of_charFun_eventuallyEq_cexp_eval hQX
  exact IsGaussian.hasGaussianLaw hX

/-- **The Kac–Bernstein theorem.** For independent real random variables `X` and `Y`, the sum
`X + Y` and the difference `X - Y` are independent if and only if `X` and `Y` are normal with equal
variances. No moment is assumed, and a point mass counts as normal. -/
theorem _root_.ProbabilityTheory.IndepFun.indepFun_add_sub_iff [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ((fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω) ↔
      HasGaussianLaw X P ∧ HasGaussianLaw Y P ∧ Var[X; P] = Var[Y; P] := by
  have hcov (hXg : HasGaussianLaw X P) (hYg : HasGaussianLaw Y P) :
      cov[fun ω ↦ X ω + Y ω, fun ω ↦ X ω - Y ω; P] = Var[X; P] - Var[Y; P] :=
    covariance_add_sub hXg.memLp_two hYg.memLp_two
  constructor
  · intro h
    have hXg := hasGaussianLaw_of_indepFun_add_sub hXY hX hY h
    have hYg : HasGaussianLaw Y P := by
      refine hasGaussianLaw_of_indepFun_add_sub hXY.symm hY hX ?_
      simpa [Function.comp_def, add_comm] using h.comp measurable_id measurable_neg
    refine ⟨hXg, hYg, sub_eq_zero.1 ?_⟩
    rw [← hcov hXg hYg]
    exact h.covariance_eq_zero (hXg.memLp_two.add hYg.memLp_two)
      (hXg.memLp_two.sub hYg.memLp_two)
  · rintro ⟨hXg, hYg, hvar⟩
    have hpair := (hXY.hasGaussianLaw hXg hYg).map_fun
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
    refine HasGaussianLaw.indepFun_of_covariance_eq_zero (by simpa using hpair) ?_
    rw [hcov hXg hYg, hvar, sub_self]

end TauCeti
