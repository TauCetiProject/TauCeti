/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Analytic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Independence.FinTwo
import TauCeti.Probability.Independence.LinearForms

/-!
# The Kac–Bernstein theorem

Let `X` and `Y` be independent real random variables. Then `X + Y` and `X - Y` are independent if
and only if `X` and `Y` are normal with equal variances. No moment is assumed, and point masses
count as normal.

For the forward direction, `X + Y` and `X - Y` are linear forms in two independent variables with
two distinct ratios of coefficients, so by
`ProbabilityTheory.iIndepFun.exists_polynomial_charFun_sum_eq_cexp` the characteristic functions
of `X` and `Y` equal `exp Q` near `0` with `Q` a polynomial of degree at most two. Since `exp ∘ Q`
is entire, the equality holds on the whole line, and the law is normal. The variances agree because
the covariance of `X + Y` and `X - Y` is `Var[X] - Var[Y]`; conversely, this covariance vanishes
for equal variances, and uncorrelated jointly normal variables are independent.

## Main results

* `ProbabilityTheory.IndepFun.indepFun_add_sub_iff`: the Kac–Bernstein theorem.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Page numbers are those of the revised version. Thm 5.1.1, p. 61,
  attributed there to S. N. Bernstein (1941); the statement is attributed to M. Kac (1939) on p. 2.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A probability measure on `ℝ` whose characteristic function equals `exp Q` near `0`, for a
polynomial `Q` of degree at most two, is normal. -/
private lemma isGaussian_of_charFun_eventuallyEq_cexp_of_natDegree_le_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {Q : Polynomial ℂ} (hQ : Q.natDegree ≤ 2)
    (h : ∀ᶠ t : ℝ in 𝓝 0, charFun μ t = exp (Q.eval (t : ℂ))) : IsGaussian μ := by
  have hf : Differentiable ℂ fun z ↦ exp (Q.eval z) := Q.differentiable.cexp
  -- The equality extends to the whole line.
  have hext (t : ℝ) : charFun μ t = exp (Q.eval (t : ℂ)) := by
    refine Eq.trans ?_ (eq_integral_cexp_of_charFun_eventuallyEq (f := fun z ↦ exp (Q.eval z)) h
      hf.differentiableOn (z := (t : ℂ)) (lt_add_one _)).symm
    rw [charFun_apply_real]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring_nf)
  have hμ : MemLp id 2 μ := by
    exact_mod_cast
      memLp_id_of_charFun_eventuallyEq (f := fun z ↦ exp (Q.eval z)) h (hf.analyticAt 0) 2
  have hd (R : Polynomial ℂ) (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ R.eval (t : ℂ)) (R.derivative.eval (t : ℂ)) t :=
    (R.hasDerivAt (t : ℂ)).comp_ofReal
  have hd1 : deriv (charFun μ) = fun t : ℝ ↦
      exp (Q.eval (t : ℂ)) * Q.derivative.eval (t : ℂ) := by
    funext t
    rw [funext hext]
    exact (hd Q t).cexp.deriv
  -- So `φ'' φ - φ' ^ 2 = Q'' φ ^ 2`, and `Q''` is constant.
  have hQ2 : Q.derivative.derivative = Polynomial.C (Q.derivative.derivative.coeff 0) := by
    refine Polynomial.eq_C_of_natDegree_eq_zero ?_
    have h1 := Polynomial.natDegree_derivative_le Q
    have h2 := Polynomial.natDegree_derivative_le Q.derivative
    omega
  rw [Probability.eq_gaussianReal_of_deriv_charFun hμ (c := Q.derivative.derivative.coeff 0)
    fun t _ ↦ ?_]
  · infer_instance
  · rw [hd1, ((hd Q t).cexp.fun_mul (hd Q.derivative t)).deriv, hext, hQ2, Polynomial.eval_C,
      Polynomial.coeff_C_zero]
    ring

/-- If the sum and the difference of two independent real random variables are independent, then
the first variable is normal. -/
private lemma hasGaussianLaw_of_indepFun_add_sub {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) [IsProbabilityMeasure P]
    (h : (fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω) : HasGaussianLaw X P := by
  have hm : ∀ i, AEMeasurable ((![X, Y] : Fin 2 → Ω → ℝ) i) P := by
    simpa [Fin.forall_fin_two] using ⟨hX, hY⟩
  have hind : iIndepFun (![X, Y] : Fin 2 → Ω → ℝ) P := Probability.iIndepFun_fin_two_iff.2 hXY
  obtain ⟨Q, hQ, hQX⟩ := hind.exists_polynomial_charFun_sum_eq_cexp hm (a := ![1, 1])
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
  have := isGaussian_of_charFun_eventuallyEq_cexp_of_natDegree_le_two
    (hQ.trans (Finset.card_image_le.trans (by simp))) hQX
  exact IsGaussian.hasGaussianLaw hX

/-- The covariance of the sum and the difference of two independent square integrable random
variables is the difference of their variances. -/
private lemma covariance_add_sub_of_indepFun [IsFiniteMeasure P] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[fun ω ↦ X ω + Y ω, fun ω ↦ X ω - Y ω; P] = Var[X; P] - Var[Y; P] := by
  have h : cov[X + Y, X - Y; P] = Var[X; P] - Var[Y; P] := by
    rw [covariance_add_left hX hY (hX.sub hY), covariance_sub_right hX hX hY,
      covariance_sub_right hY hX hY, covariance_comm Y X, hXY.covariance_eq_zero hX hY,
      covariance_self hX.aestronglyMeasurable.aemeasurable,
      covariance_self hY.aestronglyMeasurable.aemeasurable]
    ring
  simpa only [Pi.add_def, Pi.sub_def] using h

/-- **The Kac–Bernstein theorem.** For independent real random variables `X` and `Y`, the sum
`X + Y` and the difference `X - Y` are independent if and only if `X` and `Y` are normal with equal
variances. No moment is assumed, and a point mass counts as normal. -/
theorem _root_.ProbabilityTheory.IndepFun.indepFun_add_sub_iff [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ((fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω) ↔
      HasGaussianLaw X P ∧ HasGaussianLaw Y P ∧ Var[X; P] = Var[Y; P] := by
  constructor
  · intro h
    have hXg := hasGaussianLaw_of_indepFun_add_sub hXY hX hY h
    have hYg : HasGaussianLaw Y P := by
      refine hasGaussianLaw_of_indepFun_add_sub hXY.symm hY hX ?_
      simpa [Function.comp_def, add_comm] using h.comp measurable_id measurable_neg
    refine ⟨hXg, hYg, sub_eq_zero.1 ?_⟩
    rw [← covariance_add_sub_of_indepFun hXY hXg.memLp_two hYg.memLp_two]
    exact h.covariance_eq_zero (hXg.memLp_two.add hYg.memLp_two)
      (hXg.memLp_two.sub hYg.memLp_two)
  · rintro ⟨hXg, hYg, hvar⟩
    have hpair := (hXY.hasGaussianLaw hXg hYg).map_fun
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
    refine HasGaussianLaw.indepFun_of_covariance_eq_zero (by simpa using hpair) ?_
    rw [covariance_add_sub_of_indepFun hXY hXg.memLp_two hYg.memLp_two, hvar, sub_self]

end TauCeti
