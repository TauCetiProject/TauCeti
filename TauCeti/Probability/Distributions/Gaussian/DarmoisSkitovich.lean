/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Decomposition
import TauCeti.Probability.Distributions.Gaussian.Marcinkiewicz
import TauCeti.Probability.Independence.LinearForms
import TauCeti.Probability.Moments.Variance

/-!
# The Darmois–Skitovich theorem

Let `X i` be finitely many independent real random variables, and let `L = ∑ a i * X i` and
`M = ∑ b i * X i` be linear forms with all coefficients nonzero. If `L` and `M` are independent,
then every `X i` is normal. No moment is assumed, the variables need not have the same law, and a
point mass counts as normal, as in Mathlib.

Normal variables satisfy the hypothesis exactly when `L` and `M` are uncorrelated, so `L` and `M`
are independent if and only if every `X i` is normal and `∑ a i * b i * Var[X i] = 0`. The
Kac–Bernstein theorem, `ProbabilityTheory.IndepFun.indepFun_add_sub_iff`, is the case of the sum
and the difference of two variables.

The coefficients must be nonzero: for `L = X 0` and `M = X 1` the forms are independent whatever
the laws of `X 0` and `X 1`.

Group the indices by the ratio `b i / a i`. The partial sum of `a i * X i` over each group has a
characteristic function equal to `exp Q` near `0` for a polynomial `Q`
(`ProbabilityTheory.iIndepFun.exists_polynomial_charFun_sum_eventuallyEq_cexp`), so it is normal by
Marcinkiewicz's theorem (`TauCeti.isGaussian_of_charFun_eventuallyEq_cexp_eval`). By Cramér's
decomposition theorem (`ProbabilityTheory.iIndepFun.hasGaussianLaw_finsetSum_iff`) its independent
summands `a i * X i` are normal.

## Main results

* `ProbabilityTheory.iIndepFun.hasGaussianLaw_of_indepFun_sum_mul`: the **Darmois–Skitovich
  theorem**.
* `ProbabilityTheory.iIndepFun.indepFun_sum_mul_iff`: the characterization of the independence of
  the two linear forms.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Thm 5.3.1, p. 65 of the revised version, attributed there to
  G. Darmois (1953) and V. P. Skitovich (1953).
-/

public section

open MeasureTheory

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ}
  {a b : ι → ℝ}

/-- **The Darmois–Skitovich theorem.** Let `X i`, for `i` in a finite type, be independent real
random variables. If the linear forms `∑ a i * X i` and `∑ b i * X i`, with all coefficients
nonzero, are independent, then every `X i` is normal. No moment is assumed, and a point mass counts
as normal. -/
theorem hasGaussianLaw_of_indepFun_sum_mul (hX : iIndepFun X P)
    (hXm : ∀ i, AEMeasurable (X i) P) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : (fun ω ↦ ∑ i, a i * X i ω) ⟂ᵢ[P] fun ω ↦ ∑ i, b i * X i ω) (i : ι) :
    HasGaussianLaw (X i) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨Q, -, hQ⟩ := hX.exists_polynomial_charFun_sum_eventuallyEq_cexp hXm ha hb h i
  set s := Finset.univ.filter fun j ↦ b j / a j = b i / a i
  have hYm : ∀ j ∈ s, AEMeasurable (fun ω ↦ a j * X j ω) P := fun j _ ↦ (hXm j).const_mul (a j)
  have hSm : AEMeasurable (fun ω ↦ ∑ j ∈ s, a j * X j ω) P := Finset.aemeasurable_fun_sum s hYm
  have := (Measure.isProbabilityMeasure_map_iff hSm).2 this
  have := TauCeti.isGaussian_of_charFun_eventuallyEq_cexp_eval hQ
  -- The partial sum over the group of `i` is normal, so its summand `a i * X i` is normal.
  have hS : HasGaussianLaw (∑ j ∈ s, fun ω ↦ a j * X j ω) P := by
    simpa only [Finset.sum_fn] using IsGaussian.hasGaussianLaw hSm
  have hY : iIndepFun (fun j ω ↦ a j * X j ω) P :=
    hX.comp (fun j x ↦ a j * x) fun j ↦ measurable_const_mul (a j)
  have hi := ((hY.restrict s).hasGaussianLaw_finsetSum_iff hYm).1 hS i (by simp [s])
  simpa [inv_mul_cancel_left₀ (ha i)] using hi.fun_smul (a i)⁻¹

/-- **Independent linear forms characterize the normal law.** Let `X i`, for `i` in a finite type,
be independent real random variables. The linear forms `∑ a i * X i` and `∑ b i * X i`, with all
coefficients nonzero, are independent if and only if every `X i` is normal and
`∑ a i * b i * Var[X i] = 0`, which says that the two forms are uncorrelated. -/
theorem indepFun_sum_mul_iff (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    ((fun ω ↦ ∑ i, a i * X i ω) ⟂ᵢ[P] fun ω ↦ ∑ i, b i * X i ω) ↔
      (∀ i, HasGaussianLaw (X i) P) ∧ ∑ i, a i * b i * Var[X i; P] = 0 := by
  have := hX.isProbabilityMeasure
  have hcov (hG : ∀ i, HasGaussianLaw (X i) P) :
      cov[fun ω ↦ ∑ i, a i * X i ω, fun ω ↦ ∑ i, b i * X i ω; P] =
        ∑ i, a i * b i * Var[X i; P] :=
    TauCeti.Probability.covariance_weighted_coordinate_sum_of_covariance_eq_zero a b
      (fun i _ ↦ (hG i).memLp_two) fun i _ j _ hij ↦
        (hX.indepFun hij).covariance_eq_zero (hG i).memLp_two (hG j).memLp_two
  refine ⟨fun h ↦ ?_, fun ⟨hG, h0⟩ ↦ ?_⟩
  · have hG := hX.hasGaussianLaw_of_indepFun_sum_mul hXm ha hb h
    refine ⟨hG, (hcov hG).symm.trans (h.covariance_eq_zero ?_ ?_)⟩ <;>
      exact memLp_finsetSum _ fun i _ ↦ (hG i).memLp_two.const_mul _
  · -- The pair of linear forms is a linear image of the Gaussian vector `(X i)`.
    have hpair := (hX.hasGaussianLaw hG).map_fun
      ((∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).prod
        (∑ i, b i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i))
    exact HasGaussianLaw.indepFun_of_covariance_eq_zero (by simpa using hpair)
      ((hcov hG).trans h0)

end ProbabilityTheory.iIndepFun
