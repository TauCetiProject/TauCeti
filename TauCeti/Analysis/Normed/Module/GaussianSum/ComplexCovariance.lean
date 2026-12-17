/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Covariance
public import TauCeti.Analysis.Normed.Module.GaussianSum.WeakTwo
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product

/-!
# Covariance domination of circular Gaussian sums

Domination of the scalar covariance forms of two finite circular Gaussian sums reverses
their probabilities on symmetric convex sets and bounds every finite moment with constant
one, including exponents below one. The circular coefficients have second absolute moment
one. The ambient complex normed space may be incomplete and need not be separable.

The comparison uses the real Gaussian covariance theorem and the normalized real-coordinate
representation in
`TauCeti.Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal`.
Each real functional extends to a complex functional; its circular variance is half the sum
of the squared moduli of the complex evaluations. Testing real parts also suffices.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 14–16.
* T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
  and some probability inequalities*, Proc. Amer. Math. Soc. **6** (1955), 170–176.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private def circularRealFamily (x : ι → E) : ι ⊕ ι → E :=
  Sum.elim (fun i ↦ (Real.sqrt 2)⁻¹ • x i)
    (fun i ↦ (Real.sqrt 2)⁻¹ • (Complex.I • x i))

private theorem circularRealFamily_covariance (x : ι → E) (f : StrongDual ℝ E) :
    ∑ k, |f (circularRealFamily x k)| ^ 2 =
      (Real.sqrt 2)⁻¹ ^ 2 * ∑ i, ‖(f.extendRCLike : StrongDual ℂ E) (x i)‖ ^ 2 := by
  have hnorm (v : E) : ‖(f.extendRCLike : StrongDual ℂ E) v‖ ^ 2 =
      |f v| ^ 2 + |f (Complex.I • v)| ^ 2 := by
    rw [RCLike.norm_sq_eq_def, f.re_extendRCLike_apply, f.im_extendRCLike_apply]
    simp [pow_two]
  simp only [circularRealFamily, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    map_smul, smul_eq_mul, mul_pow, hnorm, Finset.sum_add_distrib,
    Finset.mul_sum, mul_add, sq_abs]

private theorem identDistrib_complexGaussianSum_real [MeasurableSpace E] [BorelSpace E]
    (x : ι → E) :
    IdentDistrib (fun z : ι → ℂ ↦ ∑ i, z i • x i)
      (gaussianSumCLM (circularRealFamily x))
      (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) := by
  classical
  have hm : Continuous (fun z : ι → ℂ ↦ ∑ i, z i • x i) := by fun_prop
  refine ⟨hm.measurable.aemeasurable,
    (gaussianSumCLM _).continuous.measurable.aemeasurable, ?_⟩
  rw [← Probability.properComplexGaussianMeasure_zero_one_eq_pi,
    Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal,
    ← map_pi_eq_stdGaussian]
  rw [Measure.map_map hm.measurable (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext g
  simp only [Function.comp_apply, gaussianSumCLM_apply, circularRealFamily,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, smul_smul,
    mul_add, add_smul, Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> module

/-- Domination of all complex scalar covariance forms reverses symmetric convex set
probabilities for finite standard circular Gaussian sums. Convexity is over the real field;
the set need not be invariant under all complex phases. -/
theorem complexGaussianSum_measure_ge_of_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2)
    {C : Set E} (hC : MeasurableSet[borel E] C) (hCc : Convex ℝ C)
    (hneg : ∀ z ∈ C, -z ∈ C) :
    (Measure.pi fun _ : κ ↦ Probability.properComplexGaussianScalar)
        ((fun z : κ → ℂ ↦ ∑ j, z j • y j) ⁻¹' C) ≤
      (Measure.pi fun _ : ι ↦ Probability.properComplexGaussianScalar)
        ((fun z : ι → ℂ ↦ ∑ i, z i • x i) ⁻¹' C) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hr (f : StrongDual ℝ E) :
      ∑ i, |f (circularRealFamily x i)| ^ 2 ≤
        ∑ j, |f (circularRealFamily y j)| ^ 2 := by
    rw [circularRealFamily_covariance, circularRealFamily_covariance]
    exact mul_le_mul_of_nonneg_left (h f.extendRCLike) (sq_nonneg _)
  rw [(identDistrib_complexGaussianSum_real y).measure_mem_eq hC,
    (identDistrib_complexGaussianSum_real x).measure_mem_eq hC]
  exact gaussianSum_measure_ge_of_weakTwo_le
    (circularRealFamily x) (circularRealFamily y) hr
    (hC.preimage (gaussianSumCLM _).continuous.measurable) hCc hneg

/-- Covariance domination orders every strict norm tail of finite standard circular
Gaussian sums, including the tail at zero. -/
theorem complexGaussianSum_measure_lt_norm_le_of_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2) (t : ℝ) :
    (Measure.pi fun _ : ι ↦ Probability.properComplexGaussianScalar)
        {z | t < ‖∑ i, z i • x i‖} ≤
      (Measure.pi fun _ : κ ↦ Probability.properComplexGaussianScalar)
        {z | t < ‖∑ j, z j • y j‖} := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hc := complexGaussianSum_measure_ge_of_weakTwo_le x y h
    (C := Metric.closedBall 0 t) Metric.isClosed_closedBall.measurableSet
    (convex_closedBall (0 : E) t)
    (fun z hz ↦ by simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hz)
  have hx : MeasurableSet ((fun z : ι → ℂ ↦ ∑ i, z i • x i) ⁻¹' Metric.closedBall 0 t) :=
    (Metric.isClosed_closedBall.preimage (by fun_prop)).measurableSet
  have hy : MeasurableSet ((fun z : κ → ℂ ↦ ∑ j, z j • y j) ⁻¹' Metric.closedBall 0 t) :=
    (Metric.isClosed_closedBall.preimage (by fun_prop)).measurableSet
  have hcomp := tsub_le_tsub_left hc (1 : ℝ≥0∞)
  rw [← prob_compl_eq_one_sub hx, ← prob_compl_eq_one_sub hy] at hcomp
  simpa only [Set.preimage, Set.compl_ofPred, Metric.mem_closedBall,
    dist_zero_right, not_le] using hcomp

/-- Complex scalar covariance domination decreases every finite moment of a circular
Gaussian sum, including moments below one. At exponent zero both sides vanish. -/
theorem eLpNorm_complexGaussianSum_le_of_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2)
    {p : ℝ≥0∞} (hptop : p ≠ ∞) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      eLpNorm (fun z : κ → ℂ ↦ ∑ j, z j • y j) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [(identDistrib_complexGaussianSum_real x).eLpNorm_eq p,
    (identDistrib_complexGaussianSum_real y).eLpNorm_eq p]
  apply eLpNorm_gaussianSum_le_of_weakTwo_le _ _ _ hptop
  intro f
  rw [circularRealFamily_covariance, circularRealFamily_covariance]
  exact mul_le_mul_of_nonneg_left (h f.extendRCLike) (sq_nonneg _)

end TauCeti
