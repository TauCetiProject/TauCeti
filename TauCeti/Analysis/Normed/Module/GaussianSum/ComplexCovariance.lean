/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Covariance
public import TauCeti.Analysis.Normed.Module.GaussianSum.WeakTwo
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Analysis.Normed.Module.GaussianSum.Distribution
import TauCeti.MeasureTheory.Function.LpSeminorm.TailComparison

/-!
# Covariance domination of circular Gaussian sums

Domination of the scalar covariance forms of two finite circular Gaussian sums orders their
norm tails and bounds every moment with constant one, including exponents below one. The
circular coefficients have second absolute moment one. The ambient complex normed space may be
incomplete and need not be separable.

The tail comparison is the case of centered balls in
`MeasureTheory.Measure.IsStandardGaussianLaw.measure_preimage_sum_smul_le_of_forall_dual`, which
compares the probabilities of all symmetric convex Borel sets over either scalar field. The
real-part hypothesis of `TauCeti.sum_norm_sq_le_of_forall_sum_re_sq_le` in `GaussianSum.WeakTwo`
also supplies the covariance hypothesis.

The normalized `circularRealFamily` represents a circular Gaussian sum as a real one, by
`MeasureTheory.Measure.IsStandardGaussianLaw.identDistrib_sum_smul_gaussianSumCLM`, and
`weakLpNorm_circularRealFamily_sq` computes its weak quadratic norm.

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

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real coefficient family representing a standard circular Gaussian sum: each vector
and its imaginary rotation are scaled by `1 / √2`. -/
def circularRealFamily (x : ι → E) : ι ⊕ ι → E :=
  Sum.elim (fun i ↦ (Real.sqrt 2)⁻¹ • x i)
    (fun i ↦ (Real.sqrt 2)⁻¹ • (Complex.I • x i))

omit [Fintype ι] in
@[simp]
theorem circularRealFamily_apply_inl (x : ι → E) (i : ι) :
    circularRealFamily x (.inl i) = (Real.sqrt 2)⁻¹ • x i := (rfl)

omit [Fintype ι] in
@[simp]
theorem circularRealFamily_apply_inr (x : ι → E) (i : ι) :
    circularRealFamily x (.inr i) = (Real.sqrt 2)⁻¹ • (Complex.I • x i) := (rfl)

/-- The squared real weak `L²` norm of the circular real coefficient family is half the
squared complex weak `L²` norm of the original family. -/
theorem weakLpNorm_circularRealFamily_sq (x : ι → E) :
    weakLpNorm (𝕜 := ℝ) 2 (circularRealFamily x) ^ 2 =
      weakLpNorm (𝕜 := ℂ) 2 x ^ 2 / 2 := by
  have heval (f : StrongDual ℝ E) :
      ‖WithLp.toLp 2 (fun i ↦ f (circularRealFamily x i))‖ ^ 2 =
        ‖WithLp.toLp 2 (fun i ↦ (f.extendRCLike : StrongDual ℂ E) (x i))‖ ^ 2 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, circularRealFamily, ← RCLike.I_to_complex,
      StrongDual.sum_sq_apply_sum_elim_smul (𝕜 := ℂ), inv_pow, Real.sq_sqrt zero_le_two]
    ring
  apply le_antisymm
  · obtain ⟨f, hf, heq⟩ := exists_norm_le_one_norm_eval_eq_weakLpNorm
      (𝕜 := ℝ) 2 (circularRealFamily x)
    have hb := (norm_eval_le_weakLpNorm 2 x (f.extendRCLike : StrongDual ℂ E)).trans
      (mul_le_of_le_one_right (by positivity) (by simpa using hf))
    rw [← heq, heval]
    gcongr
  · obtain ⟨g, hg, heq⟩ := exists_norm_le_one_norm_eval_eq_weakLpNorm (𝕜 := ℂ) 2 x
    obtain ⟨f, rfl⟩ := (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := E)).surjective g
    simp only [StrongDual.extendRCLikeₗᵢ_apply] at hg heq
    have hb := (norm_eval_le_weakLpNorm 2 (circularRealFamily x) f).trans
      (mul_le_of_le_one_right (by positivity) (by simpa using hg))
    rw [← heq, ← heval]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end Seminormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A circular Gaussian sum has the same law as the real Gaussian sum of its normalized
real coefficient family. -/
theorem identDistrib_complexGaussianSum_real [MeasurableSpace E] [BorelSpace E]
    (x : ι → E) :
    IdentDistrib (fun z : ι → ℂ ↦ ∑ i, z i • x i)
      (gaussianSumCLM (circularRealFamily x))
      (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) := by
  simpa only [circularRealFamily, RCLike.I_to_complex, Complex.norm_I, one_add_one_eq_two] using
    Measure.isStandardGaussianLaw_properComplexGaussianScalar.identDistrib_sum_smul_gaussianSumCLM x

/-- Covariance domination orders every strict norm tail of finite standard circular
Gaussian sums, including the tail at zero. -/
theorem complexGaussianSum_measure_lt_norm_le_of_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2) (t : ℝ) :
    (Measure.pi fun _ : ι ↦ Probability.properComplexGaussianScalar)
        {z | t < ‖∑ i, z i • x i‖} ≤
      (Measure.pi fun _ : κ ↦ Probability.properComplexGaussianScalar)
        {z | t < ‖∑ j, z j • y j‖} := by
  borelize E
  have hx : MeasurableSet ((fun z : ι → ℂ ↦ ∑ i, z i • x i) ⁻¹' Metric.closedBall 0 t) :=
    (Metric.isClosed_closedBall.preimage (by fun_prop)).measurableSet
  have hy : MeasurableSet ((fun z : κ → ℂ ↦ ∑ j, z j • y j) ⁻¹' Metric.closedBall 0 t) :=
    (Metric.isClosed_closedBall.preimage (by fun_prop)).measurableSet
  have hg := Measure.isStandardGaussianLaw_properComplexGaussianScalar
  have hcomp := tsub_le_tsub_left (hg.measure_preimage_sum_smul_le_of_forall_dual x y h
    Metric.isClosed_closedBall.measurableSet (convex_closedBall (0 : E) t)
    (fun v hv ↦ by simpa using hv)) (1 : ℝ≥0∞)
  rw [← prob_compl_eq_one_sub hx, ← prob_compl_eq_one_sub hy] at hcomp
  simpa only [Set.preimage, Set.compl_ofPred, Metric.mem_closedBall, dist_zero_right,
    not_le] using hcomp

/-- Complex scalar covariance domination decreases every moment of a circular Gaussian sum,
including moments below one and the essential supremum. At exponent zero both sides vanish. -/
theorem eLpNorm_complexGaussianSum_le_of_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2)
    (p : ℝ≥0∞) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      eLpNorm (fun z : κ → ℂ ↦ ∑ j, z j • y j) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  simpa using eLpNorm_le_rpow_inv_mul_of_measure_lt_le (C := 1)
    (by fun_prop : Continuous fun z : ι → ℂ ↦ ∑ i, z i • x i).aestronglyMeasurable
    (by fun_prop : Continuous fun z : κ → ℂ ↦ ∑ j, z j • y j).aestronglyMeasurable
    (fun t _ ↦ by simpa using complexGaussianSum_measure_lt_norm_le_of_weakTwo_le x y h t) p

end TauCeti
