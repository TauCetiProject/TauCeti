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
their probabilities on symmetric convex Borel sets and bounds every finite moment with constant
one, including exponents below one. The circular coefficients have second absolute moment
one. The ambient complex normed space may be incomplete and need not be separable.

The comparison uses the real Gaussian covariance theorem and the normalized real-coordinate
representation in
`TauCeti.Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal`.
Each real functional extends to a complex functional; its circular variance is half the sum
of the squared moduli of the complex evaluations. The real-part hypothesis of
`TauCeti.sum_norm_sq_le_of_forall_sum_re_sq_le` in `GaussianSum.WeakTwo` also supplies the
covariance hypothesis. The normalized `circularRealFamily` represents the same law, and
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

private theorem circularRealFamily_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2)
    (f : StrongDual ℝ E) :
    ∑ i, |f (circularRealFamily x i)| ^ 2 ≤
      ∑ j, |f (circularRealFamily y j)| ^ 2 := by
  simp only [circularRealFamily, ← RCLike.I_to_complex,
    StrongDual.sum_sq_apply_sum_elim_smul (𝕜 := ℂ)]
  exact mul_le_mul_of_nonneg_left (h f.extendRCLike) (sq_nonneg _)

/-- A circular Gaussian sum has the same law as the real Gaussian sum of its normalized
real coefficient family. -/
theorem identDistrib_complexGaussianSum_real [MeasurableSpace E] [BorelSpace E]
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

/-- Domination of all complex scalar covariance forms reverses symmetric convex Borel set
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
  borelize E
  rw [(identDistrib_complexGaussianSum_real y).measure_mem_eq hC,
    (identDistrib_complexGaussianSum_real x).measure_mem_eq hC]
  exact gaussianSum_measure_ge_of_weakTwo_le
    (circularRealFamily x) (circularRealFamily y) (circularRealFamily_weakTwo_le x y h)
    (hC.preimage (gaussianSumCLM _).continuous.measurable) hCc hneg

/-- Covariance domination orders every strict norm tail of finite standard circular
Gaussian sums, including the tail at zero. -/
theorem complexGaussianSum_measure_lt_norm_le_of_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2) (t : ℝ) :
    (Measure.pi fun _ : ι ↦ Probability.properComplexGaussianScalar)
        {z | t < ‖∑ i, z i • x i‖} ≤
      (Measure.pi fun _ : κ ↦ Probability.properComplexGaussianScalar)
        {z | t < ‖∑ j, z j • y j‖} := by
  borelize E
  have hx := (identDistrib_complexGaussianSum_real x).measure_mem_eq
    (s := {v | t < ‖v‖}) (isOpen_lt continuous_const continuous_norm).measurableSet
  have hy := (identDistrib_complexGaussianSum_real y).measure_mem_eq
    (s := {v | t < ‖v‖}) (isOpen_lt continuous_const continuous_norm).measurableSet
  simp only [Set.preimage_ofPred_eq] at hx hy
  rw [hx, hy]
  exact gaussianSum_measure_lt_norm_le_of_weakTwo_le
    (circularRealFamily x) (circularRealFamily y) (circularRealFamily_weakTwo_le x y h) t

/-- Complex scalar covariance domination decreases every finite moment of a circular
Gaussian sum, including moments below one. At exponent zero both sides vanish. -/
theorem eLpNorm_complexGaussianSum_le_of_weakTwo_le (x : ι → E) (y : κ → E)
    (h : ∀ f : StrongDual ℂ E, ∑ i, ‖f (x i)‖ ^ 2 ≤ ∑ j, ‖f (y j)‖ ^ 2)
    {p : ℝ≥0∞} (hptop : p ≠ ∞) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      eLpNorm (fun z : κ → ℂ ↦ ∑ j, z j • y j) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  borelize E
  rw [(identDistrib_complexGaussianSum_real x).eLpNorm_eq p,
    (identDistrib_complexGaussianSum_real y).eLpNorm_eq p]
  exact eLpNorm_gaussianSum_le_of_weakTwo_le
    (circularRealFamily x) (circularRealFamily y) (circularRealFamily_weakTwo_le x y h) hptop

end TauCeti
