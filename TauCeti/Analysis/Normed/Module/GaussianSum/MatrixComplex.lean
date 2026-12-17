/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Covariance
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Matrix bounds for circular Gaussian sums

Applying a rectangular complex matrix to the coefficients of a finite circular Gaussian
sum increases every finite moment by at most its Euclidean operator norm. This includes
moments below one, singular matrices, empty coefficient families and incomplete complex
normed targets. The circular scalar law has second absolute moment one.

The estimate uses the normalized real-coordinate realization of the circular Gaussian law
in `TauCeti.Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal`
and `TauCeti.eLpNorm_gaussianSum_le_of_weakTwo_le`. In split real coordinates, the matrix bound
is exactly the Euclidean operator-norm inequality tested on complex-linear functionals.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 14–16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace Matrix

open TauCeti

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem matrix_complex_split_weakTwo_le (A : Matrix ι κ ℂ) (y : κ → E)
    (f : StrongDual ℝ E) :
    ∑ k, |f (Sum.elim (fun i ↦ ∑ j, A i j • y j)
      (fun i ↦ Complex.I • ∑ j, A i j • y j) k)| ^ 2 ≤
    ∑ k, |f (Sum.elim (fun j ↦ ‖A‖ • y j)
      (fun j ↦ Complex.I • (‖A‖ • y j)) k)| ^ 2 := by
  classical
  let g : StrongDual ℂ E := f.extendRCLike
  have hnorm (v : E) : ‖g v‖ ^ 2 = |f v| ^ 2 + |f (Complex.I • v)| ^ 2 := by
    rw [RCLike.norm_sq_eq_def, StrongDual.re_extendRCLike_apply,
      StrongDual.im_extendRCLike_apply]
    simp [pow_two]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (A.l2_opNorm_mulVec (fun j ↦ g (y j))) 2
  simp only [EuclideanSpace.norm_sq_eq, mul_pow] at h
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    ← Finset.sum_add_distrib, ← hnorm]
  simpa only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
    ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum] using h

/-- A rectangular complex matrix increases every finite moment of a standard circular
Gaussian sum by at most its Euclidean operator norm. No moment, completeness or separability
assumption on the complex normed target is required; exponent zero is also allowed. -/
theorem eLpNorm_complexGaussianSum_le (A : Matrix ι κ ℂ) (y : κ → E)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • ∑ j, A i j • y j) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      ‖A‖ₑ * eLpNorm (fun z : κ → ℂ ↦ ∑ j, z j • y j) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  classical
  borelize E
  let x : ι → E := fun i ↦ ∑ j, A i j • y j
  let b : κ → E := fun j ↦ ‖A‖ • y j
  have h := eLpNorm_gaussianSum_le_of_weakTwo_le
    (Sum.elim x (fun i ↦ Complex.I • x i))
    (Sum.elim b (fun j ↦ Complex.I • b j)) (matrix_complex_split_weakTwo_le A y) hp
  have hb : (fun z : κ → ℂ ↦ ∑ j, z j • b j) =
      ‖A‖ • (fun z : κ → ℂ ↦ ∑ j, z j • y j) := by
    ext z
    simp only [b, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
  calc
    _ = eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := rfl
    _ ≤ eLpNorm (fun z : κ → ℂ ↦ ∑ j, z j • b j) p
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
      rw [← Probability.properComplexGaussianMeasure_zero_one_eq_pi (ι := ι),
        ← Probability.properComplexGaussianMeasure_zero_one_eq_pi (ι := κ),
        Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal,
        Probability.properComplexGaussianMeasure_zero_one_eq_map_pi_gaussianReal,
        eLpNorm_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (by fun_prop),
        eLpNorm_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (by fun_prop)]
      have hs := mul_le_mul' (le_refl ‖(Real.sqrt 2)⁻¹‖ₑ) h
      rw [← eLpNorm_const_smul, ← eLpNorm_const_smul,
        ← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
        eLpNorm_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (by fun_prop),
        eLpNorm_map_measure (Continuous.aestronglyMeasurable (by fun_prop)) (by fun_prop)] at hs
      convert hs using 1 <;> congr 1 <;> ext t <;>
        simp only [Function.comp_apply, Pi.smul_apply, gaussianSumCLM_apply,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.smul_sum,
          smul_add, Finset.sum_add_distrib, RCLike.real_smul_eq_coe_smul (K := ℂ),
          smul_eq_mul, smul_smul, add_smul, mul_add] <;>
        congr 1
    _ = _ := by rw [hb, eLpNorm_const_smul]; simp

end Matrix
