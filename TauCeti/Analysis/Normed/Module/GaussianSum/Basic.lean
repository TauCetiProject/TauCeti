/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.RandomSums.Norm

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Second moments of finite Gaussian sums

The Gaussian second moment of a finite family in a real normed space is the square root
of the expected squared norm of its sum with independent standard Gaussian coefficients.
The coefficient space is the native Euclidean space with its standard Gaussian measure.
In particular the definition works for empty families and does not require completeness
of the target space. With independent real standard Gaussian coefficients on the product space,
the random norm `(gaussianReal 0 1).lawNorm s` is the `s`-norm of the Gaussian sum
(`MeasureTheory.Measure.lawNorm_gaussianReal`), and the random `L²` norm is the Gaussian second
moment (`MeasureTheory.Measure.lawNorm_gaussianReal_two`).

We also record the basic structural properties of Gaussian sums: absolute homogeneity,
subadditivity (the `L²` triangle inequality), comparison along bounded additive maps, and the
exact value on constant and single-element families.

## References

* G. Pisier, *Factorization of Linear Operators and Geometry of Banach Spaces*,
  §3, pp. 33–37.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

variable {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The continuous linear map `EuclideanSpace ℝ ι →L[ℝ] Y` sending the standard orthonormal basis
vector `eᵢ` to `y i`, i.e., `g ↦ ∑ i, g i • y i`. -/
def gaussianSumCLM (y : ι → Y) : EuclideanSpace ℝ ι →L[ℝ] Y :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.constrL y

/-- Applying `gaussianSumCLM y` to a coordinate vector `g` gives `∑ i, g i • y i`. -/
@[simp]
theorem gaussianSumCLM_apply (y : ι → Y) (g : EuclideanSpace ℝ ι) :
    gaussianSumCLM y g = ∑ i, g i • y i :=
  EuclideanSpace.basisFun_toBasis_constrL_apply y g

/-- `gaussianSumCLM y` maps the `i`-th standard orthonormal basis vector to `y i`. -/
theorem gaussianSumCLM_basisFun (y : ι → Y) (i : ι) :
    gaussianSumCLM y (EuclideanSpace.basisFun ι ℝ i) = y i := by
  rw [gaussianSumCLM, ← (EuclideanSpace.basisFun ι ℝ).coe_toBasis]
  exact Module.Basis.constrL_basis (EuclideanSpace.basisFun ι ℝ).toBasis y i

/-- A finite Gaussian sum has every finite moment, even in an incomplete target. -/
theorem memLp_gaussianSum (x : ι → Y) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ ι ↦ ∑ i, g i • x i) p
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa only [Function.comp_def, id_eq, gaussianSumCLM_apply] using
    (gaussianSumCLM x).comp_memLp' (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) p hp)

/-- The squared norm of a finite Gaussian sum is integrable. -/
theorem integrable_norm_sq_gaussianSum (x : ι → Y) :
    Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖∑ i, g i • x i‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  (memLp_gaussianSum x 2 (by simp)).integrable_norm_pow (by norm_num)

/-- The Gaussian second moment of a finite family, with independent real standard Gaussian
coefficients. -/
def gaussianSecondMoment (x : ι → Y) : ℝ :=
  √(∫ g : EuclideanSpace ℝ ι, ‖∑ i, g i • x i‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι))

/-- The defining integral of the Gaussian second moment. -/
theorem gaussianSecondMoment_def (x : ι → Y) :
    gaussianSecondMoment x =
      √(∫ g : EuclideanSpace ℝ ι, ‖∑ i, g i • x i‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι)) :=
  (rfl)

/-- The random norm with independent real standard Gaussian coefficients is the norm of the
Gaussian sum under the standard Gaussian law on Euclidean space, at every moment. -/
theorem _root_.MeasureTheory.Measure.lawNorm_gaussianReal (s : ℝ≥0∞) (x : ι → Y) :
    (gaussianReal 0 1).lawNorm s x =
      eLpNorm (gaussianSumCLM x) s (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (stdGaussian _) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  rw [← eLpNorm_comp_measurePreserving (gaussianSumCLM x).continuous.aestronglyMeasurable hmp,
    Measure.lawNorm_def]
  simp only [Function.comp_def, gaussianSumCLM_apply]

/-- The random `L²` norm with independent real standard Gaussian coefficients is the Gaussian
second moment. -/
theorem _root_.MeasureTheory.Measure.lawNorm_gaussianReal_two (x : ι → Y) :
    (gaussianReal 0 1).lawNorm 2 x = ENNReal.ofReal (gaussianSecondMoment x) := by
  have hm := memLp_gaussianSum x 2 (by simp)
  rw [gaussianSecondMoment_def, ← lpNorm_two_eq_sqrt_integral_norm_sq hm.aestronglyMeasurable,
    ofReal_lpNorm hm, Measure.lawNorm_gaussianReal, funext (gaussianSumCLM_apply x)]

/-- Gaussian second moments are nonnegative. -/
theorem gaussianSecondMoment_nonneg (x : ι → Y) : 0 ≤ gaussianSecondMoment x :=
  Real.sqrt_nonneg _

/-- Squaring the Gaussian second moment recovers the expected squared norm. -/
theorem gaussianSecondMoment_sq (x : ι → Y) :
    gaussianSecondMoment x ^ 2 =
      ∫ g : EuclideanSpace ℝ ι, ‖∑ i, g i • x i‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ ι) :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Multiplying a family by a real scalar multiplies its Gaussian second moment by the
absolute value of that scalar. -/
theorem gaussianSecondMoment_smul (x : ι → Y) (c : ℝ) :
    gaussianSecondMoment (fun i ↦ c • x i) = |c| * gaussianSecondMoment x := by
  have hs (g : EuclideanSpace ℝ ι) :
      (∑ i, g i • (c • x i)) = c • ∑ i, g i • x i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  apply (sq_eq_sq₀ (gaussianSecondMoment_nonneg _)
    (mul_nonneg (abs_nonneg _) (gaussianSecondMoment_nonneg _))).1
  rw [mul_pow, gaussianSecondMoment_sq, gaussianSecondMoment_sq]
  simp_rw [hs, norm_smul, mul_pow]
  rw [integral_const_mul, Real.norm_eq_abs]

@[simp]
theorem gaussianSecondMoment_zero : gaussianSecondMoment (0 : ι → Y) = 0 := by
  simp [gaussianSecondMoment]

/-- An empty Gaussian sum has second moment zero. -/
@[simp]
theorem gaussianSecondMoment_of_isEmpty [IsEmpty ι] (x : ι → Y) :
    gaussianSecondMoment x = 0 := by
  simp [gaussianSecondMoment]

/-- The Gaussian second moment satisfies the triangle inequality. -/
theorem gaussianSecondMoment_add_le (x y : ι → Y) :
    gaussianSecondMoment (x + y) ≤ gaussianSecondMoment x + gaussianSecondMoment y := by
  have hxy (g : EuclideanSpace ℝ ι) : ∑ i, g i • (x + y) i =
      ((fun g : EuclideanSpace ℝ ι ↦ ∑ i, g i • x i) +
        (fun g : EuclideanSpace ℝ ι ↦ ∑ i, g i • y i)) g := by
    simp [smul_add, Finset.sum_add_distrib]
  simp only [gaussianSecondMoment_def, hxy]
  exact (memLp_gaussianSum x 2 (by simp)).sqrt_integral_norm_add_sq_le
    (memLp_gaussianSum y 2 (by simp))

/-- A bounded additive map `f` with `‖f y‖ ≤ M * ‖y‖` multiplies Gaussian second moments by at most
`M`. -/
theorem gaussianSecondMoment_map_le {F 𝓕 : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FunLike 𝓕 Y F] [AddMonoidHomClass 𝓕 Y F] (f : 𝓕) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M * ‖y‖)
    (x : ι → Y) :
    gaussianSecondMoment (fun i ↦ f (x i)) ≤ M * gaussianSecondMoment x := by
  rcases subsingleton_or_nontrivial Y with hY | hY
  · have hx : x = 0 := Subsingleton.elim _ _
    have hfx : (fun i ↦ f (x i)) = (0 : ι → F) := by ext i; simp [hx]
    rw [hfx, hx, gaussianSecondMoment_zero, gaussianSecondMoment_zero, mul_zero]
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  have hM0 : 0 ≤ M := by
    have h0 := (norm_nonneg (f y₀)).trans (hM y₀)
    exact nonneg_of_mul_nonneg_left h0 (norm_pos_iff.2 hy₀)
  have hf_cont : Continuous f := AddMonoidHomClass.continuous_of_bound f M hM
  rw [gaussianSecondMoment_def, Real.sqrt_le_iff]
  refine ⟨mul_nonneg hM0 (gaussianSecondMoment_nonneg x), ?_⟩
  rw [mul_pow, gaussianSecondMoment_sq, ← integral_const_mul]
  refine integral_mono (integrable_norm_sq_gaussianSum _)
    ((integrable_norm_sq_gaussianSum x).const_mul _) fun g ↦ ?_
  have hsum : ∑ i, g i • f (x i) = f (∑ i, g i • x i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_real_smul f hf_cont (g i) (x i)).symm
  rw [hsum, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2

/-- The Gaussian second moment of `card ι` copies of a vector `y` is `√(card ι) * ‖y‖`. -/
theorem gaussianSecondMoment_const (y : Y) :
    gaussianSecondMoment (fun _ : ι ↦ y) = √(Fintype.card ι) * ‖y‖ := by
  have hs (g : EuclideanSpace ℝ ι) :
      ∑ i, g i • y = ⟪WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ)), g⟫ • y := by
    rw [← Finset.sum_smul]
    congr 1
    simp [PiLp.inner_apply, mul_comm]
  rw [gaussianSecondMoment_def]
  have hint : ∫ g : EuclideanSpace ℝ ι, ‖∑ i, g i • y‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (Fintype.card ι : ℝ) * ‖y‖ ^ 2 := by
    simp_rw [hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_mul_const, TauCeti.Probability.integral_sq_inner_stdGaussian]
    simp [PiLp.norm_sq_eq_of_L2]
  rw [hint, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- A one-element family has Gaussian second moment equal to the norm of its sole vector. -/
@[simp]
theorem gaussianSecondMoment_unique [Unique ι] (x : ι → Y) :
    gaussianSecondMoment x = ‖x default‖ := by
  have hx : x = fun _ ↦ x default := funext fun i ↦ congrArg x (Unique.eq_default i)
  rw [hx, gaussianSecondMoment_const]
  simp

end TauCeti
