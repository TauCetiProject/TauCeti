/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.Pi

/-!
# The residual of a Gaussian vector on one coordinate

Let `X` be a Gaussian vector in `EuclideanSpace ℝ ι` with covariance matrix `S`, which may be
singular. Subtracting from `X` its regression on the coordinate `X k` leaves the residual

`X - (X k / S k k) • S.col k`,

which is `Matrix.gaussianCoordResidual S k` applied to `X`. It is a linear image of `X`, it is
independent of `X k`, and the covariance of its pairings with `y` and `z` is
`y ⬝ᵥ S *ᵥ z - (S *ᵥ y) k * (S *ᵥ z) k / S k k`.

If `S k k = 0` then `X k` is almost surely constant, the convention `0⁻¹ = 0` makes the residual
equal to `X`, and all statements remain true.

## Main definitions

* `Matrix.gaussianCoordResidual`: the residual on the coordinate `k`, as a continuous linear map.

## Main results

* `ProbabilityTheory.HasLaw.indepFun_gaussianCoordResidual`: the residual is independent of the
  coordinate.
* `ProbabilityTheory.iIndepFun.indepFun_pi_gaussianCoordResidual`: for independent Gaussian vectors,
  possibly of different dimensions, the family of residuals is independent of the family of
  coordinates.
* `ProbabilityTheory.HasLaw.covariance_sum_gaussianCoordResidual_mul`: the covariances of the
  pairings of the residual with fixed vectors.

## References

* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The part of a vector `x` that is uncorrelated with its coordinate `k` under the covariance
matrix `S`: the regression `(x k / S k k) • S.col k` of `x` on that coordinate is subtracted. -/
noncomputable def gaussianCoordResidual (S : Matrix ι ι ℝ) (k : ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  .id ℝ _ - (EuclideanSpace.proj k).smulRight ((S k k)⁻¹ • WithLp.toLp 2 (S.col k))

@[simp]
theorem gaussianCoordResidual_apply (S : Matrix ι ι ℝ) (k : ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    gaussianCoordResidual S k x i = x i - x k * ((S k k)⁻¹ * S i k) := by
  simp [gaussianCoordResidual]

/-- Pairing the residual with `y` corrects the pairing of `x` with `y` by a multiple of `x k`. -/
theorem IsSymm.sum_gaussianCoordResidual_mul {S : Matrix ι ι ℝ} (hS : S.IsSymm) (k : ι)
    (x : EuclideanSpace ℝ ι) (y : ι → ℝ) :
    ∑ i, gaussianCoordResidual S k x i * y i =
      ∑ i, x i * y i - x k * ((S k k)⁻¹ * (S *ᵥ y) k) := by
  have h : (S *ᵥ y) k = ∑ i, S i k * y i := by
    rw [← hS.dotProduct_col, dotProduct_comm, dotProduct]
    simp only [Matrix.col_apply]
  simp only [gaussianCoordResidual_apply, sub_mul, Finset.sum_sub_distrib, h, Finset.mul_sum,
    mul_assoc]

/-- Pairing the residual with `y` is pairing the original vector with a corrected `y`. -/
theorem IsSymm.sum_gaussianCoordResidual_mul_eq_inner [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) (k : ι) (x : EuclideanSpace ℝ ι) (y : ι → ℝ) :
    ∑ i, gaussianCoordResidual S k x i * y i =
      ⟪WithLp.toLp 2 (y - Pi.single k ((S k k)⁻¹ * (S *ᵥ y) k)), x⟫ := by
  rw [hS.sum_gaussianCoordResidual_mul]
  simp [PiLp.inner_apply, mul_sub, Finset.sum_sub_distrib]

end Matrix

namespace ProbabilityTheory.HasLaw

open Matrix

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {X : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

/-- The covariance of the pairings of the residual with `y` and `z` is the covariance of the
pairings of `X`, corrected for the coordinate `k`. -/
theorem covariance_sum_gaussianCoordResidual_mul (hX : HasLaw X (multivariateGaussian μ S) P)
    (hS : S.PosSemidef) (k : ι) (y z : ι → ℝ) :
    cov[fun ω ↦ ∑ i, gaussianCoordResidual S k (X ω) i * y i,
        fun ω ↦ ∑ i, gaussianCoordResidual S k (X ω) i * z i; P] =
      y ⬝ᵥ S *ᵥ z - (S *ᵥ y) k * (S *ᵥ z) k / S k k := by
  have hsymm := hS.isHermitian.isSymm
  have hy := hsymm.dotProduct_col y k
  simp_rw [hsymm.sum_gaussianCoordResidual_mul_eq_inner]
  rw [hX.covariance_inner_multivariateGaussian hS, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_sub, dotProduct_comm _ y, hy]
  by_cases hk : S k k = 0
  · simp [hk]
  · field_simp
    ring

/-- **The residual of a Gaussian vector on a coordinate is independent of that coordinate.** If `S`
is not positive semidefinite, then the law is a Dirac mass and `X` is almost surely constant. For
two complementary blocks of coordinates, see
`ProbabilityTheory.HasLaw.indepFun_gaussianResidual`. -/
theorem indepFun_gaussianCoordResidual (hX : HasLaw X (multivariateGaussian μ S) P) (k : ι) :
    IndepFun (fun ω ↦ gaussianCoordResidual S k (X ω)) (fun ω ↦ X ω k) P := by
  have hg := hX.hasGaussianLaw
  have := hg.isProbabilityMeasure
  by_cases hS : S.PosSemidef
  swap
  · rw [multivariateGaussian_of_not_posSemidef _ hS] at hX
    have hXk := (hasLaw_dirac_iff.1 hX).fun_comp fun x ↦ x k
    exact (indepFun_const_right _ (μ k)).congr .rfl hXk.symm
  by_cases hk : S k k = 0
  · -- The coordinate has variance zero, so it is almost surely constant.
    have hη : HasLaw (fun ω ↦ X ω k) (gaussianReal (μ k) (S k k).toNNReal) P :=
      (measurePreserving_eval_multivariateGaussian hS).fun_comp_hasLaw hX
    rw [hk, Real.toNNReal_zero, gaussianReal_zero_var] at hη
    exact (indepFun_const_right _ (μ k)).congr .rfl (hasLaw_dirac_iff.1 hη).symm
  · have h := hg.indepFun_sub_smul_of_covariance (EuclideanSpace.proj k)
      (c := WithLp.toLp 2 (S.col k)) (fun L ↦ ?_) (by simpa using hk)
    · simpa [gaussianCoordResidual] using h
    · obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).surjective L
      have hk (ω : Ω) : EuclideanSpace.proj k (X ω) = ⟪EuclideanSpace.single k (1 : ℝ), X ω⟫ := by
        simp [EuclideanSpace.inner_single_left]
      simp_rw [hk, InnerProductSpace.toDual_apply_apply]
      rw [hX.covariance_inner_multivariateGaussian hS]
      congr 1
      ext i
      simp

/-- Pairings of the residual with two vectors are jointly Gaussian. -/
theorem hasGaussianLaw_sum_gaussianCoordResidual_mul
    (hX : HasLaw X (multivariateGaussian μ S) P) (k : ι) (y z : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ (∑ i, gaussianCoordResidual S k (X ω) i * y i,
      ∑ i, gaussianCoordResidual S k (X ω) i * z i)) P := by
  convert hX.hasGaussianLaw.map_fun (((innerSL ℝ (WithLp.toLp 2 y)).prod
    (innerSL ℝ (WithLp.toLp 2 z))).comp (gaussianCoordResidual S k)) using 2
  simp [PiLp.inner_apply]

/-- The mean of a pairing of the residual is the pairing of the residual of the mean. -/
theorem integral_sum_gaussianCoordResidual_mul (hX : HasLaw X (multivariateGaussian μ S) P) (k : ι)
    (y : ι → ℝ) :
    ∫ ω, ∑ i, gaussianCoordResidual S k (X ω) i * y i ∂P =
      ∑ i, gaussianCoordResidual S k μ i * y i := by
  have hL (x : EuclideanSpace ℝ ι) : ∑ i, gaussianCoordResidual S k x i * y i =
      ((innerSL ℝ (WithLp.toLp 2 y)).comp (gaussianCoordResidual S k)) x := by
    simp [PiLp.inner_apply]
  simp_rw [hL]
  rw [ContinuousLinearMap.integral_comp_comm _ hX.hasGaussianLaw.integrable, hX.integral_eq,
    integral_id_multivariateGaussian]

end ProbabilityTheory.HasLaw

namespace ProbabilityTheory

open Matrix

/-- **The residuals of independent Gaussian vectors are jointly independent of the coordinates.**
Let `X i` be independent Gaussian vectors, possibly of different dimensions, and choose a coordinate
`k i` of each. Then the family of the residuals of the `X i` on these coordinates is independent of
the family of the coordinates. -/
theorem iIndepFun.indepFun_pi_gaussianCoordResidual {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ι : κ → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {X : ∀ i, Ω → EuclideanSpace ℝ (ι i)} (hind : iIndepFun X P)
    {μ : ∀ i, EuclideanSpace ℝ (ι i)} {S : ∀ i, Matrix (ι i) (ι i) ℝ}
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian (μ i) (S i)) P) (k : ∀ i, ι i) :
    IndepFun (fun ω i ↦ gaussianCoordResidual (S i) (k i) (X i ω)) (fun ω i ↦ X i ω (k i)) P := by
  classical
  -- the residual of `X i` is placed in a space that does not depend on `i`
  let L (i : κ) (x : EuclideanSpace ℝ (ι i)) : ∀ i, EuclideanSpace ℝ (ι i) :=
    Function.update 0 i (gaussianCoordResidual (S i) (k i) x)
  have hs (i : κ) : Measurable fun x : EuclideanSpace ℝ (ι i) ↦
      (Function.update 0 i x : ∀ i, EuclideanSpace ℝ (ι i)) := measurable_update _
  have hL (i : κ) : Measurable (L i) := (hs i).comp (gaussianCoordResidual (S i) (k i)).measurable
  have h := iIndepFun.indepFun_pi_of_indepFun (P := P) (X := fun i ω ↦ L i (X i ω))
    (Y := fun i ω ↦ X i ω (k i)) (fun i ↦ (hL i).comp_aemeasurable (hX i).aemeasurable)
    (fun i ↦ (by fun_prop : Measurable fun x : EuclideanSpace ℝ (ι i) ↦ x (k i)).comp_aemeasurable
      (hX i).aemeasurable)
    (hind.comp (fun i x ↦ (L i x, x (k i))) fun i ↦ (hL i).prodMk (by fun_prop))
    fun i ↦ ((hX i).indepFun_gaussianCoordResidual (k i)).comp (hs i) measurable_id
  simpa [Function.comp_def, L] using h.comp
    (φ := fun (z : κ → ∀ i, EuclideanSpace ℝ (ι i)) i ↦ z i i) (by fun_prop) measurable_id

end ProbabilityTheory
