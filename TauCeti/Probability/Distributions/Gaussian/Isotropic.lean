/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.HeatKernel
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Independence.Map

/-!
# Isotropic Gaussian vectors

A Gaussian vector with scalar covariance matrix is obtained by scaling and translating a standard
Gaussian. A nonzero scale allows standardization, and the squared length of a centered
projection divided by the variance has chi-squared law with degrees of freedom equal to the
dimension of the subspace. Projections onto two orthogonal subspaces are independent even
at zero scale. In dimension at least `3` the real-valued reciprocal `(‖x‖ ^ 2)⁻¹`, which takes
the value `0` at the origin, is integrable under `N(θ, v I)`
(`TauCeti.Probability.integrable_inv_norm_sq_multivariateGaussian`).

In terms of the variance `v ≥ 0`, the law `N(m, v I)` is the image of the standard Gaussian law
under `x ↦ m + √v x`
(`TauCeti.Probability.multivariateGaussian_smul_one_eq_map_stdGaussian`), and integrals of
arbitrary functions change variables accordingly
(`TauCeti.Probability.integral_multivariateGaussian_smul_one`). In particular a continuous linear
functional `L` has second moment `v ‖L‖²` under `N(0, v I)`
(`TauCeti.Probability.integral_sq_clm_apply_multivariateGaussian`).

For `v > 0` the law `N(m, v I)` is Lebesgue measure tilted by `x ↦ -‖x - m‖² / (2 v)`
(`TauCeti.Probability.multivariateGaussian_smul_one_eq_tilted`). Consequently, tilting by
`x ↦ f x + ⟪g, x⟫` is tilting the law centred at `m + v g` by `f`
(`TauCeti.Probability.multivariateGaussian_smul_one_tilted_add_inner`): the linear part of a tilt
of an isotropic Gaussian law is absorbed by a translation, as in the Cameron–Martin formula.

On any finite-dimensional real inner product space, tilting an additive Haar measure by
`x ↦ -(κ / 2) ‖x‖²` with `κ > 0` gives the standard Gaussian law dilated by `(√κ)⁻¹`
(`MeasureTheory.Measure.tilted_neg_div_two_mul_norm_sq`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EuclideanSpace

open TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scaling the standard Gaussian by `σ` and translating by `m` gives covariance `σ² I`.
The formula includes `σ = 0`. -/
theorem multivariateGaussian_sq_smul_one_eq_map_stdGaussian
    (m : EuclideanSpace ℝ ι) (σ : ℝ) :
    multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ m + σ • z) := by
  -- Specialize the affine Gaussian transport to the standard Gaussian.
  simpa only [multivariateGaussian_zero_one, smul_zero, add_zero] using
    (map_add_smul_multivariateGaussian 0 1 m σ).symm

end EuclideanSpace

namespace ProbabilityTheory

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Standard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Z : Ω → E}

/-- A real linear functional of a standard Gaussian is centered Gaussian with variance the
squared norm of the functional. In particular a unit functional has law `gaussianReal 0 1`. -/
theorem HasLaw.strongDual_stdGaussian (hZ : HasLaw Z (stdGaussian E) P)
    (L : StrongDual ℝ E) :
    HasLaw (fun ω ↦ L (Z ω)) (gaussianReal 0 ((‖L‖ ^ 2 : ℝ).toNNReal)) P := by
  refine (HasLaw.mk (by fun_prop) ?_).fun_comp hZ
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]

end Standard

section Isotropic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m : EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ ι} {σ : ℝ}

/-- Subtracting the mean and dividing by the nonzero scale of an isotropic Gaussian yields
a standard Gaussian vector. -/
theorem HasLaw.standardize_multivariateGaussian_smul_one
    (hY : HasLaw Y (multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ σ⁻¹ • (Y ω - m)) (stdGaussian (EuclideanSpace ℝ ι)) P := by
  refine (HasLaw.mk (X := fun y : EuclideanSpace ℝ ι ↦ σ⁻¹ • (y - m)) (by fun_prop) ?_).fun_comp hY
  rw [m.multivariateGaussian_sq_smul_one_eq_map_stdGaussian, Measure.map_map (by fun_prop)
    (by fun_prop)]
  have hcomp : (fun y : EuclideanSpace ℝ ι ↦ σ⁻¹ • (y - m)) ∘ (fun z ↦ m + σ • z) =
      id := by
    funext z
    simp [smul_smul, hσ]
  rw [hcomp, Measure.map_id]

/-- The squared norm of any centered projection, divided by the sampling variance, has a
chi-squared law with degrees of freedom equal to the rank of the projection. -/
theorem HasLaw.norm_sq_starProjection_sub_div_multivariateGaussian_smul_one
    (hY : HasLaw Y (multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hσ : σ ≠ 0) (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    HasLaw (fun ω ↦ ‖K.starProjection (Y ω - m)‖ ^ 2 / σ ^ 2)
      (chiSquaredMeasure (Module.finrank ℝ K)) P := by
  have hZ := hY.standardize_multivariateGaussian_smul_one hσ
  refine (hZ.norm_sq_orthogonalProjectionOnto_stdGaussian K).congr ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  simp only [← Submodule.norm_coe, ← Submodule.starProjection_apply, map_smul, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  rw [div_eq_inv_mul]

/-- Orthogonal projections of an isotropic Gaussian are independent, including at zero scale. -/
theorem HasLaw.indepFun_orthogonalProjectionOnto_multivariateGaussian_smul_one
    (hY : HasLaw Y (multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    {K L : Submodule ℝ (EuclideanSpace ℝ ι)} (hKL : K ⟂ L) :
    IndepFun (fun ω ↦ K.orthogonalProjectionOnto (Y ω))
      (fun ω ↦ L.orthogonalProjectionOnto (Y ω)) P := by
  refine (indepFun_map_iff_comp hY.aemeasurable (f := K.orthogonalProjectionOnto)
    (g := L.orthogonalProjectionOnto) (by fun_prop) (by fun_prop)).1 ?_
  rw [hY.map_eq, m.multivariateGaussian_sq_smul_one_eq_map_stdGaussian,
    indepFun_map_iff_comp (by fun_prop) (by fun_prop) (by fun_prop)]
  have h := (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ ι)))
    |>.indepFun_orthogonalProjectionOnto_stdGaussian hKL
  simpa [Function.comp_def, map_add, map_smul] using
    h.comp (φ := fun k ↦ K.orthogonalProjectionOnto m + σ • k)
      (ψ := fun l ↦ L.orthogonalProjectionOnto m + σ • l) (by fun_prop) (by fun_prop)

end Isotropic

end ProbabilityTheory

open Real
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `v ≥ 0`, the law `N(m, v I)` is the image of the standard Gaussian law under
`x ↦ m + √v x`. -/
theorem multivariateGaussian_smul_one_eq_map_stdGaussian {v : ℝ} (hv : 0 ≤ v)
    (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ m + √v • x) := by
  simpa only [Real.sq_sqrt hv] using m.multivariateGaussian_sq_smul_one_eq_map_stdGaussian √v

/-- For `v ≥ 0`, integrals against `N(m, v I)` are integrals against the standard Gaussian law after
the change of variables `x ↦ m + √v x`. The function `h` need not be measurable. -/
theorem integral_multivariateGaussian_smul_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ} (hv : 0 ≤ v) (m : EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → F) :
    ∫ x, h x ∂multivariateGaussian m (v • (1 : Matrix ι ι ℝ)) =
      ∫ x, h (m + √v • x) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [multivariateGaussian_smul_one_eq_map_stdGaussian hv]
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  rcases hv.eq_or_lt with rfl | hv
  · simp
  · exact ((MeasurableEquiv.smul₀ √v (Real.sqrt_ne_zero'.2 hv)).trans
      (MeasurableEquiv.addLeft m)).measurableEmbedding.integral_map h

/-- Under `N(0, v I)`, `v ≥ 0`, a continuous linear functional `L` has second moment `v ‖L‖²`. -/
theorem integral_sq_clm_apply_multivariateGaussian {v : ℝ} (hv : 0 ≤ v)
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    ∫ x, L x ^ 2 ∂multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) = v * ‖L‖ ^ 2 := by
  obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).surjective L
  rw [integral_multivariateGaussian_smul_one hv]
  simp only [zero_add, InnerProductSpace.toDual_apply_apply, real_inner_smul_right, mul_pow,
    Real.sq_sqrt hv, integral_const_mul, LinearIsometryEquiv.norm_map,
    integral_sq_inner_stdGaussian]

/-- In dimension at least `3`, the real-valued reciprocal `(‖x‖ ^ 2)⁻¹`, which takes the value `0`
at the origin, is integrable under `multivariateGaussian θ (v I)` for every real `v`. For `v > 0`
this is the usual integrability of `‖x‖⁻²` under `N(θ, v I)`; for `v ≤ 0` the law is the point
mass at `θ` (the fallback value of `multivariateGaussian` when `v < 0`), and when `θ = 0` the
statement relies on the convention `0⁻¹ = 0`. -/
theorem integrable_inv_norm_sq_multivariateGaussian (hι : 3 ≤ Fintype.card ι) (v : ℝ)
    (θ : EuclideanSpace ℝ ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (‖x‖ ^ 2)⁻¹)
      (multivariateGaussian θ (v • (1 : Matrix ι ι ℝ))) := by
  rcases le_or_gt v 0 with hv | hv
  · rw [← neg_neg v, neg_smul,
      multivariateGaussian_neg_right θ (Matrix.PosSemidef.one.smul (neg_nonneg.mpr hv))]
    exact integrable_dirac (by simp)
  have hv2 : 0 < v / 2 := half_pos hv
  set c : ℝ := (4 * π * (v / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2)
  set φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ heatKernel (v / 2) (x - θ)
  have hφm : AEMeasurable φ volume :=
    ((contDiff_heatKernel (v / 2) (k := 0)).continuous.comp
      (continuous_id.sub continuous_const)).aemeasurable
  have hφnn (x : EuclideanSpace ℝ ι) : 0 ≤ φ x := (heatKernel_pos hv2 _).le
  have hφle (x : EuclideanSpace ℝ ι) : φ x ≤ c := heatKernel_le hv2 _
  have hφi : Integrable φ volume := (integrable_heatKernel hv2).comp_sub_right θ
  have hball : IntegrableOn (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ (-2 : ℝ)) (Metric.ball 0 1) :=
    TauCeti.integrableOn_norm_rpow_ball (by simp; omega)
  rw [multivariateGaussian_smul_one_eq_withDensity_heatKernel hv θ,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hφm (ae_of_all _ hφnn)]
  refine Integrable.mono' (((hball.integrable_indicator measurableSet_ball).const_mul c).add
    hφi) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (hφnn x) (by positivity)), Pi.add_apply]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) 1
  · rw [Set.indicator_of_mem hx, rpow_neg (norm_nonneg _), rpow_two]
    nlinarith [mul_le_mul_of_nonneg_right (hφle x) (inv_nonneg.2 (sq_nonneg ‖x‖)), hφnn x]
  · rw [Set.indicator_of_notMem hx, mul_zero, zero_add]
    have h1 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ (by simpa using hx)
    exact mul_le_of_le_one_right (hφnn x) (inv_le_one_of_one_le₀ h1)

/-- The exponent of the density of `N(m, v I)`: `-⟪x - m, (v I)⁻¹ (x - m)⟫ / 2` is
`-‖x - m‖² / (2 v)`. -/
private lemma neg_inner_smul_one_inv_div_two {v : ℝ} (hv : 0 < v) (m x : EuclideanSpace ℝ ι) :
    -⟪x - m, (v • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m)⟫ / 2 = -‖x - m‖ ^ 2 / (2 * v) := by
  rw [Matrix.inner_toEuclideanLin_smul_one_inv, RCLike.ofReal_real_eq_id, id_eq]
  field_simp

/-- **An isotropic Gaussian law is a Gibbs measure.** For `v > 0`, `N(m, v I)` is Lebesgue measure
tilted by `x ↦ -‖x - m‖² / (2 v)`. -/
theorem multivariateGaussian_smul_one_eq_tilted {v : ℝ} (hv : 0 < v) (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m (v • 1) = volume.tilted fun x ↦ -‖x - m‖ ^ 2 / (2 * v) := by
  simp_rw [multivariateGaussian_eq_tilted (Matrix.PosDef.one.smul hv) m,
    neg_inner_smul_one_inv_div_two hv m]

/-- **Tilting an isotropic Gaussian law by a linear function moves its centre.** For `v > 0`,
tilting `N(a, v I)` by `x ↦ f x + ⟪g, x⟫` is tilting `N(a + v g, v I)` by `f`. No integrability
of `exp ∘ f` is needed: without it both sides are zero. -/
theorem multivariateGaussian_smul_one_tilted_add_inner {v : ℝ} (hv : 0 < v)
    (a g : EuclideanSpace ℝ ι) (f : EuclideanSpace ℝ ι → ℝ) :
    (multivariateGaussian a (v • 1)).tilted (fun x ↦ f x + ⟪g, x⟫) =
      (multivariateGaussian (a + v • g) (v • 1)).tilted f := by
  have hint (m : EuclideanSpace ℝ ι) : Integrable fun x ↦ exp (-‖x - m‖ ^ 2 / (2 * v)) := by
    simpa only [neg_inner_smul_one_inv_div_two hv m] using
      integrable_exp_neg_inner_div_two (Matrix.PosDef.one.smul hv) m
  rw [multivariateGaussian_smul_one_eq_tilted hv, multivariateGaussian_smul_one_eq_tilted hv,
    tilted_tilted (hint a), tilted_tilted (hint _)]
  conv_rhs => rw [← Measure.tilted_add_const _ _ (⟪g, a⟫ + v * ‖g‖ ^ 2 / 2)]
  congr 1
  funext x
  -- The exponents differ by the constant `⟪g, a⟫ + v ‖g‖² / 2`.
  simp only [Pi.add_apply]
  rw [norm_sub_rev x (a + v • g), TauCeti.norm_add_smul_sub_sq a g x v, norm_sub_rev a x,
    inner_sub_right]
  field_simp
  ring

section Translation

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Scaled Cameron–Martin formula.** For `σ ≠ 0`, the law of `ν + σ Z` has density
`exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2))` relative to the law of `σ Z`. -/
theorem map_add_smul_stdGaussian_eq_withDensity (ν : E) {σ : ℝ} (hσ : σ ≠ 0) :
    (stdGaussian E).map (fun z ↦ ν + σ • z) =
      ((stdGaussian E).map (σ • ·)).withDensity fun x ↦
        ENNReal.ofReal (exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2))) := by
  let δ : E := σ⁻¹ • ν
  let f : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2)))
  have hcomp : (fun z : E ↦ ν + σ • z) = (σ • ·) ∘ (· + δ) := by
    funext z
    simp only [Function.comp_apply, δ, smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul, add_comm]
  have hfcomp : (fun z : E ↦ ENNReal.ofReal (exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2))) = f ∘ (σ • ·) := by
    funext z
    simp only [Function.comp_apply, f, δ, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_inv, mul_pow, inv_pow, sq_abs, real_inner_comm z ν]
    congr 2
    field_simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_add_right_stdGaussian_eq_withDensity δ, hfcomp]
  exact Measure.map_withDensity_comp (by fun_prop) (by fun_prop)

/-- **Shifted isotropic Gaussian as an exponential tilt.** For `σ ≠ 0`, the law of `ν + σ Z` is
the law of `σ Z` tilted by `x ↦ ⟪(σ ^ 2)⁻¹ • ν, x⟫`. -/
theorem map_add_smul_stdGaussian_eq_tilted (ν : E) {σ : ℝ} (hσ : σ ≠ 0) :
    (stdGaussian E).map (fun z ↦ ν + σ • z) =
      ((stdGaussian E).map (σ • ·)).tilted fun x ↦ ⟪(σ ^ 2)⁻¹ • ν, x⟫ := by
  have hwd := map_add_smul_stdGaussian_eq_withDensity ν hσ
  have heq : (fun x : E ↦ ENNReal.ofReal (exp (⟪ν, x⟫ / σ ^ 2 - ‖ν‖ ^ 2 / (2 * σ ^ 2)))) =
      fun x : E ↦ ENNReal.ofReal (exp (-(‖ν‖ ^ 2 / (2 * σ ^ 2))) *
        exp ⟪(σ ^ 2)⁻¹ • ν, x⟫) := by
    funext x
    rw [← exp_add, real_inner_smul_left]
    congr 2
    ring
  rw [heq] at hwd
  have : IsProbabilityMeasure (((stdGaussian E).map (σ • ·)).withDensity fun x : E ↦
      ENNReal.ofReal (exp (-(‖ν‖ ^ 2 / (2 * σ ^ 2))) * exp ⟪(σ ^ 2)⁻¹ • ν, x⟫)) := by
    rw [← hwd]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact hwd.trans (Measure.tilted_eq_withDensity_of_isProbabilityMeasure (by fun_prop)).symm

end Translation

end TauCeti.Probability

namespace MeasureTheory.Measure

/-- Tilting any additive Haar measure by `-(κ / 2) ‖x‖²`, `κ > 0`, gives the standard Gaussian law
dilated by `(√κ)⁻¹`: the tilt does not depend on the normalisation of the measure. -/
theorem tilted_neg_div_two_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 < κ) :
    μ.tilted (fun x ↦ -(κ / 2 * ‖x‖ ^ 2)) = (stdGaussian E).map ((√κ)⁻¹ • ·) := by
  have hc : (√κ)⁻¹ ≠ 0 := (inv_pos.2 (sqrt_pos.2 hκ)).ne'
  have hexp (x : E) : -‖x‖ ^ 2 / (2 * (√κ)⁻¹ ^ 2) = -(κ / 2 * ‖x‖ ^ 2) := by
    rw [inv_pow, sq_sqrt hκ.le]
    field_simp
  have h := TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm E hc
  simp_rw [hexp] at h
  have hprob : IsProbabilityMeasure ((stdGaussian E).map ((√κ)⁻¹ • ·)) :=
    (isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [h] at hprob ⊢
  rw [isAddLeftInvariant_eq_smul μ volume, ← coe_nnreal_smul,
    tilted_smul_measure _ _ (ENNReal.coe_ne_zero.2
      (addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne') ENNReal.coe_ne_top]
  exact tilted_eq_withDensity_of_isProbabilityMeasure (by fun_prop)

end MeasureTheory.Measure
