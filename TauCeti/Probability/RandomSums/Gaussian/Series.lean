/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Series
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Limit
import TauCeti.Probability.RandomSums.CoefficientLaw.Gaussian

/-!
# Laws and scalar moments of Gaussian series

A limit in probability of a series of fixed vectors multiplied by independent Gaussian
coefficients has a Gaussian law. The coefficients may have different means and variances.
We test the limit against real linear functionals, so neither completeness nor separability
of the target is needed.

For standard real or circular coefficients the real parts of the scalar projections are
centred. The second absolute moment of each projection is the sum of the squared moduli of
the projected vectors and equals `1 + ‖I‖` times the second moment of its real part.
-/

public section

open MeasureTheory Filter Topology
open TauCeti.Probability (partialSum partialSum_eq_sum_fin_val)
open scoped NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  {μ : Measure Ω} {ν : Measure 𝕜} {a : ℕ → Ω → 𝕜} {x : ℕ → E} {S : Ω → E}

/-- A series with independent Gaussian coefficients converging in probability has a Gaussian
limit on the underlying real space. The coefficients need not be identically distributed. -/
theorem hasGaussianLaw_of_tendstoInMeasure_partialSum_smul [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hi : iIndepFun a μ) (ha : ∀ i, HasGaussianLaw (a i) μ)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) :
    HasGaussianLaw S μ := by
  have hm := (hc.aestronglyMeasurable_of_partialSum_smul fun i ↦ (ha i).aemeasurable).aemeasurable
  refine ⟨hm, isGaussian_of_isGaussian_map fun φ ↦ ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable φ.continuous.measurable.aemeasurable hm]
  -- The continuous additive map into ℝ is real-linear even if E is not Hausdorff.
  let L (i : ℕ) : 𝕜 →L[ℝ] ℝ :=
    (φ.toLinearMap.toAddMonoidHom.comp ((smulAddHom 𝕜 E).flip (x i))).toRealLinearMap
      (φ.continuous.comp (continuous_id.smul continuous_const))
  have hind := hi.comp (fun i ↦ L i) fun i ↦ (L i).continuous.measurable
  have hsum (n : ℕ) : HasGaussianLaw
      (fun ω ↦ φ (partialSum (fun i ω ↦ a i ω • x i) n ω)) μ := by
    simp only [partialSum_eq_sum_fin_val, map_sum]
    exact (hind.precomp (Fin.val_injective (n := n))).hasGaussianLaw_fun_sum fun i : Fin n ↦
      (ha i).map_of_measurable (L i) (L i).continuous.measurable
  refine (hasGaussianLaw_of_ae_tendsto (l := atTop) hsum
    (φ.continuous.measurable.comp_aemeasurable hm) ?_).isGaussian_map
  filter_upwards [hi.ae_tendsto_partialSum_smul_of_tendstoInMeasure
    (fun i ↦ (ha i).aemeasurable) hc] with ω hω
  exact (φ.continuous.tendsto _).comp hω

/-- The real part of a scalar projection of a Gaussian series is a centred Gaussian variable, and
its variance is the limit of `∑ i < n, |f(xᵢ)|² / (1 + ‖I‖)`. -/
private theorem hasGaussianLaw_re_apply_and_tendsto_variance (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (f : StrongDual 𝕜 E) :
    HasGaussianLaw (fun ω ↦ RCLike.re (f (S ω))) μ ∧ ∫ ω, RCLike.re (f (S ω)) ∂μ = 0 ∧
      Tendsto (fun n ↦ (∑ i : Fin n, ‖f (x i)‖ ^ 2) / (1 + ‖(RCLike.I : 𝕜)‖)) atTop
        (𝓝 Var[fun ω ↦ RCLike.re (f (S ω)); μ]) := by
  have := hν.isProbabilityMeasure
  have hlaw (n : ℕ) : HasLaw
      (fun ω ↦ RCLike.re (f (partialSum (fun i ω ↦ a i ω • x i) n ω)))
      (gaussianReal 0 ((∑ i : Fin n, ‖f (x i)‖₊ ^ 2) / (1 + ‖(RCLike.I : 𝕜)‖₊))) μ := by
    have hm : Measurable fun z : Fin n → 𝕜 ↦ RCLike.re (∑ i : Fin n, f (x i) * z i) :=
      Continuous.measurable (by fun_prop)
    have h := (HasLaw.mk hm.aemeasurable (hν.map_re_sum_mul_pi fun i : Fin n ↦ f (x i))).comp
      ((hi.precomp (Fin.val_injective (n := n))).hasLaw_pi fun i : Fin n ↦ ha i)
    refine h.congr (.of_forall fun ω ↦ ?_)
    simp only [partialSum_eq_sum_fin_val, map_sum, map_smul, smul_eq_mul, Function.comp_apply,
      mul_comm]
  have hlim : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ RCLike.re (f (partialSum (fun i ω ↦ a i ω • x i) n ω))) atTop
      (𝓝 (RCLike.re (f (S ω)))) := by
    filter_upwards [hi.ae_tendsto_partialSum_smul_of_tendstoInMeasure
      (fun i ↦ (ha i).aemeasurable) hc] with ω hω
    exact ((RCLike.continuous_re.comp f.continuous).tendsto _).comp hω
  borelize E
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have := hν.isGaussian
  have hG := hi.hasGaussianLaw_of_tendstoInMeasure_partialSum_smul
    (fun i ↦ (ha i).hasGaussianLaw) hc
  refine ⟨hG.map_of_measurable (RCLike.reCLM.comp (f.restrictScalars ℝ))
    (RCLike.continuous_re.comp f.continuous).measurable,
    tendsto_nhds_unique
      (tendsto_integral_of_ae_tendsto (fun n ↦ (hlaw n).hasGaussianLaw) hlim) ?_,
    (tendsto_variance_of_ae_tendsto (fun n ↦ (hlaw n).hasGaussianLaw) hlim).congr fun n ↦ ?_⟩
  · simp only [(hlaw _).integral_eq, integral_id_gaussianReal, tendsto_const_nhds]
  · simp [(hlaw n).variance_eq]

/-- Real parts of scalar projections of a convergent standard Gaussian series have mean zero. -/
theorem integral_re_apply_eq_zero_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (f : StrongDual 𝕜 E) :
    ∫ ω, RCLike.re (f (S ω)) ∂μ = 0 :=
  (hi.hasGaussianLaw_re_apply_and_tendsto_variance ha hν hc f).2.1

/-- For a `𝕜`-linear functional `f`, the second absolute moment of the projection `f(S)` of a
Gaussian series is `1 + ‖I‖` times the second moment of its real part. -/
theorem integral_norm_sq_apply_eq_mul_integral_re_sq_of_isStandardGaussianLaw
    (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (f : StrongDual 𝕜 E) :
    ∫ ω, ‖f (S ω)‖ ^ 2 ∂μ = (1 + ‖(RCLike.I : 𝕜)‖) * ∫ ω, RCLike.re (f (S ω)) ^ 2 ∂μ := by
  have hm (g : StrongDual 𝕜 E) := hi.hasGaussianLaw_re_apply_and_tendsto_variance ha hν hc g
  have hI : ‖(RCLike.I : 𝕜)‖ ^ 2 = ‖(RCLike.I : 𝕜)‖ := by
    rw [RCLike.norm_I]
    split_ifs <;> norm_num
  -- Multiplying `f` by `I` multiplies the variance of the real part by `‖I‖ ^ 2`.
  have hv : ∫ ω, RCLike.re (((RCLike.I : 𝕜) • f) (S ω)) ^ 2 ∂μ =
      ‖(RCLike.I : 𝕜)‖ * ∫ ω, RCLike.re (f (S ω)) ^ 2 ∂μ := by
    obtain ⟨hG, h0, hV⟩ := hm f
    obtain ⟨hG', h0', hV'⟩ := hm ((RCLike.I : 𝕜) • f)
    rw [← variance_of_integral_eq_zero hG.aemeasurable h0,
      ← variance_of_integral_eq_zero hG'.aemeasurable h0']
    refine tendsto_nhds_unique hV' ((hV.const_mul _).congr fun n ↦ ?_)
    simp only [smul_apply, norm_smul, mul_pow, hI, ← Finset.mul_sum, mul_div_assoc]
  have hsq (ω : Ω) : ‖f (S ω)‖ ^ 2 =
      RCLike.re (f (S ω)) ^ 2 + RCLike.re (((RCLike.I : 𝕜) • f) (S ω)) ^ 2 := by
    rw [smul_apply, smul_eq_mul, RCLike.I_mul_re, RCLike.norm_sq_eq_def]
    ring
  simp only [hsq]
  rw [integral_add (hm f).1.memLp_two.integrable_sq
    (hm ((RCLike.I : 𝕜) • f)).1.memLp_two.integrable_sq, hv]
  ring

/-- The second absolute moment of a scalar projection of a convergent standard Gaussian
series is the sum of the squared moduli of the projected vectors. -/
theorem hasSum_norm_sq_apply_of_isStandardGaussianLaw (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) ν μ) (hν : ν.IsStandardGaussianLaw)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ a i ω • x i) atTop S) (f : StrongDual 𝕜 E) :
    HasSum (fun i ↦ ‖f (x i)‖ ^ 2) (∫ ω, ‖f (S ω)‖ ^ 2 ∂μ) := by
  obtain ⟨hG, h0, hv⟩ := hi.hasGaussianLaw_re_apply_and_tendsto_variance ha hν hc f
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ sq_nonneg _),
    hi.integral_norm_sq_apply_eq_mul_integral_re_sq_of_isStandardGaussianLaw ha hν hc f,
    ← variance_of_integral_eq_zero hG.aemeasurable h0]
  refine (hv.const_mul _).congr fun n ↦ ?_
  rw [mul_div_cancel₀ _ (by positivity), Fin.sum_univ_eq_sum_range (fun i ↦ ‖f (x i)‖ ^ 2)]

end ProbabilityTheory.iIndepFun
