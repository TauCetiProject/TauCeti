/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.LinearAlgebra.Matrix.PosDef.Smul
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.HeatKernel

/-!
# Weak continuity of Gaussian laws

Scalar Gaussian laws depend jointly weakly continuously on their mean and nonnegative variance.
Multivariate Gaussian laws depend jointly weakly continuously on their mean and positive
semidefinite covariance matrix. The covariance may be singular, zero, or indexed by an empty
type. In particular, these results allow limits in which the covariance loses rank.

Consequently the heat flow `μ ∗ N(0, t • 1)` of a probability measure `μ` on a Euclidean space,
the law of `X + √t Z` for `X ∼ μ` and an independent standard Gaussian `Z`, tends weakly to `μ`
as `t → 0⁺`
(`MeasureTheory.ProbabilityMeasure.tendsto_conv_multivariateGaussian_smul_one_nhdsGE_zero`).

Under a change of scale more is true: if `v → v₀ > 0`, then the integral of every function `f ≥ 0`
against `N(0, v₀ S)` is at most the lower limit of its integrals against `N(0, v S)`
(`Matrix.lintegral_multivariateGaussian_smul_le_liminf`). No continuity of `f` is
needed, and `S` may be singular.

The weak-continuity results use `ProbabilityMeasure`, with its topology of weak convergence, and the
inherited topology on the positive semidefinite cone. No continuity across Mathlib's invalid
covariance fallback is asserted.

The proofs of weak continuity use Gaussian characteristic functions and Lévy's convergence theorem
`ProbabilityMeasure.tendsto_of_tendsto_charFun`. The scale inequality holds for arbitrary matrices.
For positive semidefinite `S` it follows from Fatou's lemma for the densities of `N(0, t • 1)`
after mapping by `√S`. Otherwise the laws are point masses for positive scales.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace TauCeti.Probability

/-- Scalar Gaussian laws depend jointly weakly continuously on mean and variance, including
the zero-variance Dirac boundary. -/
theorem continuous_gaussianReal :
    Continuous (fun p : ℝ × ℝ≥0 ↦ (gaussianReal p.1 p.2).toProbabilityMeasure) := by
  refine continuous_iff_seqContinuous.2 fun p a hp ↦
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have h : Continuous (fun p : ℝ × ℝ≥0 ↦
      Complex.exp ((t : ℂ) * p.1 * Complex.I - (p.2 : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    fun_prop
  simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, charFun_gaussianReal] using
    (h.tendsto a).comp hp

/-- Multivariate Gaussian laws depend jointly weakly continuously on mean and positive
semidefinite covariance, including every singular covariance and the zero covariance. -/
theorem continuous_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun p : EuclideanSpace ℝ ι × {S : Matrix ι ι ℝ // S.PosSemidef} ↦
      (multivariateGaussian p.1 p.2.val).toProbabilityMeasure) := by
  -- Matrices carry the entrywise product topology.
  have : FirstCountableTopology
      (EuclideanSpace ℝ ι × {S : Matrix ι ι ℝ // S.PosSemidef}) :=
    inferInstanceAs (FirstCountableTopology
      (EuclideanSpace ℝ ι × {S : ι → ι → ℝ // (Matrix.of S).PosSemidef}))
  refine continuous_iff_seqContinuous.2 fun p a hp ↦
    ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have h : Continuous (fun p : EuclideanSpace ℝ ι × {S : Matrix ι ι ℝ // S.PosSemidef} ↦
      Complex.exp ((⟪t, p.1⟫ : ℝ) * Complex.I - (t ⬝ᵥ p.2.val *ᵥ t : ℝ) / 2)) := by
    fun_prop
  simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure,
    charFun_multivariateGaussian (p _).2.property, charFun_multivariateGaussian a.2.property] using
    (h.tendsto a).comp hp

/-- **Fatou's lemma for a change of scale of a centred Gaussian law.** If `v i → v₀ > 0`, then the
integral of a function `f ≥ 0` against `N(0, v₀ S)` is at most the lower limit of its integrals
against `N(0, v i S)`. The covariance `S` may be singular, and `f` need not be lower semicontinuous
or measurable. -/
theorem _root_.Matrix.lintegral_multivariateGaussian_smul_le_liminf {ι α : Type*}
    [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ≥0∞) {l : Filter α} {v : α → ℝ}
    {v₀ : ℝ} (hv₀ : 0 < v₀) (hv : Tendsto v l (𝓝 v₀)) :
    ∫⁻ x, f x ∂multivariateGaussian 0 (v₀ • S) ≤
      liminf (fun i ↦ ∫⁻ x, f x ∂multivariateGaussian 0 (v i • S)) l := by
  -- It suffices to consider the filter `𝓝 v₀`, which is countably generated.
  suffices ∫⁻ x, f x ∂multivariateGaussian 0 (v₀ • S) ≤
      liminf (fun t : ℝ ↦ ∫⁻ x, f x ∂multivariateGaussian 0 (t • S)) (𝓝 v₀) from
    this.trans (liminf_le_liminf_of_le hv)
  have hpos : ∀ᶠ t in 𝓝 v₀, 0 < t := lt_mem_nhds hv₀
  by_cases hS : S.PosSemidef
  swap
  · -- Then all the laws are the unit mass at `0`, by the convention for `multivariateGaussian`.
    have hdirac {t : ℝ} (ht : 0 < t) : multivariateGaussian 0 (t • S) = .dirac 0 :=
      multivariateGaussian_of_not_posSemidef 0 ((Matrix.posSemidef_smul_iff_of_pos ht).not.2 hS)
    rw [hdirac hv₀, liminf_congr (hpos.mono fun i hi ↦ by rw [hdirac hi]), liminf_const]
  -- It is enough to consider a measurable minorant of `f` with the same integral.
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq (multivariateGaussian 0 (v₀ • S)) f
  rw [hfg]
  refine le_trans ?_ (liminf_le_liminf (.of_forall fun i ↦ lintegral_mono hgf))
  let B := (CFC.sqrt S).toEuclideanLin
  have hB : Measurable B := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hgB := hg.comp hB
  -- The integral against `N(0, t S)` is an integral against the density of `N(0, t)`.
  have key {t : ℝ} (ht : 0 < t) : ∫⁻ x, g x ∂multivariateGaussian 0 (t • S) =
      ∫⁻ x, multivariateGaussianPDF 0 (t • 1) x * g (B x) := by
    have hmap := map_affine_multivariateGaussian 0 (Matrix.PosSemidef.one.smul ht.le)
      (CFC.sqrt S) 0
    simp only [add_zero, map_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hS.sqrt_mul_transpose_sqrt] at hmap
    rw [← hmap, lintegral_map hg hB,
      multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul ht)]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF _ _) hgB
  rw [key hv₀, liminf_congr (hpos.mono fun i hi ↦ key hi)]
  refine (lintegral_mono fun x ↦ ?_).trans (lintegral_liminf_le fun i ↦
    (measurable_multivariateGaussianPDF _ _).mul hgB)
  refine (Tendsto.liminf_eq (ENNReal.Tendsto.mul_const ?_ (.inl ?_))).ge
  · simp only [multivariateGaussianPDF_def]
    exact ENNReal.tendsto_ofReal ((continuousAt_multivariateGaussianPDFReal_smul_one 0
      (q := (v₀, x)) hv₀).tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds))
  · exact (multivariateGaussianPDF_pos (Matrix.PosDef.one.smul hv₀).det_pos 0 x).ne'

end TauCeti.Probability

namespace Continuous

variable {T : Type*} [TopologicalSpace T]

/-- Continuous scalar mean and nonnegative variance parameters give a weakly continuous
Gaussian law, including at zero variance. -/
@[fun_prop]
theorem gaussianReal {m : T → ℝ} {v : T → ℝ≥0}
    (hm : Continuous m) (hv : Continuous v) :
    Continuous (fun t ↦ (ProbabilityTheory.gaussianReal (m t) (v t)).toProbabilityMeasure) := by
  simpa only [Function.comp_def] using
    TauCeti.Probability.continuous_gaussianReal.comp (hm.prodMk hv)

/-- Continuous mean and covariance parameters give a weakly continuous multivariate Gaussian
law when every covariance is positive semidefinite. -/
@[fun_prop]
theorem multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : T → EuclideanSpace ℝ ι} {S : T → Matrix ι ι ℝ}
    (hm : Continuous m) (hS : Continuous S) (hPSD : ∀ t, (S t).PosSemidef) :
    Continuous (fun t ↦
      (ProbabilityTheory.multivariateGaussian (m t) (S t)).toProbabilityMeasure) := by
  simpa only [Function.comp_def] using
    TauCeti.Probability.continuous_multivariateGaussian.comp
      (hm.prodMk (hS.subtype_mk hPSD))

end Continuous

namespace MeasureTheory.ProbabilityMeasure

/-- **Weak continuity of the heat flow at time zero.** For a probability measure `μ` on a
Euclidean space, `μ ∗ N(0, t • 1)`, the law of `X + √t Z` for `X ∼ μ` and an independent
standard Gaussian `Z`, tends weakly to `μ` as `t → 0⁺`. -/
theorem tendsto_conv_multivariateGaussian_smul_one_nhdsGE_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
    Tendsto (fun t : ℝ ↦
      ((μ : Measure (EuclideanSpace ℝ ι)) ∗ multivariateGaussian 0 (t • 1)).toProbabilityMeasure)
      (𝓝[≥] 0) (𝓝 μ) := by
  -- The Gaussian factor tends to the point mass at `0`.
  have hG : Tendsto (fun t : ℝ ↦
      (multivariateGaussian 0 (max t 0 • (1 : Matrix ι ι ℝ))).toProbabilityMeasure) (𝓝 0)
      (𝓝 (Measure.dirac (0 : EuclideanSpace ℝ ι)).toProbabilityMeasure) := by
    have h := (Continuous.multivariateGaussian (m := fun _ ↦ (0 : EuclideanSpace ℝ ι))
      (S := fun t : ℝ ↦ max t 0 • (1 : Matrix ι ι ℝ)) continuous_const
      ((continuous_id.max continuous_const).smul continuous_const)
      fun t ↦ PosSemidef.one.smul (le_max_right t 0)).tendsto 0
    simpa [TauCeti.Probability.multivariateGaussian_zero_right] using h
  -- Convolution with `μ` is the image of the product under addition, a continuous operation.
  have hc : Continuous fun ν : ProbabilityMeasure (EuclideanSpace ℝ ι) ↦
      (μ.prod ν).map (fun p ↦ p.1 + p.2) :=
    (ProbabilityMeasure.continuous_map continuous_add).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk continuous_id))
  have h := (hc.tendsto _).comp (hG.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0)))
  have h0 : (μ.prod (Measure.dirac (0 : EuclideanSpace ℝ ι)).toProbabilityMeasure).map
      (fun p ↦ p.1 + p.2) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    have h := Measure.conv_dirac_zero (μ : Measure (EuclideanSpace ℝ ι))
    rw [Measure.conv] at h
    simpa using h
  rw [h0] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 ≤ t) ↦ ?_)
  apply ProbabilityMeasure.toMeasure_injective
  simp [Measure.conv, max_eq_left ht]

end MeasureTheory.ProbabilityMeasure
