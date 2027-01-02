/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.IndependentSeries.Hilbert

/-!
# Gaussian series with coefficients in a Hilbert space

Let `H` be a real Hilbert space and `vᵢ ∈ H` a countable family with
`∑ ‖vᵢ‖² < ∞`. Under the law of independent standard normal coordinates on `ι → ℝ`, the random
vectors `xᵢ • vᵢ` are pairwise orthogonal in `L²`, so the partial sums of `∑ xᵢ vᵢ` converge in `L²`
and, along a sequence of finite sets of indices, almost surely. This gives one measurable map
`Φ : (ι → ℝ) → H`, the sum of the series.

The same map `Φ` then sums the series under every law of independent coordinates `N(dᵢ, wᵢ)` that
is absolutely continuous with respect to the standard one, and its law is determined by the limits
of the means and the variances of the partial sums. This presents several Gaussian measures on `H`
as images, under one map, of product measures on `ι → ℝ`.

## Main results

* `TauCeti.exists_measurable_ae_tendsto_sum_smul`: the map `Φ`.
* `ProbabilityTheory.IsGaussian.infinitePi_map_const_add_eq`: the Gaussian measure `ν` is the
  image of the law of independent coordinates `N(dᵢ, wᵢ)` under `x ↦ a + Φ x` when its mean is
  `a + ∑ dᵢ vᵢ` and its covariance is `∑ wᵢ vᵢ ⊗ vᵢ`, both in the weak sense.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {v : ι → H}

namespace TauCeti

/-- **Gaussian series in a Hilbert space.** For a countable family `vᵢ` with `∑ ‖vᵢ‖² < ∞`, there
are a measurable map `Φ : (ι → ℝ) → H` and a sequence of finite sets of indices exhausting `ι`
along which the partial sums of `∑ xᵢ vᵢ` converge to `Φ x` for almost every `x`, under the law
of independent standard normal coordinates. -/
theorem exists_measurable_ae_tendsto_sum_smul [Countable ι] (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    ∃ Φ : (ι → ℝ) → H, Measurable Φ ∧ ∃ S : ℕ → Finset ι, Tendsto S atTop atTop ∧
      ∀ᵐ x ∂Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1,
        Tendsto (fun n ↦ ∑ i ∈ S n, x i • v i) atTop (𝓝 (Φ x)) := by
  set γ := Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1
  have hind : iIndepFun (fun (i : ι) (x : ι → ℝ) ↦ x i) γ :=
    Probability.iIndepFun_eval_infinitePi _
  obtain ⟨g, hg, hlim⟩ :=
    Pairwise.exists_tendsto_eLpNorm_finsetSum_smul_sub_of_summable_norm_sq
      (fun _ _ hij ↦ hind.indepFun hij)
      (fun i ↦ (measurePreserving_eval_infinitePi (fun _ ↦ gaussianReal 0 1) i).hasLaw)
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top) integral_id_gaussianReal hv
  obtain ⟨S, hS, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).exists_seq_tendsto_ae'
  have hgm := hg.aestronglyMeasurable
  refine ⟨hgm.mk g, hgm.stronglyMeasurable_mk.measurable, S, hS, ?_⟩
  filter_upwards [hae, hgm.ae_eq_mk] with x hx hxg
  rwa [← hxg]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- The characteristic function at `h` of a translated partial sum `a + ∑ xᵢ vᵢ` over a finite set,
for independent coordinates `xᵢ` with laws `N(dᵢ, wᵢ)`. -/
private theorem integral_exp_inner_add_sum_smul (d : ι → ℝ) (w : ι → ℝ≥0) (v : ι → H) (F : Finset ι)
    (a h : H) :
    ∫ x, Complex.exp (⟪a + ∑ i ∈ F, x i • v i, h⟫ * Complex.I)
        ∂(Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)) =
      Complex.exp ((⟪h, a⟫ + ∑ i ∈ F, d i * ⟪h, v i⟫ : ℝ) * Complex.I -
        (∑ i ∈ F, w i * ⟪h, v i⟫ ^ 2 : ℝ) / 2) := by
  set ρ := Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)
  have hi : iIndepFun (fun i (x : ι → ℝ) ↦ x i) ρ := Probability.iIndepFun_eval_infinitePi _
  have hlaw (i : ι) : HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal (d i) (w i)) ρ :=
    (measurePreserving_eval_infinitePi (fun i ↦ gaussianReal (d i) (w i)) i).hasLaw
  have hs := (hi.restrict F).hasLaw_sum_mul_gaussianReal (fun i _ ↦ hlaw i)
    fun i ↦ ⟪h, v i⟫
  have hmgf := complexMGF_gaussianReal (gaussianReal_const_add hs ⟪h, a⟫) Complex.I
  have hinner (x : ι → ℝ) : ⟪a + ∑ i ∈ F, x i • v i, h⟫ = ⟪h, a⟫ + ∑ i ∈ F, ⟪h, v i⟫ * x i := by
    rw [real_inner_comm, inner_add_right, inner_sum]
    simp_rw [real_inner_smul_right, mul_comm]
  simp_rw [hinner, mul_comm _ Complex.I]
  refine hmgf.trans (congrArg Complex.exp ?_)
  simp_rw [Complex.I_sq, mul_comm (d _)]
  push_cast
  simp only [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  ring

end TauCeti

namespace ProbabilityTheory.IsGaussian

variable [SecondCountableTopology H]

/-- **A Gaussian measure as the law of a random series.** Suppose that, for almost every `x` under
the law of independent coordinates `N(dᵢ, wᵢ)`, the partial sums of `∑ xᵢ vᵢ` over finite sets
`Sₙ` exhausting the indices converge to `Φ x`. If the Gaussian measure `ν` on `H` has mean `m`
with `⟪h, m - a⟫ = ∑ dᵢ ⟪h, vᵢ⟫` and covariance form with
`covarianceBilin ν h h = ∑ wᵢ ⟪h, vᵢ⟫²` for every `h`, then `ν` is the law of `a + Φ x`. -/
theorem infinitePi_map_const_add_eq (ν : Measure H) [IsGaussian ν] {d : ι → ℝ} {w : ι → ℝ≥0}
    {Φ : (ι → ℝ) → H} {S : ℕ → Finset ι} (hS : Tendsto S atTop atTop)
    (hlim : ∀ᵐ x ∂Measure.infinitePi fun i ↦ gaussianReal (d i) (w i),
      Tendsto (fun n ↦ ∑ i ∈ S n, x i • v i) atTop (𝓝 (Φ x))) (a : H)
    (hmean : ∀ h, HasSum (fun i ↦ d i * ⟪h, v i⟫) ⟪h, ∫ x, x ∂ν - a⟫)
    (hcov : ∀ h, HasSum (fun i ↦ w i * ⟪h, v i⟫ ^ 2) (covarianceBilin ν h h)) :
    (Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)).map (fun x ↦ a + Φ x) = ν := by
  set ρ := Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)
  have hsm (n : ℕ) : Measurable fun x : ι → ℝ ↦ a + ∑ i ∈ S n, x i • v i :=
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const _).const_add a
  have hΦ : AEMeasurable (fun x ↦ a + Φ x) ρ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hsm n).aemeasurable)
      (hlim.mono fun _ hx ↦ hx.const_add a)
  have : IsProbabilityMeasure (ρ.map fun x ↦ a + Φ x) :=
    (Measure.isProbabilityMeasure_map_iff hΦ).2 inferInstance
  have hconv := tendstoInDistribution_of_ae_tendsto (fun n ↦ (hsm n).aemeasurable) hΦ
    (hlim.mono fun _ hx ↦ hx.const_add a)
  refine Measure.ext_of_charFun (funext fun h ↦ ?_)
  rw [charFun_eq' (μ := ν)]
  -- Both sides are the limit of the characteristic functions of the partial sums.
  refine tendsto_nhds_unique
    (TauCeti.tendsto_charFun_apply_of_tendsto hconv.tendsto (tendsto_const_nhds (x := h))) ?_
  have hcf (n : ℕ) : charFun (ρ.map fun x ↦ a + ∑ i ∈ S n, x i • v i) h =
      Complex.exp ((⟪h, a⟫ + ∑ i ∈ S n, d i * ⟪h, v i⟫ : ℝ) * Complex.I -
        (∑ i ∈ S n, w i * ⟪h, v i⟫ ^ 2 : ℝ) / 2) := by
    rw [charFun_apply, integral_map (hsm n).aemeasurable (by fun_prop),
      TauCeti.integral_exp_inner_add_sum_smul]
  simp_rw [Measure.coe_toProbabilityMeasure, hcf]
  have h1 := ((hmean h).comp hS).const_add ⟪h, a⟫
  rw [← inner_add_right, add_sub_cancel] at h1
  have h2 := (hcov h).comp hS
  exact (Complex.continuous_exp.tendsto _).comp
    ((((Complex.continuous_ofReal.tendsto _).comp h1).mul_const Complex.I).sub
      (((Complex.continuous_ofReal.tendsto _).comp h2).div_const 2))

end ProbabilityTheory.IsGaussian
