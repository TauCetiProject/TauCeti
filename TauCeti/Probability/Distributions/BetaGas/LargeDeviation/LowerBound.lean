/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.FreeEnergyLowerBound
public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.UpperBound
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence

/-!
# Large deviation lower bounds for beta-gas empirical measures

For `N` particles the beta-gas weight is `w(x) = exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
This file proves the lower-bound half of the large deviation estimates at speed `N²` for the law
of the empirical measure `L_N` under the unnormalized gas (Anderson–Guionnet–Zeitouni,
Theorem 2.6.1). When `V` is continuous and the kernel `(V(x) + V(y)) / 2 - log |x - y|` is
bounded below, every neighbourhood `U` of every probability measure `μ` satisfies

`liminf N⁻² log ∫_{L_N ∈ U} w ≥ -(β / 2) E_V(μ)`,

where `E_V(μ) = ∫ V dμ - ∫∫ log |x - y| dμ dμ` is the weighted logarithmic energy.

At a measure `μ` with a bounded density for which `V` is integrable, the configurations near `μ`
are sampled rather than constructed. Under the product law `μ^⊗N` the empirical measure of the
sample concentrates at `μ`
(`TauCeti.Probability.tendsto_pi_empiricalMeasureOfFintype_preimage_nhds`), so the sets
`A_N = {L_N ∈ U}` have probability tending to one, and Gibbs' lower bound on such sets
(`TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight`) gives the rate.

A general `μ` is reached by two approximations along which the energy converges; the bound passes
to the limit because every neighbourhood of `μ` is a neighbourhood of the late approximants.
First `μ` is conditioned on `[-k, k]`: the shifted energy integral of the conditioning is
`μ([-k, k])⁻²` times that of `μ` over `[-k, k]²`, which increases to the full integral. Then a
measure carried by a bounded interval is smoothed by the uniform law on `[0, ε]`, which gives
density at most `ε⁻¹` and, since convolution only lowers the logarithmic self-energy
(`MeasureTheory.integral_log_abs_sub_prod_le_conv`), energy at most that of the measure up to
the change of `∫ V`; lower semicontinuity of the energy gives the matching lower limit. The
matching upper bounds are in `TauCeti.Probability.Distributions.BetaGas.LargeDeviation.UpperBound`.

## Main results

* `TauCeti.Probability.le_liminf_betaGasWeight_of_mem_nhds`: the local lower bound at a measure
  with a bounded density, in terms of its weighted logarithmic energy.
* `TauCeti.Probability.exists_ae_mem_Icc_tendsto_logarithmicEnergy`: every probability measure is
  a weak limit of measures carried by bounded intervals with converging energies.
* `TauCeti.Probability.le_liminf_betaGasWeight_of_mem_nhds_of_continuous`: the local lower bound
  at every probability measure, for continuous `V`.
* `TauCeti.Probability.le_liminf_betaGasWeight_of_isOpen`: the open-set lower bound.
* `TauCeti.Probability.iInf_nhds_liminf_betaGasWeight_eq` and
  `TauCeti.Probability.iInf_nhds_limsup_betaGasWeight_eq`: with the upper bound, the local
  exponential rate at every `μ` is exactly `-(β / 2) E_V(μ)`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.6.1, Theorem 2.6.1 and its proof, pp. 73–79.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ} {β : ℝ}

/-- **Local lower bound at a measure with a bounded density.** Let `V` have kernel bounded below
and let a probability measure `μ ≤ c • volume`, for a finite `c`, integrate `V`. Then every
neighbourhood `U` of `μ` has, under the law of the empirical measure of the unnormalized beta gas
of `N = n + 1` particles, liminf rate at speed `N²` at least `-(β / 2) E_V(μ)`. -/
theorem le_liminf_betaGasWeight_of_mem_nhds {μ : ProbabilityMeasure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : (μ : Measure ℝ) ≤ c • volume) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hV : Integrable V μ)
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop := by
  have : NullSingletonClass (μ : Measure ℝ) :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  have hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (measure_eq_zero_iff_ae_notMem.mp
      (Measure.prod_graph_eq_zero (ν := μ.toMeasure) measurable_id)).mono fun _ hz h ↦ hz h.symm
  have hlog := integrable_log_abs_sub_of_le_smul_volume hc hμ ha hV
  rw [logarithmicEnergy_eq_integral_sub μ ha hV hlog hne, ← EReal.coe_mul]
  rw [ProbabilityMeasure.toMeasure_prod] at hlog ⊢
  set A : ∀ n : ℕ, Set (Fin (n + 1) → ℝ) := fun _ ↦ empiricalMeasureOfFintype ⁻¹' interior U
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (isOpen_interior.preimage continuous_empiricalMeasureOfFintype).measurableSet
  have hA1 := tendsto_pi_empiricalMeasureOfFintype_preimage_nhds μ
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
  refine (le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight hc hμ hV hlog hA hA1).trans
    (ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦ ?_))
  rw [← withDensity_apply _ (hA n)]
  exact (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable _).trans
    (measure_mono interior_subset)

/-! ### Smoothing a measure of bounded support -/

/-- The uniform law on `[0, 1]` is a probability measure. -/
private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- The uniform smoothing of `μ` at scale `ε`: the law of `X + ε U` for independent `X ∼ μ` and
`U` uniform on `[0, 1]`. -/
private def uniformSmoothing (ε : ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨((μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))).map fun p ↦ p.1 + ε * p.2,
    inferInstance⟩

private theorem coe_uniformSmoothing (ε : ℝ) (μ : ProbabilityMeasure ℝ) :
    (uniformSmoothing ε μ : Measure ℝ) =
      ((μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))).map fun p ↦ p.1 + ε * p.2 :=
  rfl

/-- The uniform smoothing is the convolution with the uniform law on `[0, ε]`. -/
private theorem coe_uniformSmoothing_eq_conv (ε : ℝ) (μ : ProbabilityMeasure ℝ) :
    (uniformSmoothing ε μ : Measure ℝ) =
      (μ : Measure ℝ) ∗ (volume.restrict (Icc (0 : ℝ) 1)).map (ε * ·) := by
  have hprod : (μ : Measure ℝ).prod ((volume.restrict (Icc (0 : ℝ) 1)).map (ε * ·)) =
      ((μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))).map (Prod.map id (ε * ·)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_mul ε), Measure.map_id]
  rw [coe_uniformSmoothing, Measure.conv, hprod,
    Measure.map_map measurable_add (measurable_id.prodMap (measurable_const_mul ε))]
  rfl

/-- The uniform smoothing at scale `ε > 0` has density at most `ε⁻¹`. -/
private theorem coe_uniformSmoothing_le {ε : ℝ} (hε : 0 < ε) (μ : ProbabilityMeasure ℝ) :
    (uniformSmoothing ε μ : Measure ℝ) ≤ ENNReal.ofReal ε⁻¹ • volume := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hm : Measurable fun p : ℝ × ℝ ↦ p.1 + ε * p.2 := by fun_prop
  rw [coe_uniformSmoothing, Measure.map_apply hm hA, Measure.prod_apply (hm hA),
    smul_apply, smul_eq_mul]
  calc ∫⁻ x, volume.restrict (Icc (0 : ℝ) 1) (Prod.mk x ⁻¹' ((fun p ↦ p.1 + ε * p.2) ⁻¹' A))
        ∂(μ : Measure ℝ)
      ≤ ∫⁻ _, ENNReal.ofReal ε⁻¹ * volume A ∂(μ : Measure ℝ) := by
        refine lintegral_mono fun x ↦ (Measure.restrict_le_self _).trans_eq ?_
        change volume ((ε * ·) ⁻¹' ((x + ·) ⁻¹' A)) = _
        rw [Real.volume_preimage_mul_left hε.ne', measure_preimage_add,
          abs_of_pos (inv_pos.2 hε)]
    _ = ENNReal.ofReal ε⁻¹ * volume A := by simp

/-- Integrals against the uniform smoothing. -/
private theorem integral_uniformSmoothing (ε : ℝ) (μ : ProbabilityMeasure ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (uniformSmoothing ε μ : Measure ℝ)) :
    ∫ x, f x ∂(uniformSmoothing ε μ : Measure ℝ) =
      ∫ p, f (p.1 + ε * p.2) ∂(μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [coe_uniformSmoothing] at hf ⊢
  exact integral_map (by fun_prop) hf

/-- The uniform smoothing at a scale `ε ∈ (0, 1]` of a measure carried by `[-M, M]` is carried
by `[-M, M + 1]`. -/
private theorem ae_mem_Icc_uniformSmoothing {μ : ProbabilityMeasure ℝ} {M ε : ℝ}
    (hM : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-M) M) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∀ᵐ x ∂(uniformSmoothing ε μ : Measure ℝ), x ∈ Icc (-M) (M + 1) := by
  rw [coe_uniformSmoothing, ae_map_iff (p := fun x ↦ x ∈ Icc (-M) (M + 1)) (by fun_prop)
    measurableSet_Icc]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM,
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc)] with p h₁ h₂
  have : ε * p.2 ∈ Icc 0 1 :=
    ⟨mul_nonneg hε₀ h₂.1, (mul_le_of_le_one_right hε₀ h₂.2).trans hε₁⟩
  exact ⟨by linarith [h₁.1, this.1], by linarith [h₁.2, this.2]⟩

/-- Integrals of a continuous `g` against the uniform smoothings at scales `(n + 1)⁻¹` converge
to its integral against `μ`, when `g` stays bounded at the points the smoothings charge. -/
private theorem tendsto_integral_uniformSmoothing {μ : ProbabilityMeasure ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) {C : ℝ}
    (hC : ∀ n : ℕ, ∀ᵐ p ∂(μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)),
      ‖g (p.1 + ((n : ℝ) + 1)⁻¹ * p.2)‖ ≤ C) :
    Tendsto (fun n : ℕ ↦ ∫ x, g x ∂(uniformSmoothing ((n : ℝ) + 1)⁻¹ μ : Measure ℝ)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure ℝ))) := by
  simp_rw [integral_uniformSmoothing _ μ hg.aestronglyMeasurable]
  have hlim : ∫ x, g x ∂(μ : Measure ℝ) =
      ∫ p, g p.1 ∂(μ : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    simp [integral_fun_fst]
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (hg.comp (by fun_prop)).aestronglyMeasurable) (integrable_const _) hC
    (Eventually.of_forall fun p ↦ (hg.tendsto p.1).comp ?_)
  have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := p.1)).add (hε.mul_const p.2)

/-- The uniform smoothings at scales `(n + 1)⁻¹` converge weakly to `μ`. -/
private theorem tendsto_uniformSmoothing (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun n : ℕ ↦ uniformSmoothing ((n : ℝ) + 1)⁻¹ μ) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact fun f ↦ tendsto_integral_uniformSmoothing f.continuous
    fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _

/-- The integrals of a continuous `V` against the uniform smoothings of a measure carried by
`[-M, M]` converge, and `V` is integrable against each of them. -/
private theorem integrable_and_tendsto_integral_uniformSmoothing {μ : ProbabilityMeasure ℝ}
    {M : ℝ} (hV : Continuous V) (hM : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-M) M) :
    (∀ n : ℕ, Integrable V (uniformSmoothing ((n : ℝ) + 1)⁻¹ μ : Measure ℝ)) ∧
      Tendsto (fun n : ℕ ↦ ∫ x, V x ∂(uniformSmoothing ((n : ℝ) + 1)⁻¹ μ : Measure ℝ)) atTop
        (𝓝 (∫ x, V x ∂(μ : Measure ℝ))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) (M + 1))
    hV.continuousOn
  have hsupp (n : ℕ) := ae_mem_Icc_uniformSmoothing hM (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by simp))
  refine ⟨fun n ↦ (integrable_const C).mono' hV.aestronglyMeasurable
    ((hsupp n).mono fun x hx ↦ hC x hx), tendsto_integral_uniformSmoothing (C := C) hV
    fun n ↦ ?_⟩
  have h := hsupp n
  rw [coe_uniformSmoothing, ae_map_iff (p := fun x ↦ x ∈ Icc (-M) (M + 1)) (by fun_prop)
    measurableSet_Icc] at h
  exact h.mono fun p hp ↦ hC _ hp

/-- At a measure `μ` of finite energy with `V` integrable, the energy of the uniform smoothing at
a scale `ε > 0` is at most its potential term minus the pair-logarithm integral of `μ`, since
convolution only raises the pair-logarithm integral. -/
private theorem logarithmicEnergy_uniformSmoothing_le {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ : ProbabilityMeasure ℝ}
    (hfin : logarithmicEnergy V μ ≠ ⊤) (hVμ : Integrable V (μ : Measure ℝ)) {ε : ℝ}
    (hε : 0 < ε) (hVε : Integrable V (uniformSmoothing ε μ : Measure ℝ)) :
    logarithmicEnergy V (uniformSmoothing ε μ) ≤
      ((∫ x, V x ∂(uniformSmoothing ε μ : Measure ℝ)) -
        ∫ z, Real.log |z.1 - z.2| ∂(μ : Measure ℝ).prod μ : ℝ) := by
  have : NullSingletonClass (μ : Measure ℝ) := nullSingletonClass_of_logarithmicEnergy_ne_top hfin
  have hle := coe_uniformSmoothing_le hε μ
  have : NullSingletonClass (uniformSmoothing ε μ : Measure ℝ) :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hle)
  have hlogμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hfin
  have hlogν := integrable_log_abs_sub_of_le_smul_volume ENNReal.ofReal_ne_top hle ha hVε
  rw [logarithmicEnergy_eq_integral_sub _ ha hVε hlogν (by
    rw [ProbabilityMeasure.toMeasure_prod]; exact Measure.ae_fst_ne_snd_prod _ _)]
  rw [ProbabilityMeasure.toMeasure_prod] at hlogμ hlogν ⊢
  refine EReal.coe_le_coe_iff.2 (sub_le_sub_left ?_ _)
  have hconv := coe_uniformSmoothing_eq_conv ε μ
  have h := integral_log_abs_sub_prod_le_conv (μ := (μ : Measure ℝ))
    ((volume.restrict (Icc (0 : ℝ) 1)).map (ε * ·)) hlogμ (by rw [← hconv]; exact hlogν)
  rwa [← hconv] at h

/-- **Recovery sequence for a measure of bounded support.** Let `V` be continuous with the kernel
`(V(x) + V(y)) / 2 - log |x - y|` bounded below, and let `μ` be a probability measure carried by
a bounded interval `[-M, M]`. Then `μ` is the weak limit of probability measures `ν n` with
bounded densities, against which `V` is integrable, whose weighted logarithmic energies converge
to that of `μ`: the smoothings of `μ` by the uniform law on `[0, (n + 1)⁻¹]`. -/
private theorem exists_tendsto_logarithmicEnergy_of_ae_mem_Icc (hV : Continuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ : ProbabilityMeasure ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-M) M) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ, (∀ n, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (ν n : Measure ℝ) ≤ c • volume) ∧
      (∀ n, Integrable V (ν n : Measure ℝ)) ∧ Tendsto ν atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ logarithmicEnergy V (ν n)) atTop (𝓝 (logarithmicEnergy V μ)) := by
  have hεpos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨hνV, hlimV⟩ := integrable_and_tendsto_integral_uniformSmoothing hV hM
  have hνμ := tendsto_uniformSmoothing μ
  refine ⟨fun n ↦ uniformSmoothing ((n : ℝ) + 1)⁻¹ μ,
    fun n ↦ ⟨_, ENNReal.ofReal_ne_top, coe_uniformSmoothing_le (hεpos n) μ⟩, hνV, hνμ, ?_⟩
  -- Lower semicontinuity bounds the lower limit; the upper limit needs finite energy.
  refine tendsto_order.2 ⟨fun y hy ↦ hνμ.eventually
    (lowerSemicontinuous_logarithmicEnergy hV.lowerSemicontinuous μ y hy), fun y hy ↦ ?_⟩
  have hfin : logarithmicEnergy V μ ≠ ⊤ := ne_top_of_lt hy
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M)
    hV.continuousOn
  have hVμ : Integrable V (μ : Measure ℝ) :=
    (integrable_const C).mono' hV.aestronglyMeasurable (hM.mono fun x hx ↦ hC x hx)
  have : NullSingletonClass (μ : Measure ℝ) := nullSingletonClass_of_logarithmicEnergy_ne_top hfin
  have hlogμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hfin
  have hEμ := logarithmicEnergy_eq_integral_sub μ ha hVμ hlogμ (by
    rw [ProbabilityMeasure.toMeasure_prod]; exact Measure.ae_fst_ne_snd_prod _ _)
  rw [ProbabilityMeasure.toMeasure_prod] at hEμ
  have hlim : Tendsto (fun n : ℕ ↦ (((∫ x, V x ∂(uniformSmoothing ((n : ℝ) + 1)⁻¹ μ :
      Measure ℝ)) - ∫ z, Real.log |z.1 - z.2| ∂(μ : Measure ℝ).prod μ : ℝ) : EReal)) atTop
      (𝓝 (logarithmicEnergy V μ)) := by
    rw [hEμ]
    exact (continuous_coe_real_ereal.tendsto _).comp (hlimV.sub_const _)
  filter_upwards [hlim.eventually (gt_mem_nhds hy)] with n hn using
    (logarithmicEnergy_uniformSmoothing_le ha hfin hVμ (hεpos n) (hνV n)).trans_lt hn

/-! ### Truncation to a bounded interval -/

/-- The shifted energy integral of a probability measure `ν` equal to the conditioning of `μ` on
an event `s` is `μ(s)⁻²` times the shifted energy integral of `μ` over `s × s`. -/
private theorem logarithmicEnergy_eq_of_coe_eq_cond {μ ν : ProbabilityMeasure ℝ} {s : Set ℝ}
    (hν : (ν : Measure ℝ) = ProbabilityTheory.cond (μ : Measure ℝ) s) :
    logarithmicEnergy V ν =
      (((((μ : Measure ℝ) s)⁻¹ ^ 2 * ∫⁻ z in s ×ˢ s, (logarithmicEnergyKernel V z -
          ((sInf (range (logarithmicEnergyKernel V))).toReal : EReal)).toENNReal
        ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        ((sInf (range (logarithmicEnergyKernel V))).toReal : EReal)) := by
  rw [logarithmicEnergy_def, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_prod, hν, ProbabilityTheory.cond, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, lintegral_smul_measure, Measure.prod_restrict, ← pow_two,
    smul_eq_mul]

/-- **Recovery sequence of bounded support.** Every probability measure `μ` on `ℝ` is the weak
limit of probability measures `ν n` carried by bounded intervals whose weighted logarithmic
energies converge to that of `μ`: conditionings of `μ` on intervals `[-k, k]`. -/
theorem exists_ae_mem_Icc_tendsto_logarithmicEnergy (μ : ProbabilityMeasure ℝ) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ, (∀ n, ∃ M : ℝ, ∀ᵐ x ∂(ν n : Measure ℝ), x ∈ Icc (-M) M) ∧
      Tendsto ν atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ logarithmicEnergy V (ν n)) atTop (𝓝 (logarithmicEnergy V μ)) := by
  set I : ℕ → Set ℝ := fun k ↦ Icc (-(k : ℝ)) k
  have hImono : Monotone I := fun k l hkl ↦
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hkl)) (Nat.cast_le.2 hkl)
  have hIunion : ⋃ k, I k = univ := eq_univ_of_forall fun x ↦ mem_iUnion.2
    ⟨⌈|x|⌉₊, abs_le.1 (Nat.le_ceil _)⟩
  -- Start the intervals at a radius `k₀` of positive mass.
  obtain ⟨k₀, hk₀⟩ : ∃ k, (μ : Measure ℝ) (I k) ≠ 0 := by
    by_contra! h
    have := measure_iUnion_null h
    rw [hIunion, measure_univ] at this
    exact one_ne_zero this
  set J : ℕ → Set ℝ := fun k ↦ I (k + k₀)
  have hJmono : Monotone J := fun k l hkl ↦ hImono (Nat.add_le_add_right hkl k₀)
  have hJunion : ⋃ k, J k = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hIunion.symm ▸ mem_univ x : x ∈ ⋃ k, I k)
    exact mem_iUnion.2 ⟨k, hImono (Nat.le_add_right k k₀) hk⟩
  have hJ0 (k : ℕ) : (μ : Measure ℝ) (J k) ≠ 0 :=
    fun h ↦ hk₀ (measure_mono_null (hImono (Nat.le_add_left k₀ k)) h)
  set ν : ℕ → ProbabilityMeasure ℝ := fun k ↦ ⟨ProbabilityTheory.cond (μ : Measure ℝ) (J k),
    ProbabilityTheory.cond_isProbabilityMeasure (hJ0 k)⟩
  refine ⟨ν, fun k ↦ ⟨(k + k₀ : ℕ), ProbabilityTheory.ae_cond_mem measurableSet_Icc⟩,
    ProbabilityMeasure.tendsto_of_coe_eq_cond (fun _ ↦ rfl) (fun k ↦ measurableSet_Icc) hJmono
      hJunion, ?_⟩
  -- The masses `μ(J k)` and the energy integrals over `J k × J k` increase to their full values.
  set b : ℝ := (sInf (range (logarithmicEnergyKernel V))).toReal
  set G : ℝ × ℝ → ℝ≥0∞ := fun z ↦ (logarithmicEnergyKernel V z - (b : EReal)).toENNReal
  have hmass : Tendsto (fun k ↦ ((μ : Measure ℝ) (J k))⁻¹) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := (μ : Measure ℝ)) hJmono
    rw [hJunion, measure_univ] at h
    simpa using h.inv
  have hset : Tendsto (fun k ↦ ∫⁻ z in J k ×ˢ J k, G z ∂(μ.prod μ).toMeasure) atTop
      (𝓝 (∫⁻ z, G z ∂(μ.prod μ).toMeasure)) := by
    have h := tendsto_measure_iUnion_atTop (μ := (μ.prod μ).toMeasure.withDensity G)
      (s := fun k ↦ J k ×ˢ J k) fun k l hkl ↦ prod_mono (hJmono hkl) (hJmono hkl)
    rw [iUnion_prod_of_monotone hJmono hJmono, hJunion, univ_prod_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.congr fun k ↦ withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc)
  have h₁ : Tendsto (fun k ↦ ((μ : Measure ℝ) (J k))⁻¹ ^ 2 *
      ∫⁻ z in J k ×ˢ J k, G z ∂(μ.prod μ).toMeasure) atTop
      (𝓝 (∫⁻ z, G z ∂(μ.prod μ).toMeasure)) := by
    simpa using ENNReal.Tendsto.mul (ENNReal.Tendsto.pow (n := 2) hmass) (Or.inl (by simp)) hset
      (Or.inr (by simp))
  rw [logarithmicEnergy_def]
  refine ((EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot b))
    (Or.inr (EReal.coe_ne_top b))).tendsto.comp
      ((continuous_coe_ennreal_ereal.tendsto _ |>.comp h₁).prodMk_nhds tendsto_const_nhds)).congr
    fun k ↦ (logarithmicEnergy_eq_of_coe_eq_cond (ν := ν k) rfl).symm

/-- A lower bound at measures `ν n` passes to their weak limit `μ` once the energies converge. -/
private theorem le_of_tendsto_logarithmicEnergy {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hνμ : Tendsto ν atTop (𝓝 μ))
    (hE : Tendsto (fun n ↦ logarithmicEnergy V (ν n)) atTop (𝓝 (logarithmicEnergy V μ)))
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) {c : ℝ} {L : EReal}
    (h : ∀ n, U ∈ 𝓝 (ν n) → (c : EReal) * logarithmicEnergy V (ν n) ≤ L) :
    (c : EReal) * logarithmicEnergy V μ ≤ L := by
  obtain ⟨W, hWU, hWo, hμW⟩ := mem_nhds_iff.1 hU
  refine le_of_tendsto (EReal.Tendsto.const_mul hE (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))) ?_
  filter_upwards [hνμ (hWo.mem_nhds hμW)] with n hn
  exact h n (mem_of_superset (hWo.mem_nhds hn) hWU)

/-- The local lower bound at a measure carried by a bounded interval. -/
private theorem le_liminf_betaGasWeight_of_mem_nhds_of_ae_mem_Icc (hV : Continuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ : ProbabilityMeasure ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (-M) M) {U : Set (ProbabilityMeasure ℝ)}
    (hU : U ∈ 𝓝 μ) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop := by
  obtain ⟨ν, hνle, hνV, hνμ, hE⟩ := exists_tendsto_logarithmicEnergy_of_ae_mem_Icc hV ha hM
  refine le_of_tendsto_logarithmicEnergy hνμ hE hU fun n hn ↦ ?_
  obtain ⟨c, hc, hle⟩ := hνle n
  exact le_liminf_betaGasWeight_of_mem_nhds hc hle ha (hνV n) hn

/-- **Local large deviation lower bound for the beta gas.** Let `V` be continuous with the
kernel `(V(x) + V(y)) / 2 - log |x - y|` bounded below. Then at every probability measure `μ` on
`ℝ`, every neighbourhood `U` of `μ` satisfies
`liminf N⁻² log ∫_{L_N ∈ U} w ≥ -(β / 2) E_V(μ)` for the unnormalized beta-gas weight `w`
(Anderson–Guionnet–Zeitouni, Theorem 2.6.1, lower bound). The bound at measures with bounded
densities (`TauCeti.Probability.le_liminf_betaGasWeight_of_mem_nhds`) reaches `μ` through
measures of bounded support
(`TauCeti.Probability.exists_ae_mem_Icc_tendsto_logarithmicEnergy`) and their uniform
smoothings, along which the energies converge. -/
theorem le_liminf_betaGasWeight_of_mem_nhds_of_continuous (hV : Continuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ : ProbabilityMeasure ℝ}
    {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop := by
  obtain ⟨ν, hνM, hνμ, hE⟩ :=
    exists_ae_mem_Icc_tendsto_logarithmicEnergy μ
  refine le_of_tendsto_logarithmicEnergy hνμ hE hU fun n hn ↦ ?_
  obtain ⟨M, hM⟩ := hνM n
  exact le_liminf_betaGasWeight_of_mem_nhds_of_ae_mem_Icc hV ha hM hn


/-- **Open-set lower bound.** For a continuous `V` with the kernel
`(V(x) + V(y)) / 2 - log |x - y|` bounded below and `β > 0`, the law of the empirical measure
under the unnormalized beta gas gives a weakly open set `U` of probability measures mass at least
`exp (-(β / 2) N² inf_U E_V)` on the exponential scale `N²`. -/
theorem le_liminf_betaGasWeight_of_isOpen (hV : Continuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hβ : 0 < β)
    {U : Set (ProbabilityMeasure ℝ)} (hU : IsOpen U) :
    ((-(β / 2) : ℝ) : EReal) * ⨅ μ ∈ U, logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
        ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop := by
  set L := liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
    ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
      empiricalMeasureOfFintype U)) atTop
  have hc : -(β / 2) ≠ 0 := by linarith
  have hcancel (x : EReal) :
      (((-(β / 2))⁻¹ : ℝ) : EReal) * (((-(β / 2) : ℝ) : EReal) * x) = x := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc, EReal.coe_one, one_mul]
  have hcancel' (x : EReal) :
      ((-(β / 2) : ℝ) : EReal) * ((((-(β / 2))⁻¹ : ℝ) : EReal) * x) = x := by
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc, EReal.coe_one, one_mul]
  -- Dividing by the negative rate constant turns the local bounds into lower bounds on `E_V`.
  have hinf : (((-(β / 2))⁻¹ : ℝ) : EReal) * L ≤ ⨅ μ ∈ U, logarithmicEnergy V μ :=
    le_iInf₂ fun μ hμ ↦ by
      have h := EReal.mul_le_mul_of_nonpos_right
        (le_liminf_betaGasWeight_of_mem_nhds_of_continuous hV ha (β := β) (hU.mem_nhds hμ))
        (EReal.coe_nonpos.2 (inv_nonpos.2 (by linarith : -(β / 2) ≤ 0)))
      rwa [mul_comm L, mul_comm (((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ),
        hcancel] at h
  have h := EReal.mul_le_mul_of_nonpos_right hinf
    (EReal.coe_nonpos.2 (by linarith : -(β / 2) ≤ 0))
  rwa [mul_comm (⨅ μ ∈ U, logarithmicEnergy V μ), mul_comm ((((-(β / 2))⁻¹ : ℝ) : EReal) * L),
    hcancel'] at h

/-- **Local rate of the unnormalized beta gas, lower limits.** For a continuous `V` with the
kernel `(V(x) + V(y)) / 2 - log |x - y|` bounded below and `exp (-(β / 2) V)` integrable, the
lower exponential rate of the neighbourhoods of `μ` is exactly `-(β / 2) E_V(μ)`. -/
theorem iInf_nhds_liminf_betaGasWeight_eq (hV : Continuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) (μ : ProbabilityMeasure ℝ) :
    ⨅ U ∈ 𝓝 μ, liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop =
      ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ :=
  le_antisymm ((iInf₂_mono fun _ _ ↦ liminf_le_limsup).trans
      (iInf_nhds_limsup_betaGasWeight_le hV.lowerSemicontinuous ha hint μ))
    (le_iInf₂ fun _ hU ↦ le_liminf_betaGasWeight_of_mem_nhds_of_continuous hV ha hU)

/-- **Local rate of the unnormalized beta gas, upper limits.** For a continuous `V` with the
kernel `(V(x) + V(y)) / 2 - log |x - y|` bounded below and `exp (-(β / 2) V)` integrable, the
upper exponential rate of the neighbourhoods of `μ` is exactly `-(β / 2) E_V(μ)`. -/
theorem iInf_nhds_limsup_betaGasWeight_eq (hV : Continuous V) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) (μ : ProbabilityMeasure ℝ) :
    ⨅ U ∈ 𝓝 μ, limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((volume.withDensity fun x ↦ ENNReal.ofReal (betaGasWeight (n + 1) β V x)).map
          empiricalMeasureOfFintype U)) atTop =
      ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ :=
  le_antisymm (iInf_nhds_limsup_betaGasWeight_le hV.lowerSemicontinuous ha hint μ)
    ((iInf_nhds_liminf_betaGasWeight_eq hV ha hint μ).symm.le.trans
      (iInf₂_mono fun _ _ ↦ liminf_le_limsup))

end TauCeti.Probability
