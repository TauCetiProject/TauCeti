/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.FreeEnergyLowerBound
public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.UpperBound
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.MeasureTheory.Group.Convolution.UniformSmoothing
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Large deviation lower bounds for beta-gas empirical measures

For `N` particles the beta-gas weight is `w(x) = exp (-(β N / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ| ^ β`.
This file proves the lower-bound half of the large deviation estimates at speed `N²` for the law
of the empirical measure `L_N` under the unnormalized gas (Anderson–Guionnet–Zeitouni,
Theorem 2.6.1). When `V` is continuous and the kernel `(V(x) + V(y)) / 2 - log |x - y|` is
bounded below, every neighbourhood `U` of every probability measure `μ` satisfies

`liminf N⁻² log ∫_{L_N ∈ U} w ≥ -(β / 2) E_V(μ)`,

where `E_V(μ)` (`TauCeti.Probability.logarithmicEnergy`) is the weighted logarithmic energy: the
extended integral against `μ ⊗ μ` of the kernel `(V(x) + V(y)) / 2 - log |x - y|`
(`TauCeti.Probability.logarithmicEnergyKernel`), which is `+∞` on the diagonal. When `V` and
`log |x - y|` are integrable and the diagonal is `μ ⊗ μ`-null, it equals
`∫ V dμ - ∫∫ log |x - y| dμ dμ` (`TauCeti.Probability.logarithmicEnergy_eq_integral_sub`).

At a measure `μ` with a bounded density for which `V` is integrable, the configurations near `μ`
are sampled rather than constructed. Under the product law `μ^⊗N` the empirical measure of the
sample concentrates at `μ`
(`TauCeti.Probability.tendsto_pi_empiricalMeasureOfFintype_preimage_nhds`), so the sets
`A_N = {L_N ∈ U}` have probability tending to one, and Gibbs' lower bound on such sets
(`TauCeti.Probability.le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight`) gives the rate.

A general `μ` is reached by two approximations along which the energy converges; the bound passes
to the limit because every neighbourhood of `μ` is a neighbourhood of the late approximants.
First `μ` is conditioned on `[-k, k]`
(`TauCeti.Probability.exists_ae_mem_Icc_tendsto_logarithmicEnergy`). Then a measure carried by a
bounded interval is smoothed by the uniform law on `[0, ε]`
(`MeasureTheory.ProbabilityMeasure.uniformSmoothing`), which gives density at most `ε⁻¹` and,
since convolution only lowers the logarithmic self-energy
(`MeasureTheory.integral_log_abs_sub_prod_le_conv`), energy at most that of the measure up to
the change of `∫ V`; lower semicontinuity of the energy gives the matching lower limit. The
matching upper bounds are in `TauCeti.Probability.Distributions.BetaGas.LargeDeviation.UpperBound`.

## Main results

* `TauCeti.Probability.le_liminf_setLIntegral_betaGasWeight`: Gibbs' lower bound, in terms of the
  weighted logarithmic energy of a measure with a bounded density, on sets of configurations of
  probability tending to one under its product law.
* `TauCeti.Probability.le_liminf_betaGasWeight_of_mem_nhds`: the local lower bound at a measure
  with a bounded density, in terms of its weighted logarithmic energy.
* `TauCeti.Probability.le_liminf_betaGasWeight_of_mem_nhds_of_continuous`: the local lower bound
  at every probability measure, for continuous `V`.
* `TauCeti.Probability.le_liminf_betaGasWeight_of_isOpen`: the open-set lower bound.
* `TauCeti.Probability.le_liminf_log_betaGasPartitionFunction`: the free-energy lower bound
  `liminf N⁻² log Z_N ≥ -(β / 2) inf E_V` for a continuous potential whose confinement term tends
  to infinity, with `exp (-(β / 2) V)` integrable.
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

/-- **Gibbs' lower bound in energy form.** Let `V` have kernel bounded below and let a probability
measure `μ ≤ c • volume`, for a finite `c`, integrate `V`. If sets `A_N` of configurations of
`N = n + 1` particles have probability tending to one under `μ^⊗N`, then under the unnormalized
beta gas they have liminf rate at speed `N²` at least `-(β / 2) E_V(μ)`. -/
theorem le_liminf_setLIntegral_betaGasWeight {μ : ProbabilityMeasure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hμ : (μ : Measure ℝ) ≤ c • volume) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hV : Integrable V μ)
    {A : ∀ n : ℕ, Set (Fin (n + 1) → ℝ)} (hA : ∀ n, MeasurableSet (A n))
    (hA1 : Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure ℝ)) (A n)) atTop
      (𝓝 1)) :
    ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (∫⁻ x in A n, ENNReal.ofReal (betaGasWeight (n + 1) β V x))) atTop := by
  have : NullSingletonClass (μ : Measure ℝ) :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hμ)
  have hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    exact (measure_eq_zero_iff_ae_notMem.mp
      (Measure.prod_graph_eq_zero (ν := μ.toMeasure) measurable_id)).mono fun _ hz h ↦ hz h.symm
  have hlog := integrable_log_abs_sub_of_le_smul_volume hc hμ ha hV
  rw [logarithmicEnergy_eq_integral_sub μ ha hV hlog hne, ← EReal.coe_mul]
  rw [ProbabilityMeasure.toMeasure_prod] at hlog ⊢
  exact le_liminf_coe_inv_sq_mul_log_setLIntegral_betaGasWeight hc hμ hV hlog hA hA1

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
  set A : ∀ n : ℕ, Set (Fin (n + 1) → ℝ) := fun _ ↦ empiricalMeasureOfFintype ⁻¹' interior U
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (isOpen_interior.preimage continuous_empiricalMeasureOfFintype).measurableSet
  have hA1 := tendsto_pi_empiricalMeasureOfFintype_preimage_nhds μ
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
  refine (le_liminf_setLIntegral_betaGasWeight hc hμ ha hV hA hA1).trans
    (ENNReal.liminf_coe_mul_log_mono (.of_forall fun n ↦ ?_))
  rw [← withDensity_apply _ (hA n)]
  exact (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable _).trans
    (measure_mono interior_subset)

/-! ### Smoothing a measure of bounded support -/

/-- At a measure `μ` of finite energy with `V` integrable, the energy of the uniform smoothing at
a scale `ε > 0` is at most its potential term minus the pair-logarithm integral of `μ`, since
convolution only raises the pair-logarithm integral. -/
private theorem logarithmicEnergy_uniformSmoothing_le {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ : ProbabilityMeasure ℝ}
    (hfin : logarithmicEnergy V μ ≠ ⊤) (hVμ : Integrable V (μ : Measure ℝ)) {ε : ℝ}
    (hε : 0 < ε) (hVε : Integrable V (μ.uniformSmoothing ε : Measure ℝ)) :
    logarithmicEnergy V (μ.uniformSmoothing ε) ≤
      ((∫ x, V x ∂(μ.uniformSmoothing ε : Measure ℝ)) -
        ∫ z, Real.log |z.1 - z.2| ∂(μ : Measure ℝ).prod μ : ℝ) := by
  have : NullSingletonClass (μ : Measure ℝ) := nullSingletonClass_of_logarithmicEnergy_ne_top hfin
  have hle := μ.coe_uniformSmoothing_le hε
  have : NullSingletonClass (μ.uniformSmoothing ε : Measure ℝ) :=
    NullSingletonClass.of_absolutelyContinuous (Measure.absolutelyContinuous_of_le_smul hle)
  have hlogμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hfin
  have hlogν := integrable_log_abs_sub_of_le_smul_volume ENNReal.ofReal_ne_top hle ha hVε
  rw [logarithmicEnergy_eq_integral_sub _ ha hVε hlogν
    (ProbabilityMeasure.ae_fst_ne_snd_prod _ _)]
  rw [ProbabilityMeasure.toMeasure_prod] at hlogμ hlogν ⊢
  rw [ProbabilityMeasure.coe_uniformSmoothing] at hlogν ⊢
  exact EReal.coe_le_coe_iff.2 (sub_le_sub_left (integral_log_abs_sub_prod_le_conv _ hlogμ hlogν) _)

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
  have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  -- The smoothings are carried by `[-M, M + 1]`, where `V` is bounded.
  have hsupp (n : ℕ) : ∀ᵐ x ∂(μ.uniformSmoothing ((n : ℝ) + 1)⁻¹ : Measure ℝ),
      x ∈ Icc (-M) (M + 1) :=
    (μ.ae_mem_Icc_uniformSmoothing hM (hεpos n).le).mono fun _ hx ↦
      Icc_subset_Icc_right (by gcongr; exact inv_le_one_of_one_le₀ (by simp)) hx
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) (M + 1))
    hV.continuousOn
  have hνV (n : ℕ) : Integrable V (μ.uniformSmoothing ((n : ℝ) + 1)⁻¹ : Measure ℝ) :=
    (integrable_const C).mono' hV.aestronglyMeasurable ((hsupp n).mono fun x hx ↦ hC x hx)
  have hlimV := ProbabilityMeasure.tendsto_integral_uniformSmoothing hε μ hV
    (.of_forall fun n ↦ (hsupp n).mono fun x hx ↦ hC x hx)
  have hνμ := ProbabilityMeasure.tendsto_uniformSmoothing hε μ
  refine ⟨fun n ↦ μ.uniformSmoothing ((n : ℝ) + 1)⁻¹,
    fun n ↦ ⟨_, ENNReal.ofReal_ne_top, μ.coe_uniformSmoothing_le (hεpos n)⟩, hνV, hνμ, ?_⟩
  -- Lower semicontinuity bounds the lower limit; the upper limit needs finite energy.
  refine tendsto_order.2 ⟨fun y hy ↦ hνμ.eventually
    (lowerSemicontinuous_logarithmicEnergy hV.lowerSemicontinuous μ y hy), fun y hy ↦ ?_⟩
  have hfin : logarithmicEnergy V μ ≠ ⊤ := ne_top_of_lt hy
  have hVμ : Integrable V (μ : Measure ℝ) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hM]
    exact hV.continuousOn.integrableOn_compact isCompact_Icc
  have : NullSingletonClass (μ : Measure ℝ) := nullSingletonClass_of_logarithmicEnergy_ne_top hfin
  have hlogμ := integrable_log_abs_sub_of_logarithmicEnergy_ne_top ha hVμ hfin
  have hEμ := logarithmicEnergy_eq_integral_sub μ ha hVμ hlogμ
    (ProbabilityMeasure.ae_fst_ne_snd_prod _ _)
  rw [ProbabilityMeasure.toMeasure_prod] at hEμ
  have hlim : Tendsto (fun n : ℕ ↦ (((∫ x, V x ∂(μ.uniformSmoothing ((n : ℝ) + 1)⁻¹ :
      Measure ℝ)) - ∫ z, Real.log |z.1 - z.2| ∂(μ : Measure ℝ).prod μ : ℝ) : EReal)) atTop
      (𝓝 (logarithmicEnergy V μ)) := by
    rw [hEμ]
    exact (continuous_coe_real_ereal.tendsto _).comp (hlimV.sub_const _)
  filter_upwards [hlim.eventually (gt_mem_nhds hy)] with n hn using
    (logarithmicEnergy_uniformSmoothing_le ha hfin hVμ (hεpos n) (hνV n)).trans_lt hn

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
  -- Multiplying by the negative rate constant turns the infimum over `U` into a supremum.
  have h := EReal.coe_mul_iInf_add_coe_of_neg (by linarith : -(β / 2) < 0) 0
    fun μ : {μ // μ ∈ U} ↦ logarithmicEnergy V μ
  simp only [EReal.coe_zero, add_zero] at h
  rw [iInf_subtype', h]
  exact iSup_le fun μ ↦
    le_liminf_betaGasWeight_of_mem_nhds_of_continuous hV ha (hU.mem_nhds μ.property)

/-- **Free-energy lower bound.** For a continuous potential `V` whose confinement term tends to
infinity, with `exp (-(β / 2) V)` integrable, the partition function of `N` particles is at least
`exp (-(β / 2) N² inf E_V)` on the exponential scale `N²`:
`liminf N⁻² log Z_N ≥ -(β / 2) inf E_V`. This is the open-set lower bound of the unnormalized gas
applied to the whole space. -/
theorem le_liminf_log_betaGasPartitionFunction (hV : Continuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ exp (-(β / 2) * V y)) :
    ((-(β / 2) : ℝ) : EReal) * ⨅ μ, logarithmicEnergy V μ ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0) ^ 2)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (betaGasPartitionFunction (n + 1) β V))) atTop := by
  obtain ⟨a, ha⟩ := exists_le_logarithmicEnergyKernel hV.lowerSemicontinuous hconf
  have h := le_liminf_betaGasWeight_of_isOpen hV ha
    (pos_of_integrable_of_le_logarithmicEnergyKernel ha hint) isOpen_univ
  simp only [mem_univ, iInf_pos] at h
  refine h.trans_eq (liminf_congr (.of_forall fun n ↦ ?_))
  rw [map_withDensity_betaGasWeight_univ (integrable_betaGasWeight_of_tendsto_logarithmicConfinement
    hV.lowerSemicontinuous hconf hint (n + 1))]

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
