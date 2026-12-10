/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.BetaGas.LogarithmicEnergy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Compact support of logarithmic energy minimizers

Let `f x = V x / 2 - log (1 + |x|)` be the confinement term of the weighted logarithmic energy,
with a real floor `b ≤ f`. A global minimizer `μ` of the energy satisfies
`f x + b ≤ E_V(μ)` for `μ`-almost every `x`. For a lower semicontinuous potential the support of
`μ` therefore lies in the closed sublevel set `{x | f x + b ≤ E_V(μ)}`. The minimal energy is
finite: by the Baire category theorem a lower semicontinuous potential is bounded above on some
interval, and the normalized Lebesgue measure on that interval has finite energy. So when `f`
tends to infinity at infinity the sublevel set is compact, and every minimizer has compact
support.

## Main results

* `TauCeti.Probability.ae_coe_logarithmicConfinement_add_le_of_isMinOn`: the confinement bound
  holds almost everywhere for a minimizer.
* `TauCeti.Probability.support_subset_of_isMinOn_logarithmicEnergy`: the support of a minimizer
  lies in a sublevel set of the confinement term.
* `TauCeti.Probability.exists_logarithmicEnergy_lt_top` and
  `TauCeti.Probability.logarithmicEnergy_lt_top_of_isMinOn`: some probability measure, and hence
  every minimizer, has finite energy.
* `TauCeti.Probability.isCompact_support_of_isMinOn_logarithmicEnergy`: a minimizer for a lower
  semicontinuous confining potential has compact support.

## Implementation notes

The argument compares `μ` with its normalized restriction `ν = μ[|A]` to the sublevel set
`A = {x | f x ≤ M}`. Write `I` for the shifted energy integral of `μ` and `p = μ A`. Off `A × A`
the kernel exceeds `M + b`, while on `A × A` the integral of the kernel against `μ ⊗ μ` is
`p²` times that against `ν ⊗ ν`, which is at least `p² I` by minimality. Hence
`I ≥ p² I + (1 - p²) (M - b)`, which for `p < 1` forces `E_V(μ) ≥ M + b`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
  §2.6.1 and Lemma 2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {V : ℝ → ℝ}

/-- Minimality against the normalized restriction `μ[|A]`: the shifted energy integral of a
minimizer `μ` over `A × A` is at least `μ(A)²` times its shifted energy integral. -/
private theorem mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) (A : Set ℝ) :
    μ.toMeasure A * μ.toMeasure A *
        ∫⁻ z, (logarithmicEnergyKernel V z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure ≤
      ∫⁻ z in A ×ˢ A,
        (logarithmicEnergyKernel V z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
  set p := μ.toMeasure A
  set g : ℝ × ℝ → ℝ≥0∞ := fun z ↦ (logarithmicEnergyKernel V z - (a : EReal)).toENNReal
  rcases eq_or_ne p 0 with hp0 | hp0
  · simp [hp0]
  let ν : ProbabilityMeasure ℝ := ⟨μ.toMeasure[|A], cond_isProbabilityMeasure hp0⟩
  have hle : ∫⁻ z, g z ∂(μ.prod μ).toMeasure ≤ ∫⁻ z, g z ∂(ν.prod ν).toMeasure := by
    have h := isMinOn_iff.mp hμ ν (mem_univ ν)
    rw [logarithmicEnergy_eq_lintegral_sub_add μ ha,
      logarithmicEnergy_eq_lintegral_sub_add ν ha] at h
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp
      ((EReal.addLECancellable_coe _).add_le_add_iff_right.mp h)
  have hprod : (ν.prod ν).toMeasure = p⁻¹ • p⁻¹ • (μ.prod μ).toMeasure.restrict (A ×ˢ A) := by
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod]
    change (μ.toMeasure[|A]).prod (μ.toMeasure[|A]) = _
    rw [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
      Measure.prod_restrict]
  rw [hprod, lintegral_smul_measure, lintegral_smul_measure] at hle
  calc p * p * ∫⁻ z, g z ∂(μ.prod μ).toMeasure
      ≤ p * p * (p⁻¹ * (p⁻¹ * ∫⁻ z in A ×ˢ A, g z ∂(μ.prod μ).toMeasure)) := by
        gcongr
        simpa only [smul_eq_mul] using hle
    _ = (p * p⁻¹) * ((p * p⁻¹) * ∫⁻ z in A ×ˢ A, g z ∂(μ.prod μ).toMeasure) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hp0 (measure_ne_top _ _), one_mul, one_mul]

/-- Off the square of the sublevel set `A = {x | f x ≤ M}` of the confinement term, the kernel
shifted by `2 b` is at least `M - b`, so its integral there is at least `(M - b) (1 - μ(A)²)`. -/
private theorem ofReal_mul_le_setLIntegral_compl_prod (hV : Measurable V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) (μ : ProbabilityMeasure ℝ) (M : ℝ) :
    ENNReal.ofReal (M - b) * (1 - μ.toMeasure {x | logarithmicConfinement V x ≤ M} *
        μ.toMeasure {x | logarithmicConfinement V x ≤ M}) ≤
      ∫⁻ z in ({x | logarithmicConfinement V x ≤ M} ×ˢ {x | logarithmicConfinement V x ≤ M})ᶜ,
        (logarithmicEnergyKernel V z - ((2 * b : ℝ) : EReal)).toENNReal ∂(μ.prod μ).toMeasure := by
  set A := {x | logarithmicConfinement V x ≤ M}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_logarithmicConfinement hV) measurable_const
  have hmeas : (μ.prod μ).toMeasure (A ×ˢ A)ᶜ = 1 - μ.toMeasure A * μ.toMeasure A := by
    rw [prob_compl_eq_one_sub (hA.prod hA), ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
  rw [← hmeas, ← setLIntegral_const]
  refine setLIntegral_mono' (hA.prod hA).compl fun ⟨x, y⟩ hz ↦ ?_
  simp only [mem_compl_iff, mem_prod, A, mem_ofPred_eq, not_and_or, not_le] at hz
  rw [← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_le_toENNReal
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
  refine le_trans ?_ (coe_logarithmicConfinement_add_le_kernel V (x, y))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rcases hz with hx | hy
  · linarith [hb y]
  · linarith [hb x]

/-- A minimizer of the weighted logarithmic energy gives no mass to the region where the
confinement term exceeds `M`, as soon as its energy is below `M + b`. -/
private theorem measure_lt_logarithmicConfinement_eq_zero_of_isMinOn (hV : Measurable V)
    {b : ℝ} (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) {M : ℝ}
    (hM : logarithmicEnergy V μ < ((M + b : ℝ) : EReal)) :
    μ.toMeasure {x | M < logarithmicConfinement V x} = 0 := by
  set A := {x | logarithmicConfinement V x ≤ M}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_logarithmicConfinement hV) measurable_const
  have hcompl : {x | M < logarithmicConfinement V x} = Aᶜ := by
    ext x
    simp [A]
  rw [hcompl]
  by_contra hne
  set p := μ.toMeasure A
  have hp1 : p < 1 := lt_of_le_of_ne prob_le_one fun h ↦
    hne (by rw [prob_compl_eq_one_sub hA, show μ.toMeasure A = 1 from h, tsub_self])
  have ha := coe_two_mul_le_logarithmicEnergyKernel hb
  set g : ℝ × ℝ → ℝ≥0∞ :=
    fun z ↦ (logarithmicEnergyKernel V z - ((2 * b : ℝ) : EReal)).toENNReal
  set I := ∫⁻ z, g z ∂(μ.prod μ).toMeasure
  -- The two parts of the integral force `I ≥ M - b`.
  have hIm : ENNReal.ofReal (M - b) ≤ I := by
    by_contra! hlt
    have hpp : p * p ≤ 1 := mul_le_one' prob_le_one prob_le_one
    have hq : 1 - p * p ≠ 0 :=
      (tsub_pos_of_lt ((mul_le_of_le_one_right' prob_le_one).trans_lt hp1)).ne'
    have h1 : I = p * p * I + I * (1 - p * p) := by
      rw [mul_comm I, ← add_mul, add_tsub_cancel_of_le hpp, one_mul]
    have h2 : I * (1 - p * p) < ENNReal.ofReal (M - b) * (1 - p * p) :=
      ENNReal.mul_lt_mul_left hq (ENNReal.sub_ne_top ENNReal.one_ne_top) hlt
    have h3 : p * p * I + ENNReal.ofReal (M - b) * (1 - p * p) ≤ I :=
      (add_le_add (mul_mul_lintegral_le_setLIntegral_prod_of_isMinOn ha hμ A)
        (ofReal_mul_le_setLIntegral_compl_prod hV hb μ M)).trans
        (lintegral_add_compl g (hA.prod hA)).le
    have hptop : p ≠ ⊤ := measure_ne_top _ _
    have h4 := ENNReal.add_lt_add_left
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hptop hptop) hlt.ne_top) h2
    rw [← h1] at h4
    exact (h4.trans_le h3).false
  apply hM.not_ge
  rw [logarithmicEnergy_eq_lintegral_sub_add μ ha]
  calc ((M + b : ℝ) : EReal) = ((M - b : ℝ) : EReal) + ((2 * b : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
    _ ≤ (ENNReal.ofReal (M - b) : EReal) + ((2 * b : ℝ) : EReal) := by
        gcongr
        rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]
        exact le_max_left _ _
    _ ≤ (I : EReal) + ((2 * b : ℝ) : EReal) := by
        gcongr
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hIm

/-- **Confinement bound for energy minimizers.** If `b` is a real floor for the confinement term
`f x = V x / 2 - log (1 + |x|)`, then a global minimizer `μ` of the weighted logarithmic energy
satisfies `f x + b ≤ E_V(μ)` for `μ`-almost every `x`. -/
theorem ae_coe_logarithmicConfinement_add_le_of_isMinOn (hV : Measurable V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    ∀ᵐ x ∂μ.toMeasure,
      ((logarithmicConfinement V x + b : ℝ) : EReal) ≤ logarithmicEnergy V μ := by
  by_cases htop : logarithmicEnergy V μ = ⊤
  · exact .of_forall fun _ ↦ htop ▸ le_top
  have hbot : logarithmicEnergy V μ ≠ ⊥ :=
    ne_bot_of_le_ne_bot (iInf_logarithmicEnergy_ne_bot V) (iInf_le _ μ)
  set c := (logarithmicEnergy V μ).toReal
  have hc : (c : EReal) = logarithmicEnergy V μ := EReal.coe_toReal htop hbot
  have hn (n : ℕ) : ∀ᵐ x ∂μ.toMeasure,
      logarithmicConfinement V x ≤ c - b + 1 / ((n : ℝ) + 1) := by
    have hM : logarithmicEnergy V μ < ((c - b + 1 / ((n : ℝ) + 1) + b : ℝ) : EReal) := by
      rw [← hc, EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (measure_lt_logarithmicConfinement_eq_zero_of_isMinOn hV hb hμ hM)] with x hx
    simpa using hx
  filter_upwards [ae_all_iff.mpr hn] with x hx
  rw [← hc, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  linarith [hx n]

/-- **The support of an energy minimizer lies in a confinement sublevel set.** For a lower
semicontinuous potential and a real floor `b` for the confinement term `f`, the support of a
global minimizer `μ` of the weighted logarithmic energy lies in the closed set
`{x | f x + b ≤ E_V(μ)}`. -/
theorem support_subset_of_isMinOn_logarithmicEnergy (hV : LowerSemicontinuous V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    μ.toMeasure.support ⊆
      {x | ((logarithmicConfinement V x + b : ℝ) : EReal) ≤ logarithmicEnergy V μ} := by
  have hlsc : LowerSemicontinuous fun x ↦ ((logarithmicConfinement V x + b : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous
      ((lowerSemicontinuous_logarithmicConfinement hV).add lowerSemicontinuous_const)
      EReal.coe_strictMono.monotone
  exact Measure.support_subset_of_isClosed (hlsc.isClosed_preimage _)
    (ae_coe_logarithmicConfinement_add_le_of_isMinOn hV.measurable hb hμ)

/-- A lower semicontinuous potential whose confinement term has a real floor admits a
probability measure of finite weighted logarithmic energy. By the Baire category theorem the
potential is bounded above on some interval, and the normalized Lebesgue measure on that interval
has finite energy. -/
theorem exists_logarithmicEnergy_lt_top (hV : LowerSemicontinuous V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) :
    ∃ μ : ProbabilityMeasure ℝ, logarithmicEnergy V μ < ⊤ := by
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n : ℕ ↦ {y | V y ≤ n}) (fun n ↦ hV.isClosed_preimage (n : ℝ))
    (eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨⌈V y⌉₊, Nat.le_ceil (V y)⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set I := Icc x (x + ε / 2)
  have hVI (y : ℝ) (hy : y ∈ I) : V y ≤ n := by
    refine interior_subset (s := {y | V y ≤ n}) (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hvol : volume I ≠ 0 := by
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have : IsProbabilityMeasure (volume[|I]) :=
    cond_isProbabilityMeasure_of_finite hvol measure_Icc_lt_top.ne
  let μ : ProbabilityMeasure ℝ := ⟨volume[|I], inferInstance⟩
  refine ⟨μ, ?_⟩
  set Q := (volume.restrict I).prod (volume.restrict I)
  have hP : (μ.prod μ).toMeasure = (volume I)⁻¹ • (volume I)⁻¹ • Q := by
    rw [ProbabilityMeasure.toMeasure_prod]
    change (volume[|I]).prod (volume[|I]) = _
    rw [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right]
  have hinv : (volume I)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hvol
  have hint : Integrable (fun z : ℝ × ℝ ↦ |(n : ℝ) - 2 * b| + |Real.log (|z.1 - z.2|)|)
      (μ.prod μ).toMeasure := by
    rw [hP]
    exact (((integrable_const _).add (integrable_log_abs_sub_restrict_Icc_prod _ _ _ _).abs
      ).smul_measure hinv).smul_measure hinv
  have hQ : ∀ᵐ z ∂Q, z ∈ I ×ˢ I ∧ z.1 ≠ z.2 := by
    refine .and ?_ ((measure_eq_zero_iff_ae_notMem.mp (Measure.prod_graph_eq_zero
      (μ := volume.restrict I) (ν := volume.restrict I) measurable_id)).mono
      fun _ hz h ↦ hz h.symm)
    rw [show Q = _ from Measure.prod_restrict I I]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hae : ∀ᵐ z ∂(μ.prod μ).toMeasure, z ∈ I ×ˢ I ∧ z.1 ≠ z.2 := by
    rw [hP]
    exact Measure.ae_smul_measure (Measure.ae_smul_measure hQ _) _
  rw [logarithmicEnergy_eq_lintegral_sub_add μ (coe_two_mul_le_logarithmicEnergyKernel hb)]
  refine EReal.add_lt_top (EReal.coe_ennreal_eq_top_iff.not.mpr ?_) (EReal.coe_ne_top _)
  refine (lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top).ne
  filter_upwards [hae] with ⟨y, w⟩ ⟨⟨hy, hw⟩, hne⟩
  rw [logarithmicEnergyKernel_of_ne V hne, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [hVI y hy, hVI w hw, le_abs_self ((n : ℝ) - 2 * b),
    neg_abs_le (Real.log |y - w|)]

/-- A global minimizer of the weighted logarithmic energy for a lower semicontinuous potential
whose confinement term has a real floor has finite energy. -/
theorem logarithmicEnergy_lt_top_of_isMinOn (hV : LowerSemicontinuous V) {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    logarithmicEnergy V μ < ⊤ := by
  obtain ⟨ν, hν⟩ := exists_logarithmicEnergy_lt_top hV hb
  exact (isMinOn_iff.mp hμ ν (mem_univ ν)).trans_lt hν

/-- **Energy minimizers have compact support** (compare AGZ Lemma 2.6.2). For a lower
semicontinuous potential whose confinement term tends to infinity at infinity, a global minimizer
of the weighted logarithmic energy has compact support. -/
theorem isCompact_support_of_isMinOn_logarithmicEnergy (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    {μ : ProbabilityMeasure ℝ} (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    IsCompact μ.toMeasure.support := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV hconf
  have hb' (x : ℝ) : b ≤ logarithmicConfinement V x := hb (mem_range_self x)
  have hbot : logarithmicEnergy V μ ≠ ⊥ :=
    ne_bot_of_le_ne_bot (iInf_logarithmicEnergy_ne_bot V) (iInf_le _ μ)
  set c := (logarithmicEnergy V μ).toReal
  have hc : (c : EReal) = logarithmicEnergy V μ :=
    EReal.coe_toReal (logarithmicEnergy_lt_top_of_isMinOn hV hb' hμ).ne hbot
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (hconf.eventually_gt_atTop (c - b))
  refine hK.of_isClosed_subset Measure.isClosed_support fun x hx ↦ ?_
  by_contra hxK
  have hlt : c - b < logarithmicConfinement V x := hKs hxK
  have hle := support_subset_of_isMinOn_logarithmicEnergy hV hb' hμ hx
  rw [mem_ofPred_eq, ← hc, EReal.coe_le_coe_iff] at hle
  linarith

end TauCeti.Probability
