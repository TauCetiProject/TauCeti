/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Truncation
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Coercivity of the Coulomb and Riesz gas energy

The energy of a probability measure is the lower-truncated integral of the symmetrized kernel
`½ (g(x - y) + V(x) + V(y))` against the square of the measure. A confining field is lower
semicontinuous and bounded below, and satisfies `κₛ g + V → ∞` outside compact sets. Under these
hypotheses the energy has a real lower bound. On a second-countable ambient space it is lower
semicontinuous for weak convergence and its real sublevel sets are compact.
An admissible field additionally has positive capacity on `{V < ⊤}`; normalizing a
suitable restriction gives a probability measure of finite energy, so the infimum is finite and
bounded below by a real constant.

The compactness argument uses coercivity of the pair kernel directly: outside a compact rectangle,
one coordinate is large, and the double integral then bounds the escaping mass. No moment or
absolute-integrability assumption is needed.

## References

* S. Serfaty, *Lectures on Coulomb and Riesz gases*, 2024, arXiv:2407.21194, Remark 2.3 and
  Lemmas 2.4 and 2.6.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, §4.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The one-variable confinement `κₛ g + V` of a gas field. -/
def gasConfinement (s : ℝ) (V : E → EReal) (x : E) : EReal :=
  (gasKernel.kappa s : EReal) * gasKernel s x + V x

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Unfolding formula for the one-variable confinement. -/
theorem gasConfinement_apply (s : ℝ) (V : E → EReal) (x : E) :
    gasConfinement s V x = (gasKernel.kappa s : EReal) * gasKernel s x + V x :=
  (rfl)

/-- The symmetrized pair kernel whose integral is the gas energy. -/
def gasEnergyKernel (s : ℝ) (V : E → EReal) (p : E × E) : EReal :=
  (2⁻¹ : ℝ) * (gasKernel s (p.1 - p.2) + V p.1 + V p.2)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Unfolding formula for the symmetrized pair kernel. -/
theorem gasEnergyKernel_apply (s : ℝ) (V : E → EReal) (p : E × E) :
    gasEnergyKernel s V p =
      (2⁻¹ : ℝ) * (gasKernel s (p.1 - p.2) + V p.1 + V p.2) :=
  (rfl)

/-- The energy of a probability measure, as the infimum of integrals of the kernel truncated
below at a real level. -/
def gasEnergy (s : ℝ) (V : E → EReal) (μ : ProbabilityMeasure E) : EReal :=
  ⨅ a : ℝ, ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a

omit [OpensMeasurableSpace E] in
/-- Unfolding formula for the lower-truncated gas energy. -/
theorem gasEnergy_def (s : ℝ) (V : E → EReal) (μ : ProbabilityMeasure E) :
    gasEnergy s V μ =
      ⨅ a : ℝ, ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal
        ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a :=
  (rfl)

/-- Hypotheses (A1) and (A2): the field is lower semicontinuous and bounded below, and `κₛ g + V`
tends to infinity outside compact sets. -/
structure IsGasConfining (s : ℝ) (V : E → EReal) : Prop where
  lowerSemicontinuous : LowerSemicontinuous V
  bddBelow : ∃ c : ℝ, ∀ x, (c : EReal) ≤ V x
  tendsto_gasConfinement : Tendsto (gasConfinement s V) (cocompact E) (𝓝 ⊤)

/-- A set has positive gas capacity (A3) when a compact subset carries a probability measure
of finite interaction. -/
structure HasPositiveGasCapacity (s : ℝ) (A : Set E) : Prop where
  exists_finite_interaction : ∃ μ : ProbabilityMeasure E, ∃ K : Set E,
    IsCompact K ∧ K ⊆ A ∧ (μ : Measure E) Kᶜ = 0 ∧ gasEnergy s 0 μ < ⊤

omit [OpensMeasurableSpace E] in
/-- Any superset of a set of positive gas capacity has positive gas capacity. -/
theorem HasPositiveGasCapacity.mono {s : ℝ} {A B : Set E}
    (hA : HasPositiveGasCapacity s A) (hAB : A ⊆ B) : HasPositiveGasCapacity s B := by
  obtain ⟨μ, K, hK, hKA, hμK, hμ⟩ := hA.exists_finite_interaction
  exact ⟨μ, K, hK, hKA.trans hAB, hμK, hμ⟩

omit [OpensMeasurableSpace E] in
/-- A set of positive gas capacity is nonempty. -/
theorem HasPositiveGasCapacity.nonempty {s : ℝ} {A : Set E}
    (hA : HasPositiveGasCapacity s A) : A.Nonempty := by
  obtain ⟨μ, K, _, hKA, hμK, _⟩ := hA.exists_finite_interaction
  exact (Filter.nonempty_of_mem (mem_ae_iff.mpr hμK)).mono hKA

omit [OpensMeasurableSpace E] in
/-- For negative exponents, positive gas capacity is equivalent to nonemptiness. -/
theorem hasPositiveGasCapacity_iff_nonempty_of_neg [MeasurableSingletonClass E]
    {s : ℝ} (hs : s < 0) {A : Set E} :
    HasPositiveGasCapacity s A ↔ A.Nonempty := by
  constructor
  · exact HasPositiveGasCapacity.nonempty
  · rintro ⟨x, hx⟩
    let μ := diracProba x
    refine ⟨μ, {x}, isCompact_singleton, singleton_subset_iff.mpr hx, ?_, ?_⟩
    · simp [μ, diracProba]
    · rw [gasEnergy_def]
      apply (iInf_le _ 0).trans_lt
      rw [ProbabilityMeasure.toMeasure_prod μ μ]
      simp only [μ, diracProba, ProbabilityMeasure.coe_mk, Measure.dirac_prod_dirac,
        lintegral_dirac]
      simp [gasEnergyKernel, gasKernel_of_neg hs, Real.zero_rpow (neg_ne_zero.mpr hs.ne)]

/-- A confining field is admissible when `{V < ⊤}` has positive gas capacity (A3). -/
structure IsGasAdmissible (s : ℝ) (V : E → EReal) : Prop extends IsGasConfining s V,
    HasPositiveGasCapacity s {x | V x < ⊤}

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The pair kernel is symmetric. -/
@[simp] theorem gasEnergyKernel_swap (s : ℝ) (V : E → EReal) (p : E × E) :
    gasEnergyKernel s V p.swap = gasEnergyKernel s V p := by
  rcases p with ⟨x, y⟩
  simp only [gasEnergyKernel, Prod.swap_prod_mk]
  rw [← neg_sub x y, gasKernel_neg]
  ac_rfl

omit [OpensMeasurableSpace E] in
/-- Below an almost everywhere real lower bound for the pair kernel, the infimum defining the
energy collapses to the integral at that level. -/
theorem gasEnergy_eq_lintegral_sub_add {s : ℝ} {V : E → EReal} (μ : ProbabilityMeasure E)
    {a : ℝ} (ha : ∀ᵐ p ∂(μ.prod μ).toMeasure, (a : EReal) ≤ gasEnergyKernel s V p) :
    gasEnergy s V μ =
      ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a :=
  iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le ha

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem gasEnergyKernel_le_interaction_add {s : ℝ} {V : E → EReal} {M : ℝ}
    {p : E × E} (hx : V p.1 ≤ M) (hy : V p.2 ≤ M) :
    gasEnergyKernel s V p ≤ gasEnergyKernel s 0 p + M := by
  have hhalf : (0 : EReal) ≤ (2⁻¹ : ℝ) := EReal.coe_nonneg.mpr (by norm_num)
  simp only [gasEnergyKernel, Pi.zero_apply, add_zero]
  calc
    (2⁻¹ : ℝ) * (gasKernel s (p.1 - p.2) + V p.1 + V p.2) ≤
        (2⁻¹ : ℝ) * (gasKernel s (p.1 - p.2) + (M + M : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hhalf
      simpa only [EReal.coe_add, add_assoc] using add_le_add (add_le_add le_rfl hx) hy
    _ = (2⁻¹ : ℝ) * gasKernel s (p.1 - p.2) + M := by
      rw [EReal.coe_add, EReal.left_distrib_of_nonneg_of_ne_top hhalf (EReal.coe_ne_top _)]
      congr 1
      norm_cast
      ring

omit [OpensMeasurableSpace E] in
private theorem lintegral_gasEnergyKernel_cond_le {s : ℝ} {V : E → EReal}
    (μ : ProbabilityMeasure E) (A : Set E) (M : ℝ)
    (hμA : (μ : Measure E) A ≠ 0)
    (hA : ∀ᵐ x ∂(μ : Measure E).restrict A, V x ≤ (M : EReal)) (a : ℝ) :
    let ρ : ProbabilityMeasure E := ⟨ProbabilityTheory.cond (μ : Measure E) A,
      ProbabilityTheory.cond_isProbabilityMeasure hμA⟩
    let C : ℝ≥0∞ := ((μ : Measure E) A)⁻¹ * ((μ : Measure E) A)⁻¹
    (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(ρ.prod ρ).toMeasure) ≤
      C * (∫⁻ p, (gasEnergyKernel s 0 p - a).toENNReal ∂(μ.prod μ).toMeasure) +
        ENNReal.ofReal M := by
  intro ρ C
  have hρprod : (ρ.prod ρ).toMeasure = C •
      ((μ : Measure E).restrict A).prod ((μ : Measure E).restrict A) := by
    rw [ProbabilityMeasure.toMeasure_prod ρ ρ]
    simp only [ρ, C, ProbabilityMeasure.coe_mk, ProbabilityTheory.cond_prod_cond,
      smul_smul]
  have hfield : ∀ᵐ p ∂(ρ.prod ρ).toMeasure, V p.1 ≤ (M : EReal) ∧ V p.2 ≤ (M : EReal) := by
    rw [hρprod]
    exact Measure.ae_smul_measure (Measure.ae_prod_fst_and_snd hA hA) C
  calc
    _ ≤ ∫⁻ p, (gasEnergyKernel s 0 p - a).toENNReal + ENNReal.ofReal M
        ∂(ρ.prod ρ).toMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hfield] with p hp
      have hle := gasEnergyKernel_le_interaction_add (s := s) (V := V) (M := M)
        hp.1 hp.2
      have hsub := EReal.sub_le_sub hle (le_refl (a : EReal))
      rw [← EReal.sub_coe_add_eq_add_sub] at hsub
      exact (EReal.toENNReal_le_toENNReal hsub).trans (by
        simpa only [EReal.real_coe_toENNReal] using
          EReal.toENNReal_add_le (x := gasEnergyKernel s 0 p - a) (y := (M : EReal)))
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        hρprod, Measure.prod_restrict, lintegral_smul_measure, smul_eq_mul,
        ProbabilityMeasure.toMeasure_prod μ μ]
      gcongr
      exact Measure.restrict_le_self

omit [OpensMeasurableSpace E] in
/-- Conditioning a probability measure of finite interaction on a positive-mass set where the
field is bounded above almost everywhere for the restricted measure gives energy below `⊤`. -/
theorem gasEnergy_cond_lt_top {s : ℝ} {V : E → EReal} {μ : ProbabilityMeasure E}
    (hμ : gasEnergy s 0 μ < ⊤) {A : Set E} (hμA : (μ : Measure E) A ≠ 0)
    {M : ℝ} (hA : ∀ᵐ x ∂(μ : Measure E).restrict A, V x ≤ (M : EReal)) :
    let ρ : ProbabilityMeasure E := ⟨ProbabilityTheory.cond (μ : Measure E) A,
      ProbabilityTheory.cond_isProbabilityMeasure hμA⟩
    gasEnergy s V ρ < ⊤ := by
  intro ρ
  rw [gasEnergy] at hμ
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hμ
  have hbound := lintegral_gasEnergyKernel_cond_le (s := s) μ A M hμA hA a
  have hJ : (∫⁻ p, (gasEnergyKernel s 0 p - a).toENNReal ∂(μ.prod μ).toMeasure) ≠ ∞ := by
    simpa only [ne_eq, EReal.add_coe_eq_top_iff, EReal.coe_ennreal_eq_top_iff] using ha.ne
  have hI : (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(ρ.prod ρ).toMeasure) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hμA) (ENNReal.inv_ne_top.mpr hμA)) hJ,
        ENNReal.ofReal_ne_top⟩) hbound
  rw [gasEnergy_def]
  apply (iInf_le _ a).trans_lt
  exact EReal.add_lt_top (EReal.coe_ennreal_eq_top_iff.not.mpr hI)
    (EReal.coe_ne_top a)

omit [OpensMeasurableSpace E] in
/-- Positive capacity of `{V < ⊤}` for a measurable field supplies a probability
measure of energy strictly below `⊤`. -/
theorem HasPositiveGasCapacity.exists_gasEnergy_lt_top {s : ℝ} {V : E → EReal}
    (hcap : HasPositiveGasCapacity s {x | V x < ⊤}) (hV : Measurable V) :
    ∃ μ : ProbabilityMeasure E, gasEnergy s V μ < ⊤ := by
  obtain ⟨μ, K, _, hKV, hμK, hμ⟩ := hcap.exists_finite_interaction
  have hμK1 : (μ : Measure E) K = 1 := by
    rw [measure_congr (ae_eq_univ.mpr hμK), measure_univ]
  have hpos : 0 < (μ : Measure E) {x | V x < ⊤} := by
    calc
      0 < (μ : Measure E) K := by rw [hμK1]; exact zero_lt_one
      _ ≤ _ := measure_mono hKV
  obtain ⟨b, hb, hμb⟩ := (μ : Measure E).exists_lt_lt_measure_setOf_lt
    (β := ERealᵒᵈ) (f := V) (t := (⊤ : EReal)) hpos
  obtain ⟨M, hbM, _⟩ := EReal.exists_between_coe_real hb
  exact ⟨_, gasEnergy_cond_lt_top hμ hμb.ne' (M := M)
    (ae_restrict_of_forall_mem (measurableSet_lt hV measurable_const)
      (fun _ hx ↦ hx.le.trans hbM.le))⟩

omit [OpensMeasurableSpace E] in
/-- An almost sure lower bound of the pair kernel bounds the gas energy from below. -/
theorem le_gasEnergy_of_ae_le {s : ℝ} {V : E → EReal} (μ : ProbabilityMeasure E)
    {c : EReal} (hc : ∀ᵐ p ∂(μ.prod μ).toMeasure, c ≤ gasEnergyKernel s V p) :
    c ≤ gasEnergy s V μ :=
  le_iInf_coe_lintegral_toENNReal_sub_add_of_ae_le hc

omit [OpensMeasurableSpace E] in
/-- A real pair-kernel lower bound gives a uniform real lower bound for the gas energy. -/
theorem exists_le_gasEnergy {s : ℝ} {V : E → EReal}
    (hK : ∃ a : ℝ, ∀ p, (a : EReal) ≤ gasEnergyKernel s V p) :
    ∃ a : ℝ, ∀ μ, (a : EReal) ≤ gasEnergy s V μ := by
  obtain ⟨a, ha⟩ := hK
  exact ⟨a, fun μ ↦ le_gasEnergy_of_ae_le μ (.of_forall ha)⟩

omit [OpensMeasurableSpace E] in
/-- A real pair-kernel lower bound prevents the infimum of the gas energy from being `⊥`. -/
theorem bot_lt_iInf_gasEnergy {s : ℝ} {V : E → EReal}
    (hK : ∃ a : ℝ, ∀ p, (a : EReal) ≤ gasEnergyKernel s V p) :
    ⊥ < ⨅ μ, gasEnergy s V μ := by
  obtain ⟨a, ha⟩ := exists_le_gasEnergy hK
  exact (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot a)).trans_le (le_iInf ha)

omit [OpensMeasurableSpace E] in
/-- Positive capacity of `{V < ⊤}` for a measurable field makes the energy infimum
strictly less than `⊤`. -/
theorem HasPositiveGasCapacity.iInf_gasEnergy_lt_top {s : ℝ} {V : E → EReal}
    (hcap : HasPositiveGasCapacity s {x | V x < ⊤}) (hV : Measurable V) :
    (⨅ μ, gasEnergy s V μ) < ⊤ := by
  obtain ⟨μ, hμ⟩ := hcap.exists_gasEnergy_lt_top hV
  exact (iInf_le (fun ν ↦ gasEnergy s V ν) μ).trans_lt hμ

omit [OpensMeasurableSpace E] in
private theorem lintegral_gasEnergyKernel_sub_le_of_gasEnergy_le {s : ℝ} {V : E → EReal}
    (μ : ProbabilityMeasure E) {a : ℝ}
    (ha : ∀ᵐ p ∂(μ.prod μ).toMeasure, (a : EReal) ≤ gasEnergyKernel s V p)
    {c : ℝ} (hμ : gasEnergy s V μ ≤ (c : EReal)) :
    (∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure) ≤
      ((c - a : ℝ) : EReal).toENNReal := by
  have hle : ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) :
      EReal) ≤ (c - a : ℝ) := by
    rw [EReal.coe_sub]
    apply (EReal.le_sub_iff_add_le (b := (a : EReal)) (c := (c : EReal))
      (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).mpr
    rw [← gasEnergy_eq_lintegral_sub_add μ ha]
    exact hμ
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hle

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Every real sublevel set of a confining field is compact. -/
theorem IsGasConfining.isCompact_sublevel_field {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) (c : ℝ) : IsCompact {x | V x ≤ (c : EReal)} := by
  let A := {x | V x ≤ (c : EReal)}
  have hA : IsClosed A := hV.lowerSemicontinuous.isClosed_preimage c
  -- On a field sublevel, escape from compact sets can only approach the kernel pole.
  have hzero : Tendsto (Subtype.val : A → E) (cocompact A) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := exists_gasKernel_le_of_le_norm (E := E) (s := s) hε
    have hconf := hV.tendsto_gasConfinement.comp hA.isClosedEmbedding_subtypeVal.tendsto_cocompact
    filter_upwards [EReal.tendsto_nhds_top_iff_real.mp hconf (gasKernel.kappa s * M + c)] with x hx
    have hnorm : ‖(x : E)‖ < ε := by
      by_contra hn
      have hle : gasConfinement s V x ≤ ((gasKernel.kappa s * M + c : ℝ) : EReal) := by
        rw [gasConfinement, EReal.coe_add, EReal.coe_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hM x (le_of_not_gt hn))
          (EReal.coe_nonneg.mpr (zero_le_one.trans (gasKernel.one_le_kappa s)))) x.property
      exact (not_lt_of_ge hle) hx
    simpa only [dist_zero_right] using hnorm
  have hcompact := hzero.isCompact_insert_range_of_cocompact continuous_subtypeVal
  rw [Subtype.range_coe] at hcompact
  exact hcompact.of_isClosed_subset hA (subset_insert 0 A)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Confinement of `κₛ g + V` forces the field itself to tend to infinity. -/
theorem IsGasConfining.tendsto_field_cocompact {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : Tendsto V (cocompact E) (𝓝 ⊤) := by
  refine EReal.tendsto_nhds_top_iff_real.mpr fun c ↦ ?_
  filter_upwards [(hV.isCompact_sublevel_field c).compl_mem_cocompact] with x hx
  exact lt_of_not_ge hx

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem half_gasConfinement_add_le_gasEnergyKernel_of_neg {s : ℝ} (hs : s < 0)
    (V : E → EReal) (x y : E) :
    (2⁻¹ : ℝ) * (gasConfinement s V x + gasConfinement s V y) ≤
      gasEnergyKernel s V (x, y) := by
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  calc
    gasConfinement s V x + gasConfinement s V y =
        (gasKernel.kappa s : EReal) * (gasKernel s x + gasKernel s y) + (V x + V y) := by
      simp only [gasConfinement]
      rw [EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr (zero_le_one.trans (gasKernel.one_le_kappa s)))
        (EReal.coe_ne_top _)]
      ac_rfl
    _ ≤ gasKernel s (x - y) + (V x + V y) :=
      add_le_add (kappa_mul_gasKernel_add_le_gasKernel_sub hs x y) le_rfl
    _ = gasKernel s (x - y) + V x + V y := by ac_rfl

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem half_field_add_le_gasEnergyKernel_of_pos {s : ℝ} (hs : 0 < s)
    (V : E → EReal) (x y : E) :
    (2⁻¹ : ℝ) * (V x + V y) ≤ gasEnergyKernel s V (x, y) := by
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  exact add_le_add (le_add_of_nonneg_left (gasKernel_nonneg_of_pos hs (x - y))) le_rfl

end Seminormed

section Normed

variable {E : Type*} [NormedAddGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- A lower semicontinuous field has a lower semicontinuous confinement. -/
theorem lowerSemicontinuous_gasConfinement {s : ℝ} {V : E → EReal}
    (hV : LowerSemicontinuous V) : LowerSemicontinuous (gasConfinement s V) := by
  have hk : 0 < gasKernel.kappa s := lt_of_lt_of_le zero_lt_one (gasKernel.one_le_kappa s)
  exact (LowerSemicontinuous.ereal_const_mul hk.le
    (continuous_gasKernel s).lowerSemicontinuous).ereal_add hV

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The symmetrized pair kernel of a lower semicontinuous field is lower semicontinuous. -/
theorem lowerSemicontinuous_gasEnergyKernel [ContinuousSub E] {s : ℝ} {V : E → EReal}
    (hV : LowerSemicontinuous V) : LowerSemicontinuous (gasEnergyKernel s V) := by
  have hg : LowerSemicontinuous (fun p : E × E ↦ gasKernel s (p.1 - p.2)) :=
    ((continuous_gasKernel s).comp (continuous_fst.sub continuous_snd)).lowerSemicontinuous
  exact LowerSemicontinuous.ereal_const_mul (by norm_num)
    ((hg.ereal_add (hV.comp continuous_fst)).ereal_add (hV.comp continuous_snd))

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The confinement `κₛ g + V` of a confining field has a real lower bound. -/
theorem IsGasConfining.exists_le_gasConfinement {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : ∃ b : ℝ, ∀ x, (b : EReal) ≤ gasConfinement s V x := by
  obtain ⟨c, hc⟩ := hV.bddBelow
  have hbot (x : E) : gasConfinement s V x ≠ ⊥ := by
    rw [gasConfinement, EReal.add_ne_bot_iff]
    have hk : 0 < (gasKernel.kappa s : EReal) :=
      EReal.coe_pos.mpr (lt_of_lt_of_le zero_lt_one (gasKernel.one_le_kappa s))
    refine ⟨?_, ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (hc x)⟩
    rw [EReal.mul_ne_bot]
    simp [hk.le, gasKernel_ne_bot]
  obtain ⟨K, hK, hle⟩ := mem_cocompact.mp
    (EReal.tendsto_nhds_top_iff_real.mp hV.tendsto_gasConfinement 0)
  obtain ⟨b, hb⟩ := LowerSemicontinuousOn.exists_forall_coe_le (K := insert 0 K)
    (hK.insert 0)
    ((lowerSemicontinuous_gasConfinement hV.lowerSemicontinuous).lowerSemicontinuousOn _)
    (fun x _ ↦ hbot x)
  refine ⟨min b 0, fun x ↦ ?_⟩
  rw [show ((min b 0 : ℝ) : EReal) = min (b : EReal) 0 by norm_cast]
  by_cases hx : x ∈ K
  · exact (min_le_left _ _).trans (hb x (mem_insert_of_mem 0 hx))
  · have hx' : (0 : EReal) < gasConfinement s V x := hle hx
    exact (min_le_right _ _).trans hx'.le

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem half_gasConfinement_add_field_sub_log_two_le_gasEnergyKernel_zero
    {V : E → EReal} {x y : E} (hxy : gasKernel 0 x ≤ gasKernel 0 y) :
    (2⁻¹ : ℝ) * (gasConfinement 0 V x + V y - (Real.log 2 : ℝ)) ≤
      gasEnergyKernel 0 V (x, y) := by
  have h := min_gasKernel_sub_log_two_le x y
  rw [min_eq_left hxy] at h
  have heq : gasConfinement 0 V x + V y - (Real.log 2 : ℝ) =
      gasKernel 0 x - (Real.log 2 : ℝ) + V x + V y := by
    simp only [gasConfinement, gasKernel.kappa_of_neg_one_le (show -1 ≤ (0 : ℝ) by norm_num),
      EReal.coe_one, one_mul]
    rw [← EReal.sub_coe_add_eq_add_sub, ← EReal.sub_coe_add_eq_add_sub]
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [add_assoc] using add_le_add h (le_refl (V x + V y)))
    (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem half_gasConfinement_add_const_le_gasEnergyKernel_zero {V : E → EReal}
    {c : ℝ} (hc : ∀ x, (c : EReal) ≤ V x) {x y : E} (hxy : gasKernel 0 x ≤ gasKernel 0 y) :
    (2⁻¹ : ℝ) * (gasConfinement 0 V x + c - (Real.log 2 : ℝ)) ≤
      gasEnergyKernel 0 V (x, y) :=
  (mul_le_mul_of_nonneg_left (EReal.sub_le_sub (add_le_add le_rfl (hc y)) le_rfl)
    (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
    (half_gasConfinement_add_field_sub_log_two_le_gasEnergyKernel_zero hxy)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem half_const_add_field_le_gasEnergyKernel_zero {V : E → EReal}
    {b : ℝ} (hb : ∀ x, (b : EReal) ≤ gasConfinement 0 V x) {x y : E}
    (hxy : gasKernel 0 y ≤ gasKernel 0 x) :
    (2⁻¹ : ℝ) * (b + V x - (Real.log 2 : ℝ)) ≤ gasEnergyKernel 0 V (x, y) := by
  have h := (mul_le_mul_of_nonneg_left (EReal.sub_le_sub (add_le_add (hb y) le_rfl) le_rfl)
    (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
    (half_gasConfinement_add_field_sub_log_two_le_gasEnergyKernel_zero (V := V) (x := y) hxy)
  rw [show (y, x) = (x, y).swap from rfl, gasEnergyKernel_swap] at h
  exact h

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem half_min_le_gasEnergyKernel_zero {V : E → EReal}
    {b c : ℝ} (hb : ∀ x, (b : EReal) ≤ gasConfinement 0 V x)
    (hc : ∀ x, (c : EReal) ≤ V x) (x y : E) :
    (2⁻¹ : ℝ) * (min (gasConfinement 0 V x + c) (b + V x) - (Real.log 2 : ℝ)) ≤
      gasEnergyKernel 0 V (x, y) := by
  rcases le_total (gasKernel 0 x) (gasKernel 0 y) with hxy | hxy
  · exact (mul_le_mul_of_nonneg_left (EReal.sub_le_sub (min_le_left _ _) le_rfl)
      (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
      (half_gasConfinement_add_const_le_gasEnergyKernel_zero hc hxy)
  · exact (mul_le_mul_of_nonneg_left (EReal.sub_le_sub (min_le_right _ _) le_rfl)
      (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
      (half_const_add_field_le_gasEnergyKernel_zero hb hxy)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The pair kernel of a confining field has a real lower bound. -/
theorem IsGasConfining.exists_le_gasEnergyKernel {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : ∃ a : ℝ, ∀ p, (a : EReal) ≤ gasEnergyKernel s V p := by
  obtain ⟨b, hb⟩ := hV.exists_le_gasConfinement
  obtain ⟨c, hc⟩ := hV.bddBelow
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ⟨b, fun ⟨x, y⟩ ↦ ?_⟩
    calc
      (b : EReal) = (2⁻¹ : ℝ) * (b + b) := by norm_cast; ring
      _ ≤ (2⁻¹ : ℝ) * (gasConfinement s V x + gasConfinement s V y) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hb x) (hb y))
          (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      _ ≤ gasEnergyKernel s V (x, y) := half_gasConfinement_add_le_gasEnergyKernel_of_neg hs V x y
  · refine ⟨2⁻¹ * (b + c - Real.log 2), fun ⟨x, y⟩ ↦ ?_⟩
    have hmin : (b + c : EReal) ≤ min (gasConfinement 0 V x + c) (b + V x) :=
      le_min (add_le_add (hb x) le_rfl) (add_le_add le_rfl (hc x))
    calc
      ((2⁻¹ * (b + c - Real.log 2) : ℝ) : EReal) =
          (2⁻¹ : ℝ) * ((b + c : EReal) - (Real.log 2 : ℝ)) := by norm_cast
      _ ≤ (2⁻¹ : ℝ) * (min (gasConfinement 0 V x + c) (b + V x) - (Real.log 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (EReal.sub_le_sub hmin le_rfl)
          (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      _ ≤ gasEnergyKernel 0 V (x, y) := half_min_le_gasEnergyKernel_zero hb hc x y
  · refine ⟨c, fun ⟨x, y⟩ ↦ ?_⟩
    calc
      (c : EReal) = (2⁻¹ : ℝ) * (c + c) := by norm_cast; ring
      _ ≤ (2⁻¹ : ℝ) * (V x + V y) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (hc x) (hc y))
          (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))
      _ ≤ gasEnergyKernel s V (x, y) := half_field_add_le_gasEnergyKernel_of_pos hs V x y

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The pair kernel of a confining field tends to infinity outside compact sets. -/
theorem IsGasConfining.tendsto_gasEnergyKernel_cocompact {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) : Tendsto (gasEnergyKernel s V) (cocompact (E × E)) (𝓝 ⊤) := by
  obtain ⟨b, hb⟩ := hV.exists_le_gasConfinement
  obtain ⟨c, hc⟩ := hV.bddBelow
  have hU : ∃ U : E → EReal, Tendsto U (cocompact E) (𝓝 ⊤) ∧
      ∀ p : E × E, U p.1 ≤ gasEnergyKernel s V p := by
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · refine ⟨fun x ↦ (2⁻¹ : ℝ) * (gasConfinement s V x + b),
        EReal.Tendsto.const_mul_top (by norm_num)
          (EReal.Tendsto.add_const_top hV.tendsto_gasConfinement b), fun ⟨x, y⟩ ↦ ?_⟩
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb y))
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
        (half_gasConfinement_add_le_gasEnergyKernel_of_neg hs V x y)
    · refine ⟨fun x ↦ (2⁻¹ : ℝ) *
          (min (gasConfinement 0 V x + c) (b + V x) - (Real.log 2 : ℝ)), ?_,
        fun ⟨x, y⟩ ↦ half_min_le_gasEnergyKernel_zero hb hc x y⟩
      have hleft : Tendsto (fun x : E ↦ gasConfinement 0 V x + c) (cocompact E) (𝓝 ⊤) :=
        EReal.Tendsto.add_const_top hV.tendsto_gasConfinement c
      have hright : Tendsto (fun x : E ↦ b + V x) (cocompact E) (𝓝 ⊤) := by
        simpa only [add_comm] using EReal.Tendsto.add_const_top hV.tendsto_field_cocompact b
      have hmin : Tendsto (fun x : E ↦ min (gasConfinement 0 V x + c) (b + V x))
          (cocompact E) (𝓝 ⊤) := by simpa using hleft.min hright
      exact EReal.Tendsto.const_mul_top (by norm_num)
        (by simpa only [sub_eq_add_neg, ← EReal.coe_neg] using
          EReal.Tendsto.add_const_top hmin (-Real.log 2))
    · refine ⟨fun x ↦ (2⁻¹ : ℝ) * (V x + c),
        EReal.Tendsto.const_mul_top (by norm_num)
          (EReal.Tendsto.add_const_top hV.tendsto_field_cocompact c), fun ⟨x, y⟩ ↦ ?_⟩
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc y))
        (EReal.coe_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹))).trans
        (half_field_add_le_gasEnergyKernel_of_pos hs V x y)
  obtain ⟨U, hU, hbound⟩ := hU
  rw [← Filter.coprod_cocompact, Filter.coprod, Filter.tendsto_sup]
  constructor
  · exact tendsto_nhds_top_mono' (by
      simpa only [Function.comp_def] using hU.comp (tendsto_comap (f := Prod.fst))) hbound
  · apply tendsto_nhds_top_mono' (by
      simpa only [Function.comp_def] using hU.comp (tendsto_comap (f := Prod.snd))) ?_
    intro p
    have h := hbound p.swap
    rw [gasEnergyKernel_swap] at h
    exact h

/-- A lower semicontinuous field with a real pair-kernel lower bound has lower semicontinuous
gas energy for weak convergence of probability measures. -/
theorem lowerSemicontinuous_gasEnergy [ContinuousSub E] [SecondCountableTopology E]
    {s : ℝ} {V : E → EReal}
    (hV : LowerSemicontinuous V)
    (hK : ∃ a : ℝ, ∀ p, (a : EReal) ≤ gasEnergyKernel s V p) :
    LowerSemicontinuous (gasEnergy s V) := by
  obtain ⟨a, ha⟩ := hK
  rw [show gasEnergy s V = fun μ ↦
      ((∫⁻ p, (gasEnergyKernel s V p - a).toENNReal ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + a
    from funext fun μ ↦ gasEnergy_eq_lintegral_sub_add μ (.of_forall ha)]
  exact lowerSemicontinuous_coe_lintegral_toENNReal_sub_add
    (lowerSemicontinuous_gasEnergyKernel hV)
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)) a

/-- The energy infimum of an admissible field is a real number. -/
theorem IsGasAdmissible.exists_real_iInf_gasEnergy {s : ℝ} {V : E → EReal}
    (hV : IsGasAdmissible s V) : ∃ e : ℝ, (⨅ μ, gasEnergy s V μ) = (e : EReal) := by
  exact ⟨_, (EReal.coe_toReal
    (hV.toHasPositiveGasCapacity.iInf_gasEnergy_lt_top hV.lowerSemicontinuous.measurable).ne
    (bot_lt_iInf_gasEnergy hV.exists_le_gasEnergyKernel).ne').symm⟩

private theorem isTightMeasureSet_setOf_gasEnergy_le [ContinuousSub E]
    [SecondCountableTopology E]
    {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) (c : ℝ) :
    IsTightMeasureSet {ρ : Measure E | ∃ μ : ProbabilityMeasure E,
      gasEnergy s V μ ≤ (c : EReal) ∧ (μ : Measure E) = ρ} := by
  obtain ⟨a, ha⟩ := hV.exists_le_gasEnergyKernel
  let B := ((c - a : ℝ) : EReal).toENNReal
  have hconfK : Tendsto (fun p ↦ gasEnergyKernel s V p - (a : EReal))
      (cocompact (E × E)) (𝓝 ⊤) := by
    simpa only [sub_eq_add_neg, ← EReal.coe_neg] using
      EReal.Tendsto.add_const_top hV.tendsto_gasEnergyKernel_cocompact (-a)
  have hconf : Tendsto (fun p ↦ (gasEnergyKernel s V p - (a : EReal)).toENNReal)
      (cocompact (E × E)) (𝓝 ∞) := by
    simpa only [Function.comp_def, EReal.toENNReal_top] using
      (EReal.continuous_toENNReal.tendsto ⊤).comp hconfK
  have hmeas :=
    ((lowerSemicontinuous_gasEnergyKernel (s := s) hV.lowerSemicontinuous).ereal_sub_toENNReal
      a).measurable
  let S : Set (Measure (E × E)) := {ρ | ∃ μ : ProbabilityMeasure E,
    gasEnergy s V μ ≤ (c : EReal) ∧ (μ.prod μ).toMeasure = ρ}
  have hS : IsTightMeasureSet S := isTightMeasureSet_of_tendsto_of_lintegral_le
    (fun _ _ ↦ hmeas.aemeasurable) hconf (B := B) (by simp [B]) (by
      rintro _ ⟨μ, hμ, rfl⟩
      exact lintegral_gasEnergyKernel_sub_le_of_gasEnergy_le μ (.of_forall ha) hμ)
  apply (hS.map_of_r1Space continuous_fst).subset
  rintro _ ⟨μ, hμ, rfl⟩
  refine ⟨(μ.prod μ).toMeasure, ⟨μ, hμ, rfl⟩, ?_⟩
  simp [ProbabilityMeasure.toMeasure_prod]

end Normed

variable {E : Type*} [NormedAddGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Every real sublevel set of the gas energy is compact for weak convergence. -/
theorem isCompact_sublevel_gasEnergy [ContinuousSub E]
    [SecondCountableTopology E] {s : ℝ} {V : E → EReal}
    (hV : IsGasConfining s V) (c : ℝ) :
    IsCompact {μ : ProbabilityMeasure E | gasEnergy s V μ ≤ (c : EReal)} := by
  let S : Set (ProbabilityMeasure E) := {μ | gasEnergy s V μ ≤ (c : EReal)}
  change IsCompact S
  have hcompact : IsCompact (closure S) := by
    apply isCompact_closure_of_isTightMeasureSet
    simpa only [S, mem_ofPred_eq] using isTightMeasureSet_setOf_gasEnergy_le hV c
  exact hcompact.of_isClosed_subset ((lowerSemicontinuous_gasEnergy hV.lowerSemicontinuous
      hV.exists_le_gasEnergyKernel).isClosed_preimage _)
    subset_closure

end TauCeti
