/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.Probability.Exchangeability.ConditionallyIID.WeakConvergence
import TauCeti.Probability.LargeDeviations.MethodOfTypes

/-!
# Sanov's theorem for a finite alphabet

Let `μ` be a probability measure on a finite type `α`, and consider the law of the empirical measure
of `n + 1` independent observations with law `μ`: the image of the product measure `μ ^ (n + 1)`
under `empiricalMeasureOfFintype`, a measure on `ProbabilityMeasure α`. This file proves that these
laws satisfy a large deviation principle at speed `n + 1`, with the relative entropy
`ν ↦ klDiv ν μ` as good rate function. The measure `μ` need not charge every letter.

The upper bound holds for *every* set `Γ` of probability measures, not only for closed ones, and it
has a form for each fixed `n`:

  `log P(empirical measure ∈ Γ) ≤ -(n + 1) inf_{ν ∈ Γ} klDiv ν μ + |α| log (n + 2)`.

It is obtained by summing the method-of-types bound over the types in `Γ`, of which there are at
most `(n + 2) ^ |α|`. For the lower bound at `ν` in an open set `G`, a sample from `ν ^ (n + 1)` has
with probability close to `1` a type in `G` that is close to `ν`, and this type charges only letters
charged by `ν`. On such measures the relative entropy is continuous, so the probability under
`μ ^ (n + 1)` of this one type is large enough.

## Main results

* `TauCeti.Probability.isGoodRateFunction_klDiv_of_finite`: relative entropy with respect to a fixed
  finite measure on a finite space is a good rate function.
* `TauCeti.Probability.continuousOn_klDiv_of_finite`: it is continuous on the measures that are
  absolutely continuous with respect to the fixed one.
* `TauCeti.Probability.log_map_empiricalMeasureOfFintype_le`: the upper bound for every set and
  every `n`.
* `TauCeti.Probability.limsup_log_map_empiricalMeasureOfFintype_le`: the asymptotic upper bound for
  every set.
* `TauCeti.Probability.hasLDP_empiricalMeasureOfFintype_of_finite`: Sanov's theorem for a finite
  alphabet.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 2.1.10.
* A. Klenke, *Probability Theory*, 3rd ed., Springer (2020), Theorem 23.13.
-/

public section

open Filter Topology MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Over the samples of size `n`, the empirical measure takes at most `(n + 1) ^ |α|` values, since
it is determined by the counts of the letters. -/
private theorem card_image_empiricalMeasureOfFintype_le [Fintype α]
    [DecidableEq (ProbabilityMeasure α)] {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    (Finset.univ.image (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α)).card ≤
      (Fintype.card κ + 1) ^ Fintype.card α := by
  classical
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  -- The empirical measure factors through the count vector.
  let c : (κ → α) → α → Fin (Fintype.card κ + 1) := fun x a ↦
    ⟨(Finset.univ.filter fun i ↦ x i = a).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have hc : Function.FactorsThrough
      (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) c := fun x y hxy ↦
    empiricalMeasureOfFintype_eq_iff.2 fun a ↦ congrArg Fin.val (congrFun hxy a)
  have himage : Finset.univ.image (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) ⊆
      Finset.univ.image (Function.extend c empiricalMeasureOfFintype
        fun _ ↦ empiricalMeasureOfFintype fun _ : κ ↦ Classical.arbitrary α) := by
    refine Finset.image_subset_iff.2 fun x _ ↦ Finset.mem_image.2 ⟨c x, Finset.mem_univ _, ?_⟩
    exact hc.extend_apply _ x
  exact (Finset.card_le_card himage).trans (Finset.card_image_le.trans (by simp))

/-- **The upper bound in Sanov's theorem for a fixed number of observations.** Let `μ` be a
probability measure on a finite space `α` and `Γ` any set of probability measures on `α`, closed or
not, measurable or not. The law of the empirical measure of `n + 1` independent observations with
law `μ` gives `Γ` a mass of logarithm at most
`-(n + 1) inf_{ν ∈ Γ} klDiv ν μ + |α| log (n + 2)`. -/
theorem log_map_empiricalMeasureOfFintype_le [Fintype α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (Γ : Set (ProbabilityMeasure α)) :
    ENNReal.log ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype Γ) ≤
      -(((n + 1 : ℕ) : ℝ) : EReal) * ((⨅ ν ∈ Γ, klDiv (ν : Measure α) μ : ℝ≥0∞) : EReal) +
        ((Fintype.card α * Real.log (n + 2) : ℝ) : EReal) := by
  classical
  set P := (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype
  set b : EReal := -(((n + 1 : ℕ) : ℝ) : EReal) *
    ((⨅ ν ∈ Γ, klDiv (ν : Measure α) μ : ℝ≥0∞) : EReal)
  set T : Finset (ProbabilityMeasure α) :=
    Finset.univ.image (empiricalMeasureOfFintype : (Fin (n + 1) → α) → ProbabilityMeasure α)
  have hem : Measurable (empiricalMeasureOfFintype : (Fin (n + 1) → α) → ProbabilityMeasure α) :=
    measurable_empiricalMeasureOfFintype
  -- `P` is carried by the finite set `T` of types.
  have hT : P (T : Set (ProbabilityMeasure α))ᶜ = 0 := by
    rw [Measure.map_apply hem T.measurableSet.compl]
    convert measure_empty (μ := Measure.pi fun _ : Fin (n + 1) ↦ μ)
    ext x
    simp [T]
  -- Each type in `Γ` has mass at most `exp b`.
  have hatom (ν) (hν : ν ∈ T.filter (· ∈ Γ)) : P {ν} ≤ EReal.exp b := by
    obtain ⟨hνT, hνΓ⟩ := Finset.mem_filter.1 hν
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hνT
    rw [Measure.map_apply hem (measurableSet_singleton _), ← ENNReal.exp_log
      (Measure.pi (fun _ : Fin (n + 1) ↦ μ) _), EReal.exp_le_exp_iff]
    refine (log_measure_empiricalMeasure_eq μ n y).1.trans ?_
    simp only [b, EReal.neg_mul, EReal.neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hνΓ))
      (by positivity)
  have hcard : ((T.filter (· ∈ Γ)).card : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) ^ Fintype.card α := by
    refine le_trans (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
    exact_mod_cast (card_image_empiricalMeasureOfFintype_le (α := α) (κ := Fin (n + 1))).trans_eq
      (by rw [Fintype.card_fin])
  have hsub : Γ ⊆ (⋃ ν ∈ T.filter (· ∈ Γ), {ν}) ∪ (T : Set (ProbabilityMeasure α))ᶜ := fun ν hν ↦ by
    by_cases h : ν ∈ T
    · exact .inl (by simp [h, hν])
    · exact .inr h
  have hP : P Γ ≤ ((n + 2 : ℕ) : ℝ≥0∞) ^ Fintype.card α * EReal.exp b := by
    calc P Γ ≤ P (⋃ ν ∈ T.filter (· ∈ Γ), {ν}) + P (T : Set (ProbabilityMeasure α))ᶜ :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ∑ ν ∈ T.filter (· ∈ Γ), P {ν} := by
          rw [hT, add_zero]
          exact measure_biUnion_finset_le _ _
      _ ≤ (T.filter (· ∈ Γ)).card * EReal.exp b := by
          simpa using Finset.sum_le_sum hatom
      _ ≤ _ := by gcongr
  refine (ENNReal.log_monotone hP).trans_eq ?_
  have hlog : ENNReal.log ((n + 2 : ℕ) : ℝ≥0∞) = (Real.log (n + 2) : EReal) := by
    rw [ENNReal.log_pos_real (by simp) (by simp), ENNReal.toReal_natCast, Nat.cast_add,
      Nat.cast_ofNat]
  rw [ENNReal.log_mul_add, EReal.log_exp, ENNReal.log_pow, hlog, add_comm, EReal.coe_mul]
  rfl

/-- The scaled logarithmic bounds of the method of types converge to the rate. -/
private theorem tendsto_coe_inv_mul_neg_mul_add (I : EReal) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      (-(((n + 1 : ℕ) : ℝ) : EReal) * I + ((c * Real.log (n + 2) : ℝ) : EReal))) atTop
        (𝓝 (-I)) := by
  have heq (n : ℕ) : (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
      (-(((n + 1 : ℕ) : ℝ) : EReal) * I + ((c * Real.log (n + 2) : ℝ) : EReal)) =
      -I + ((((n + 1 : ℕ) : ℝ)⁻¹ * (c * Real.log (n + 2)) : ℝ) : EReal) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _),
      NNReal.coe_inv, NNReal.coe_natCast, EReal.neg_mul, mul_neg,
      EReal.coe_inv_mul_cancel_left (by positivity), ← EReal.coe_mul]
  simp_rw [heq]
  have hlog : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (c * Real.log (n + 2))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).const_mul c
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, pow_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [show (1 : ℝ) * (n + 2) + -1 = n + 1 by ring]
    ring
  have hadd := (EReal.continuousAt_add (p := (-I, ((0 : ℝ) : EReal))) (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds ((continuous_coe_real_ereal.tendsto 0).comp hlog))
  rw [EReal.coe_zero, add_zero] at hadd
  exact hadd

/-- **The upper bound in Sanov's theorem for a finite alphabet, for every set.** Let `μ` be a
probability measure on a finite space `α` and `Γ` any set of probability measures on `α`. The laws
of the empirical measures of `n + 1` independent observations with law `μ` give `Γ` a mass of upper
exponential rate at most `-inf_{ν ∈ Γ} klDiv ν μ` at speed `n + 1`. No topology on `α` is involved,
and `Γ` need not be closed or measurable. -/
theorem limsup_log_map_empiricalMeasureOfFintype_le [Finite α] (μ : Measure α)
    [IsProbabilityMeasure μ] (Γ : Set (ProbabilityMeasure α)) :
    limsup (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype Γ)) atTop ≤
      -((⨅ ν ∈ Γ, klDiv (ν : Measure α) μ : ℝ≥0∞) : EReal) := by
  have := Fintype.ofFinite α
  refine (limsup_le_limsup (.of_forall fun n ↦ ?_)).trans_eq
    (tendsto_coe_inv_mul_neg_mul_add _ (Fintype.card α)).limsup_eq
  exact mul_le_mul_of_nonneg_left (log_map_empiricalMeasureOfFintype_le μ n Γ) (by positivity)

section Topological

variable [Finite α] [TopologicalSpace α] [DiscreteTopology α]

/-- **Relative entropy is a good rate function on a finite space.** For a finite measure `μ` on a
finite discrete space, `ν ↦ klDiv ν μ` is lower semicontinuous on the compact space of probability
measures. -/
theorem isGoodRateFunction_klDiv_of_finite (μ : Measure α) [IsFiniteMeasure μ] :
    IsGoodRateFunction fun ν : ProbabilityMeasure α ↦ klDiv (ν : Measure α) μ := by
  have : BorelSpace α := ⟨by
    rw [borel_eq_top_of_discrete]
    exact eq_top_iff.2 fun s _ ↦ s.toFinite.measurableSet⟩
  have hlsc : LowerSemicontinuous fun ν : ProbabilityMeasure α ↦ klDiv (ν : Measure α) μ :=
    let μ' : FiniteMeasure α := ⟨μ, inferInstance⟩
    lowerSemicontinuous_klDiv_finiteMeasure.comp
      (ProbabilityMeasure.toFiniteMeasure_continuous.prodMk
        (continuous_const (y := μ')))
  exact ⟨hlsc, fun a _ ↦ (hlsc.isClosed_preimage a).isCompact⟩

/-- On a finite discrete space, relative entropy with respect to `μ` is continuous on the set of
probability measures that are absolutely continuous with respect to `μ`. -/
theorem continuousOn_klDiv_of_finite (μ : Measure α) [IsFiniteMeasure μ] :
    ContinuousOn (fun ν : ProbabilityMeasure α ↦ klDiv (ν : Measure α) μ)
      {ν | (ν : Measure α) ≪ μ} := by
  intro ν _
  refine tendsto_klDiv_of_tendsto_measureReal_singleton self_mem_nhdsWithin fun a ↦ ?_
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_id.mono_left inf_le_left) (by simp)

/-- For `ν` in an open set `G` and `C > klDiv ν μ`, every sufficiently large sample size has a
type in `G` of relative entropy less than `C`. -/
private theorem eventually_exists_empiricalMeasureOfFintype_mem {μ : Measure α} [IsFiniteMeasure μ]
    {G : Set (ProbabilityMeasure α)} (hG : IsOpen G) {ν : ProbabilityMeasure α} (hν : ν ∈ G)
    {C : ℝ≥0∞} (hC : klDiv (ν : Measure α) μ < C) :
    ∀ᶠ n : ℕ in atTop, ∃ y : Fin (n + 1) → α, empiricalMeasureOfFintype y ∈ G ∧
      klDiv (empiricalMeasureOfFintype y : Measure α) μ < C := by
  have hac : (ν : Measure α) ≪ μ := by
    by_contra h
    simp [klDiv_of_not_ac h] at hC
  have hU : {ρ : ProbabilityMeasure α | ρ ∈ G ∧ ((ρ : Measure α) ≪ μ →
      klDiv (ρ : Measure α) μ < C)} ∈ 𝓝 ν :=
    Filter.inter_mem (hG.mem_nhds hν) (eventually_nhdsWithin_iff.1
      ((continuousOn_klDiv_of_finite μ ν hac).eventually_lt_const hC))
  filter_upwards [(tendsto_pi_empiricalMeasureOfFintype_preimage_nhds ν hU).eventually_ne
    one_ne_zero] with n hn
  -- Almost every sample from `ν` contains only letters charged by `ν`.
  have hae : ∀ᵐ y ∂Measure.pi fun _ : Fin (n + 1) ↦ (ν : Measure α),
      ∀ i, (ν : Measure α) {y i} ≠ 0 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ (ν : Measure α)) i
      ).quasiMeasurePreserving.ae (ae_iff_of_countable.2 fun _ h ↦ h)
  obtain ⟨y, ⟨hyG, hyC⟩, hy⟩ := ((frequently_ae_mem_iff.2 hn).and_eventually hae).exists
  refine ⟨y, hyG, hyC (absolutelyContinuous_of_forall_singleton_eq_zero fun a ha ↦ ?_)⟩
  by_contra h
  obtain ⟨i, rfl⟩ := empiricalMeasureOfFintype_pos_iff.1 (pos_iff_ne_zero.2 h)
  exact hy i (hac ha)

/-- **Sanov's theorem for a finite alphabet.** Let `μ` be a probability measure on a finite discrete
space `α`. The laws of the empirical measures of `n + 1` independent observations with law `μ`
satisfy a large deviation principle at speed `n + 1`, with the relative entropy `ν ↦ klDiv ν μ` as
rate function. It is a good rate function by `isGoodRateFunction_klDiv_of_finite`, and the upper
bound holds for every set by `limsup_log_map_empiricalMeasureOfFintype_le`. -/
theorem hasLDP_empiricalMeasureOfFintype_of_finite (μ : Measure α) [IsProbabilityMeasure μ] :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype)
      fun ν : ProbabilityMeasure α ↦ klDiv (ν : Measure α) μ := by
  have := Fintype.ofFinite α
  refine ⟨(isGoodRateFunction_klDiv_of_finite μ).lowerSemicontinuous, fun G hG ↦ ?_,
    fun F _ ↦ limsup_log_map_empiricalMeasureOfFintype_le μ F⟩
  refine TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun ν hν ↦ le_of_not_gt fun hlt ↦ ?_
  -- Choose a real number `r` between the relative entropy and the rate of `G`.
  obtain ⟨r, hr, hrG⟩ := EReal.exists_between_coe_real (EReal.lt_neg_comm.1 hlt)
  have hr0 : 0 ≤ r := by exact_mod_cast (EReal.coe_ennreal_nonneg _).trans hr.le
  have hrC : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = r := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr0]
  rw [← hrC, EReal.coe_ennreal_lt_coe_ennreal_iff] at hr
  refine (EReal.lt_neg_comm.1 hrG).not_ge ?_
  rw [← (tendsto_coe_inv_mul_neg_mul_add r (-Fintype.card α)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_exists_empiricalMeasureOfFintype_mem hG hν hr] with n ⟨y, hyG, hyC⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- The type class of `y` alone has enough mass.
  have hP : Measure.pi (fun _ : Fin (n + 1) ↦ μ)
      {x | empiricalMeasureOfFintype x = empiricalMeasureOfFintype y} ≤
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).map empiricalMeasureOfFintype G :=
    (measure_mono fun x hx ↦ show empiricalMeasureOfFintype x ∈ G from hx ▸ hyG).trans
      (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable G)
  refine le_trans ?_ ((log_measure_empiricalMeasure_eq μ n y).2.trans (ENNReal.log_monotone hP))
  rw [sub_eq_add_neg, ← EReal.coe_neg (Fintype.card α * _), ← neg_mul, ← hrC]
  refine add_le_add_left ?_ _
  rw [EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 hyC.le) (by positivity)

end Topological

end TauCeti.Probability
