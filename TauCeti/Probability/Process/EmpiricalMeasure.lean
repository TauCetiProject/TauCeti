/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.SpecificLimits.Cesaro.ENNReal
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Portmanteau
import all Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-!
# Empirical measures of finite families and sequences

This file defines the empirical finite measure `(card κ)⁻¹ ∑ᵢ δ_{x i}` of a family indexed by an
arbitrary finite type (`empiricalFiniteMeasure`), which is the zero measure for an empty family.
For a nonempty index type its underlying measure is a probability measure, packaged as
`empiricalMeasureOfFintype`; as its `κ := Fin (n + 1)` case, `empiricalMeasure` is the empirical
probability measure of the first `n + 1` terms of a sequence. The successor indexing is what
supplies the `Nonempty` instance for the sequence form, so it needs no side condition, and it
matches the shape used in limit theorems. For an orbit `i ↦ f^[i] x`, the underlying measure
agrees with Mathlib's dynamical `MeasureTheory.empiricalMeasure`
(`empiricalMeasure_iterate_toMeasure`), so Mathlib's Birkhoff-average results apply.

There is one construction, not three: the probability measures are *defined* from the finite
measure, and the sequence form as a specialization, so they can never drift apart.

The API covers evaluation, integration, the characteristic function, pushforward, products,
continuity, measurability and finite support.
Values are counted with multiplicity: the empirical measure depends only on the multiset of values,
so it is invariant under reindexing. For samples of size `n` on a finite alphabet `α`,
`card_image_empiricalMeasureOfFintype_le` bounds the number of empirical measures by
`(n + 1) ^ |α|`.
The empirical measure of a concatenation is the average of the
empirical measures of its pieces weighted by their sizes. On a commutative additive group with
jointly measurable addition and an s-finite translation-invariant measure `μ`, the convolution of
the empirical measure with `μ.withDensity g`, for an almost everywhere measurable `g`, has density
the average of the translates of `g` by the sample points. The finite-population form is used by
quantitative sampling arguments and, applied to eigenvalues, defines empirical spectral measures of
matrices. The sequence form is the process-level input to the empirical-measure form of de
Finetti's theorem.

When the empirical measures of a sequence converge weakly to a probability measure, every point of
its support is a cluster point of the sequence (`Filter.Tendsto.mapClusterPt_of_empiricalMeasure`).
So if the limit charges every nonempty open set, the sequence has dense range
(`denseRange_of_tendsto_empiricalMeasure`).
This is how a finite orbit is shown not to be equidistributed for a measure of full support.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Function NNReal

namespace TauCeti

namespace Probability

variable {α Ω E : Type*} [MeasurableSpace α] [MeasurableSpace Ω]


section FiniteFamily

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

/-- The empirical finite measure `(card κ)⁻¹ ∑ᵢ δ_{x i}` of a finite family `x : κ → α`.

Values are counted with multiplicity. For a nonempty index type this is a probability measure, the
one underlying `empiricalMeasureOfFintype`; for an empty family it is the zero measure. -/
def empiricalFiniteMeasure (x : κ → α) : FiniteMeasure α :=
  ⟨∑ i, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i), by
    refine ⟨?_⟩
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp
    · simp [ENNReal.mul_lt_top_iff, Fintype.card_pos]⟩

/-- The measure underlying an empirical finite measure is the normalized sum of its Dirac
masses. -/
@[simp]
theorem empiricalFiniteMeasure_toMeasure (x : κ → α) :
    (empiricalFiniteMeasure x : Measure α) =
      ∑ i, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i) :=
  (rfl)

/-- Scaling the empirical finite measure by the size of the family gives the sum of its Dirac
masses. -/
theorem card_smul_empiricalFiniteMeasure (x : κ → α) :
    ((Fintype.card κ : ℕ) : ℝ≥0∞) • (empiricalFiniteMeasure x : Measure α) =
      ∑ i, Measure.dirac (x i) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  · rw [empiricalFiniteMeasure_toMeasure, ← Finset.smul_sum, smul_smul,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_smul]

/-- The empirical finite measure of an empty family is zero. -/
@[simp]
theorem empiricalFiniteMeasure_of_isEmpty [IsEmpty κ] (x : κ → α) :
    empiricalFiniteMeasure x = 0 :=
  FiniteMeasure.toMeasure_injective (by
    rw [empiricalFiniteMeasure_toMeasure, Finset.univ_eq_empty, Finset.sum_empty,
      FiniteMeasure.toMeasure_zero])

/-- Evaluation of an empirical finite measure on a measurable set is its empirical frequency. -/
theorem empiricalFiniteMeasure_apply {x : κ → α} {s : Set α} (hs : MeasurableSet s) :
    (empiricalFiniteMeasure x : Measure α) s = ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ i, s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [empiricalFiniteMeasure_toMeasure]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs, Finset.mul_sum]

/-- Evaluation of an empirical finite measure on a measurable set is the proportion of the
family lying in it, counted with multiplicity. -/
theorem empiricalFiniteMeasure_apply_eq_card_filter {x : κ → α} {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (empiricalFiniteMeasure x : Measure α) s =
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun i ↦ x i ∈ s).card := by
  rw [empiricalFiniteMeasure_apply hs]
  simp [Set.indicator_apply]

/-- An empirical finite measure is carried by the finite set of values of the family. -/
theorem ae_mem_image_empiricalFiniteMeasure [MeasurableSingletonClass α] [DecidableEq α]
    (x : κ → α) : ∀ᵐ y ∂(empiricalFiniteMeasure x : Measure α), y ∈ Finset.univ.image x := by
  rw [empiricalFiniteMeasure_toMeasure, ae_finsetSum_measure_iff]
  intro i _
  exact Measure.ae_smul_measure (by simp) _

/-- A nonempty family has an empirical probability measure. -/
instance isProbabilityMeasure_empiricalFiniteMeasure [Nonempty κ] (x : κ → α) :
    IsProbabilityMeasure (empiricalFiniteMeasure x : Measure α) := by
  refine ⟨?_⟩
  rw [empiricalFiniteMeasure_apply MeasurableSet.univ]
  have hκ0 : ((Fintype.card κ : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hκtop : ((Fintype.card κ : ℕ) : ℝ≥0∞) ≠ ∞ := by simp
  simpa [mul_comm] using ENNReal.mul_inv_cancel hκ0 hκtop

/-- A nonempty family has an empirical measure of total mass one. -/
@[simp]
theorem mass_empiricalFiniteMeasure [Nonempty κ] (x : κ → α) :
    (empiricalFiniteMeasure x).mass = 1 := by
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, measure_univ, ENNReal.coe_one]

/-- The empirical finite measure depends only on the multiset of values of the family, so two
families with the same values, counted with multiplicity, have the same empirical measure. -/
theorem empiricalFiniteMeasure_eq_of_map_univ_val_eq {x : κ → α} {y : κ' → α}
    (h : (Finset.univ : Finset κ).val.map x = (Finset.univ : Finset κ').val.map y) :
    empiricalFiniteMeasure x = empiricalFiniteMeasure y := by
  have hcard : Fintype.card κ = Fintype.card κ' := by
    simpa using congrArg Multiset.card h
  have hsum : ∑ i, Measure.dirac (x i) = ∑ j, Measure.dirac (y j) := by
    have := congrArg (fun s => (s.map Measure.dirac).sum) h
    simp only [Multiset.map_map, Function.comp_def] at this
    rwa [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  apply FiniteMeasure.toMeasure_injective
  simp only [empiricalFiniteMeasure_toMeasure, ← Finset.smul_sum, hcard, hsum]

/-- Reindexing a family by an equivalence does not change its empirical finite measure. -/
@[simp]
theorem empiricalFiniteMeasure_comp_equiv (e : κ' ≃ κ) (x : κ → α) :
    empiricalFiniteMeasure (x ∘ e) = empiricalFiniteMeasure x := by
  apply FiniteMeasure.toMeasure_injective
  simp only [empiricalFiniteMeasure_toMeasure, Function.comp_apply, Fintype.card_congr e]
  exact e.sum_comp fun i => ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)

/-- The empirical finite measure of a concatenation is the average of the empirical finite
measures of the pieces, weighted by their sizes. -/
theorem empiricalFiniteMeasure_sumElim (x : κ → α) (y : κ' → α) :
    empiricalFiniteMeasure (Sum.elim x y) =
      ((Fintype.card κ : ℝ≥0) / (Fintype.card κ + Fintype.card κ')) • empiricalFiniteMeasure x +
        ((Fintype.card κ' : ℝ≥0) / (Fintype.card κ + Fintype.card κ')) •
          empiricalFiniteMeasure y := by
  apply FiniteMeasure.toMeasure_injective
  rcases eq_or_ne (Fintype.card κ + Fintype.card κ') 0 with hN | hN
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
    have : IsEmpty κ' := Fintype.card_eq_zero_iff.mp (by omega)
    simp
  have hN' : ((Fintype.card κ : ℝ≥0) + Fintype.card κ') ≠ 0 := mod_cast hN
  simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, ENNReal.smul_def,
    div_eq_inv_mul, ← smul_smul, ENNReal.coe_natCast,
    card_smul_empiricalFiniteMeasure]
  rw [empiricalFiniteMeasure_toMeasure, Fintype.card_sum, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.smul_sum, Nat.cast_add, ENNReal.coe_inv hN',
    ENNReal.coe_add, ENNReal.coe_natCast]

/-- Pushing an empirical finite measure forward along a measurable map gives the empirical finite
measure of the image family. -/
@[simp]
theorem map_empiricalFiniteMeasure {β : Type*} [MeasurableSpace β] {f : α → β}
    (hf : Measurable f) (x : κ → α) :
    (empiricalFiniteMeasure x).map f = empiricalFiniteMeasure (f ∘ x) := by
  apply FiniteMeasure.toMeasure_injective
  ext s hs
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply hf hs, empiricalFiniteMeasure_apply (hf hs),
    empiricalFiniteMeasure_apply hs]
  simp only [← Set.indicator_comp_right, Pi.one_comp, Function.comp_apply]

/-- The product of two empirical finite measures is the empirical finite measure of all pairs,
indexed by the product of the two index types. -/
@[simp]
theorem empiricalFiniteMeasure_prod_empiricalFiniteMeasure {β : Type*} [MeasurableSpace β]
    (x : κ → α) (y : κ' → β) :
    (empiricalFiniteMeasure x).prod (empiricalFiniteMeasure y) =
      empiricalFiniteMeasure (fun p : κ × κ' ↦ (x p.1, y p.2)) := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_prod]
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [empiricalFiniteMeasure_apply (hs.prod ht), empiricalFiniteMeasure_apply hs,
    empiricalFiniteMeasure_apply ht, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp), Fintype.sum_prod_type]
  simp only [Set.indicator_prod_one, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Integrating against an empirical finite measure is averaging over the family. -/
theorem integral_empiricalFiniteMeasure [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : κ → α} {f : α → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empiricalFiniteMeasure x : Measure α) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, f (x i) := by
  rw [empiricalFiniteMeasure_toMeasure, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac' f _ hf]
    rw [← Finset.smul_sum]
    congr 1
    rw [ENNReal.toReal_inv]
    norm_cast
  · intro i _
    have : Nonempty κ := ⟨i⟩
    exact (integrable_dirac' hf (by simp)).smul_measure (by simp)

/-- When singletons are measurable, every function belongs to every `Lᵖ` space for the
empirical finite measure of any finite family, including the empty family. -/
theorem memLp_empiricalFiniteMeasure [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (x : κ → α) (f : α → E) (p : ℝ≥0∞) :
    MemLp f p (empiricalFiniteMeasure x : Measure α) := by
  rw [empiricalFiniteMeasure_toMeasure]
  refine Finset.sum_induction _ (fun ν : Measure α ↦ MemLp f p ν)
    (fun _ _ ↦ MemLp.add_measure) memLp_measure_zero
    fun i _ ↦ ?_
  have : Nonempty κ := ⟨i⟩
  exact (memLp_dirac eNorm_lt_top).smul_measure (by simp)

/-- When singletons are measurable, every function is integrable against an empirical finite
measure, since that measure is a finite sum of Dirac masses. -/
theorem integrable_empiricalFiniteMeasure [MeasurableSingletonClass α] [NormedAddCommGroup E]
    {x : κ → α} (f : α → E) : Integrable f (empiricalFiniteMeasure x : Measure α) :=
  memLp_one_iff_integrable.mp (memLp_empiricalFiniteMeasure x f 1)

/-- When singletons are measurable, integrating any function against an empirical finite measure
is averaging over the family; no measurability of the integrand is needed. -/
theorem integral_empiricalFiniteMeasure_of_measurableSingletonClass [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {x : κ → α} (f : α → E) :
    ∫ y, f y ∂(empiricalFiniteMeasure x : Measure α) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, f (x i) := by
  rw [empiricalFiniteMeasure_toMeasure, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac]
    rw [← Finset.smul_sum]
    congr 1
    rw [ENNReal.toReal_inv]
    norm_cast
  · exact integrable_finsetSum_measure.1 (by
      simpa only [empiricalFiniteMeasure_toMeasure] using
        integrable_empiricalFiniteMeasure (x := x) f)

/-- The Lebesgue integral against an empirical finite measure is the average over the family. -/
theorem lintegral_empiricalFiniteMeasure {x : κ → α} {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(empiricalFiniteMeasure x : Measure α) =
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, f (x i) := by
  simp [lintegral_finsetSum_measure, lintegral_dirac' _ hf, Finset.mul_sum]

/-- Empirical finite measures depend measurably on the family. -/
theorem measurable_empiricalFiniteMeasure :
    Measurable (empiricalFiniteMeasure : (κ → α) → FiniteMeasure α) := by
  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp_rw [← empiricalFiniteMeasure_toMeasure, empiricalFiniteMeasure_apply hs]
  fun_prop

/-- Empirical finite measures depend continuously on the family for the weak topology. Colliding
values retain their multiplicities. -/
@[fun_prop]
theorem continuous_empiricalFiniteMeasure [TopologicalSpace α] [OpensMeasurableSpace α] :
    Continuous (empiricalFiniteMeasure : (κ → α) → FiniteMeasure α) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simp_rw [integral_empiricalFiniteMeasure f.continuous.stronglyMeasurable]
  exact (continuous_finsetSum _ fun i _ => f.continuous.comp (continuous_apply i)).const_smul
    ((Fintype.card κ : ℝ)⁻¹)

end FiniteFamily

section Convolution

open Finset

variable {κ G : Type*} [Fintype κ] [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]

/-- The convolution of the empirical measure of `x` with `μ.withDensity g`, for an s-finite,
translation-invariant measure `μ` on a commutative additive group with jointly measurable addition
and an almost everywhere measurable density `g`, has density the average
`(card κ)⁻¹ ∑ᵢ g (t - xᵢ)` of the translates of `g` by the sample points. -/
theorem empiricalFiniteMeasure_conv_withDensity (x : κ → G) {g : G → ℝ≥0∞}
    (hg : AEMeasurable g μ) :
    (empiricalFiniteMeasure x : Measure G) ∗ μ.withDensity g =
      μ.withDensity fun t ↦ ∑ i, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * g (t - x i) := by
  have hgi (i : κ) : AEMeasurable (fun t ↦ g (t - x i)) μ :=
    hg.comp_quasiMeasurePreserving (measurePreserving_sub_right μ (x i)).quasiMeasurePreserving
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_conv hf, lintegral_empiricalFiniteMeasure
      (f := fun y ↦ ∫⁻ z, f (y + z) ∂μ.withDensity g)
      (hf.comp measurable_add).lintegral_prod_right',
    lintegral_withDensity_eq_lintegral_mul₀
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hgi i).const_mul _) hf.aemeasurable]
  simp only [Pi.mul_apply, sum_mul]
  rw [lintegral_finsetSum' (f := fun i a ↦ _ * g (a - x i) * f a) _
      fun i _ ↦ ((hgi i).const_mul _).mul hf.aemeasurable, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg (by fun_prop : Measurable _).aemeasurable]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul'' (f := fun a ↦ g (a - x i) * f a) _ ((hgi i).mul hf.aemeasurable)]
  congr 1
  rw [← lintegral_add_left_eq_self (fun t ↦ g (t - x i) * f t) (x i)]
  simp

end Convolution

section FinitePopulation

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- The empirical probability measure of a nonempty finite population `x : κ → α`.

Its underlying finite measure is `empiricalFiniteMeasure x`. Unlike `empiricalMeasure`, its
population can have an arbitrary nonempty finite index type rather than a natural-number
prefix. -/
def empiricalMeasureOfFintype (x : κ → α) : ProbabilityMeasure α :=
  ⟨empiricalFiniteMeasure x, inferInstance⟩

/-- The finite measure underlying a finite empirical population is its empirical finite
measure. -/
@[simp]
theorem toFiniteMeasure_empiricalMeasureOfFintype (x : κ → α) :
    (empiricalMeasureOfFintype x).toFiniteMeasure = empiricalFiniteMeasure x :=
  (rfl)

/-- The measure underlying a finite empirical population is the measure underlying its
empirical finite measure. -/
theorem empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure (x : κ → α) :
    (empiricalMeasureOfFintype x : Measure α) = (empiricalFiniteMeasure x : Measure α) :=
  (rfl)

/-- The measure underlying a finite empirical population is the normalized sum of its Dirac
masses. -/
@[simp]
theorem empiricalMeasureOfFintype_toMeasure (x : κ → α) :
    (empiricalMeasureOfFintype x : Measure α) =
      ∑ i, ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i) :=
  (rfl)

/-- Evaluation of a finite empirical population on a measurable set is its empirical
frequency. -/
theorem empiricalMeasureOfFintype_apply {x : κ → α} {s : Set α} (hs : MeasurableSet s) :
    (empiricalMeasureOfFintype x : Measure α) s = ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ i, s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, empiricalFiniteMeasure_apply hs]

/-- A finite empirical population charges a set exactly when some member of the population lies
in it. The set need not be measurable. -/
theorem empiricalMeasureOfFintype_pos_iff [MeasurableSingletonClass α] {x : κ → α}
    {s : Set α} :
    0 < (empiricalMeasureOfFintype x : Measure α) s ↔ ∃ i, x i ∈ s := by
  simp [empiricalMeasureOfFintype_toMeasure, Measure.dirac_apply, pos_iff_ne_zero,
    Finset.sum_eq_zero_iff]

/-- Two nonempty finite populations with the same values, counted with multiplicity, have the
same empirical measure. -/
theorem empiricalMeasureOfFintype_eq_of_map_univ_val_eq {κ' : Type*} [Fintype κ'] [Nonempty κ']
    {x : κ → α} {y : κ' → α}
    (h : (Finset.univ : Finset κ).val.map x = (Finset.univ : Finset κ').val.map y) :
    empiricalMeasureOfFintype x = empiricalMeasureOfFintype y := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, toFiniteMeasure_empiricalMeasureOfFintype,
    empiricalFiniteMeasure_eq_of_map_univ_val_eq h]

/-- Over the samples of size `n`, the empirical measure takes at most `(n + 1) ^ |α|` values, since
it is determined by the counts of the letters. -/
theorem card_image_empiricalMeasureOfFintype_le
    [Fintype α] [DecidableEq (ProbabilityMeasure α)] [DecidableEq κ] :
    (Finset.univ.image (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α)).card ≤
      (Fintype.card κ + 1) ^ Fintype.card α := by
  classical
  rcases isEmpty_or_nonempty α with _ | _
  · simp
  -- The empirical measure factors through the count vector.
  let c : (κ → α) → α → Fin (Fintype.card κ + 1) := fun x a ↦
    ⟨(Finset.univ.filter fun i ↦ x i = a).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have hc : Function.FactorsThrough
      (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) c := by
    intro x y hxy
    refine empiricalMeasureOfFintype_eq_of_map_univ_val_eq (Multiset.ext.2 fun a ↦ ?_)
    simpa [c, Multiset.count_map, Finset.card_def, Finset.filter_val, eq_comm] using
      congrArg Fin.val (congrFun hxy a)
  have himage : Finset.univ.image (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) ⊆
      Finset.univ.image (Function.extend c empiricalMeasureOfFintype
        fun _ ↦ empiricalMeasureOfFintype fun _ : κ ↦ Classical.arbitrary α) := by
    refine Finset.image_subset_iff.2 fun x _ ↦ Finset.mem_image.2 ⟨c x, Finset.mem_univ _, ?_⟩
    exact hc.extend_apply _ x
  exact (Finset.card_le_card himage).trans (Finset.card_image_le.trans (by simp))

/-- Reindexing a finite population by an equivalence does not change its empirical measure. -/
@[simp]
theorem empiricalMeasureOfFintype_comp_equiv {κ' : Type*} [Fintype κ'] [Nonempty κ']
    (e : κ' ≃ κ) (x : κ → α) :
    empiricalMeasureOfFintype (x ∘ e) = empiricalMeasureOfFintype x := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, toFiniteMeasure_empiricalMeasureOfFintype,
    empiricalFiniteMeasure_comp_equiv]

/-- Pushing a finite empirical population forward along a measurable map gives the empirical
measure of the image population. -/
@[simp]
theorem map_empiricalMeasureOfFintype {β : Type*} [MeasurableSpace β] {f : α → β}
    (hf : Measurable f) (x : κ → α) :
    (empiricalMeasureOfFintype x).map f = empiricalMeasureOfFintype (f ∘ x) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, toFiniteMeasure_empiricalMeasureOfFintype,
    ← map_empiricalFiniteMeasure hf, FiniteMeasure.toMeasure_map]

/-- On a discrete finite index type, a finite empirical population is the pushforward of the
uniform law on its indices. -/
theorem empiricalMeasureOfFintype_eq_map_uniformOn [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (x : κ → α) :
    (empiricalMeasureOfFintype x : Measure α) =
      (ProbabilityTheory.uniformOn (Set.univ : Set κ)).map x := by
  ext s hs
  classical
  have hpreimage :
      x ⁻¹' s = (Finset.univ.filter fun i => x i ∈ s : Finset κ) := by
    ext i
    simp
  rw [empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure,
    empiricalFiniteMeasure_apply_eq_card_filter hs,
    Measure.map_apply (measurable_of_countable x) hs, ProbabilityTheory.uniformOn_univ,
    hpreimage, Measure.count_apply_finset, ENNReal.div_eq_inv_mul]

/-- Integrating against a finite empirical population is averaging over its values. -/
theorem integral_empiricalMeasureOfFintype [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {x : κ → α} {f : α → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empiricalMeasureOfFintype x : Measure α) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, f (x i) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, integral_empiricalFiniteMeasure hf]

/-- When singletons are measurable, integrating any function against a finite empirical population
is averaging over its values; no measurability of the integrand is needed. -/
theorem integral_empiricalMeasureOfFintype_of_measurableSingletonClass [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {x : κ → α} (f : α → E) :
    ∫ y, f y ∂(empiricalMeasureOfFintype x : Measure α) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, f (x i) := by
  rw [empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]

/-- The Lebesgue integral against a finite empirical population is the average of the values. -/
theorem lintegral_empiricalMeasureOfFintype {x : κ → α} {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(empiricalMeasureOfFintype x : Measure α) =
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, f (x i) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    toFiniteMeasure_empiricalMeasureOfFintype, lintegral_empiricalFiniteMeasure hf]

/-- Finite empirical probability measures depend continuously on the population for the weak
topology. Colliding values retain their multiplicities. -/
@[fun_prop]
theorem continuous_empiricalMeasureOfFintype [TopologicalSpace α] [OpensMeasurableSpace α] :
    Continuous (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) := by
  -- The weak topology on probability measures is induced from the one on finite measures.
  refine (ProbabilityMeasure.toFiniteMeasure_isEmbedding α).continuous_iff.mpr ?_
  simpa only [Function.comp_def, toFiniteMeasure_empiricalMeasureOfFintype] using
    continuous_empiricalFiniteMeasure

/-- Finite empirical distributions depend measurably on the population. -/
theorem measurable_empiricalMeasureOfFintype :
    Measurable (empiricalMeasureOfFintype : (κ → α) → ProbabilityMeasure α) :=
  (measurable_subtypeVal.comp measurable_empiricalFiniteMeasure).subtype_mk

/-- A finite empirical population is concentrated on the finite set of its values. -/
theorem exists_finset_ae_mem_empiricalMeasureOfFintype [MeasurableSingletonClass α]
    (x : κ → α) :
    ∃ s : Finset α, ∀ᵐ y ∂(empiricalMeasureOfFintype x : Measure α), y ∈ s := by
  classical
  refine ⟨Finset.univ.image x, ?_⟩
  rw [empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]
  exact ae_mem_image_empiricalFiniteMeasure x

/-- When singletons are measurable, every map is almost everywhere measurable for a finite
empirical population, which is a finite sum of Dirac masses. -/
@[fun_prop]
theorem aemeasurable_empiricalMeasureOfFintype [MeasurableSingletonClass α] {β : Type*}
    [MeasurableSpace β] (x : κ → α) (f : α → β) :
    AEMeasurable f (empiricalMeasureOfFintype x : Measure α) := by
  rw [empiricalMeasureOfFintype_toMeasure, ← Measure.sum_fintype]
  exact aemeasurable_sum_measure_iff.2 fun _ ↦ aemeasurable_dirac.smul_measure _

/-- When singletons are measurable, every function belongs to every `Lᵖ` space for the
empirical probability measure of a finite family. -/
theorem memLp_empiricalMeasureOfFintype [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (x : κ → α) (f : α → E) (p : ℝ≥0∞) :
    MemLp f p (empiricalMeasureOfFintype x : Measure α) := by
  rw [empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]
  exact memLp_empiricalFiniteMeasure x f p

/-- When singletons are measurable, pushing a finite empirical population forward along any map,
measurable or not, gives the empirical measure of the image population. -/
theorem map_empiricalMeasureOfFintype_of_measurableSingletonClass [MeasurableSingletonClass α]
    {β : Type*} [MeasurableSpace β] (f : α → β) (x : κ → α) :
    (empiricalMeasureOfFintype x : Measure α).map f =
      (empiricalMeasureOfFintype (f ∘ x) : Measure β) := by
  have hf := aemeasurable_empiricalMeasureOfFintype x f
  rw [empiricalMeasureOfFintype_toMeasure] at hf ⊢
  rw [empiricalMeasureOfFintype_toMeasure, Measure.map_finset_sum hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- `f` agrees with the constant `f (x i)` almost everywhere for `δ_{x i}`
  rw [Measure.map_smul (R := ℝ≥0∞) _ aemeasurable_dirac, Measure.map_congr (ae_eq_dirac f)]
  simp [← Function.const_def]


/-- With measurable singletons, a finite empirical population gives each value its frequency in
the population. -/
theorem empiricalMeasureOfFintype_singleton [MeasurableSingletonClass α] [DecidableEq α]
    (x : κ → α) (a : α) :
    (empiricalMeasureOfFintype x : Measure α) {a} =
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun i ↦ x i = a).card := by
  rw [empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure,
    empiricalFiniteMeasure_apply_eq_card_filter (measurableSet_singleton a)]
  simp only [Set.mem_singleton_iff]

/-- With measurable singletons, two finite populations indexed by the same type have the same
empirical measure exactly when every value occurs equally often in both. -/
theorem empiricalMeasureOfFintype_eq_iff [MeasurableSingletonClass α] [DecidableEq α]
    {x y : κ → α} :
    empiricalMeasureOfFintype x = empiricalMeasureOfFintype y ↔
      ∀ a, (Finset.univ.filter fun i ↦ x i = a).card =
        (Finset.univ.filter fun i ↦ y i = a).card := by
  refine ⟨fun h a ↦ ?_, fun h ↦ empiricalMeasureOfFintype_eq_of_map_univ_val_eq
    (Multiset.ext.2 fun a ↦ ?_)⟩
  · have h1 := congrArg (fun P : ProbabilityMeasure α ↦ (P : Measure α) {a}) h
    simp only [empiricalMeasureOfFintype_singleton] at h1
    exact_mod_cast (ENNReal.mul_right_inj (by simp) (by simp)).1 h1
  · simpa [Multiset.count_map, Finset.card_def, Finset.filter_val, eq_comm] using h a

end FinitePopulation

/-- The empirical probability measure of the first `n + 1` terms of a sequence.

This is the `κ := Fin (n + 1)` case of `empiricalMeasureOfFintype`; the successor indexing is what
supplies the `Nonempty` instance, so no side condition is needed. -/
def empiricalMeasure (x : ℕ → α) (n : ℕ) : ProbabilityMeasure α :=
  empiricalMeasureOfFintype (fun i : Fin (n + 1) => x i)

/-- The finite measure underlying the empirical measure of the first `n + 1` terms of a sequence is
the empirical finite measure of those terms. -/
@[simp]
theorem toFiniteMeasure_empiricalMeasure (x : ℕ → α) (n : ℕ) :
    (empiricalMeasure x n).toFiniteMeasure =
      empiricalFiniteMeasure (fun i : Fin (n + 1) => x i) := by
  rw [empiricalMeasure]
  exact toFiniteMeasure_empiricalMeasureOfFintype _

/-- The measure underlying the empirical measure of the first `n + 1` terms of a sequence is the
measure underlying the empirical finite measure of those terms. -/
theorem empiricalMeasure_toMeasure_eq_empiricalFiniteMeasure (x : ℕ → α) (n : ℕ) :
    (empiricalMeasure x n : Measure α) =
      (empiricalFiniteMeasure (fun i : Fin (n + 1) => x i) : Measure α) :=
  (rfl)

/-- Pushing the empirical measure of a sequence forward along a measurable map gives the empirical
measure of the image sequence. -/
@[simp]
theorem map_empiricalMeasure {β : Type*} [MeasurableSpace β] {f : α → β} (hf : Measurable f)
    (x : ℕ → α) (n : ℕ) : (empiricalMeasure x n).map f = empiricalMeasure (f ∘ x) n :=
  map_empiricalMeasureOfFintype hf _

/-- The empirical measure of the first `n + 1` terms of a sequence is the empirical measure of
the finite population of those terms. -/
theorem empiricalMeasure_eq_empiricalMeasureOfFintype (x : ℕ → α) (n : ℕ) :
    empiricalMeasure x n = empiricalMeasureOfFintype (fun i : Fin (n + 1) => x i) :=
  (rfl)

/-- The measure underlying an empirical measure is the uniform finite sum of Dirac measures. -/
@[simp]
theorem empiricalMeasure_toMeasure (x : ℕ → α) (n : ℕ) : (empiricalMeasure x n : Measure α) =
      ∑ i ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) := by
  rw [empiricalMeasure, empiricalMeasureOfFintype_toMeasure]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range
    (fun i => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (n + 1)

/-- The measure underlying the sequence empirical measure of the first `n + 1` iterates of
`f` at `x` equals Mathlib's dynamical empirical measure. -/
@[simp high]
theorem empiricalMeasure_iterate_toMeasure (f : α → α) (x : α) (n : ℕ) :
    (empiricalMeasure (fun i ↦ f^[i] x) n : Measure α) =
      MeasureTheory.empiricalMeasure f x n := by
  rw [empiricalMeasure_toMeasure, MeasureTheory.empiricalMeasure,
    birkhoffAverage, birkhoffSum, Finset.smul_sum]
  have hn : ((n + 1 : ℕ) : NNReal) ≠ 0 := by positivity
  simp only [ENNReal.smul_def, ENNReal.coe_inv hn, ENNReal.coe_natCast]

/-- An empirical measure is concentrated on a finite set. -/
theorem exists_finset_ae_mem_empiricalMeasure [MeasurableSingletonClass α]
    (x : ℕ → α) (n : ℕ) :
    ∃ s : Finset α, ∀ᵐ y ∂(empiricalMeasure x n : Measure α), y ∈ s :=
  exists_finset_ae_mem_empiricalMeasureOfFintype _

/-- Evaluation of an empirical measure on a measurable set is its empirical frequency. -/
theorem empiricalMeasure_apply {x : ℕ → α} {n : ℕ} {s : Set α} (hs : MeasurableSet s) :
    (empiricalMeasure x n : Measure α) s = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), s.indicator (1 : α → ℝ≥0∞) (x i) := by
  rw [empiricalMeasure, empiricalMeasureOfFintype_apply hs, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => s.indicator (1 : α → ℝ≥0∞) (x i))]

/-- The real-valued form of `empiricalMeasure_apply`. -/
theorem empiricalMeasure_apply_toReal {x : ℕ → α} {n : ℕ} {s : Set α} (hs : MeasurableSet s) :
    ((empiricalMeasure x n : Measure α) s).toReal = ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), s.indicator (1 : α → ℝ) (x i) := by
  rw [empiricalMeasure_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  · rw [ENNReal.toReal_natCast, ENNReal.toReal_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hxi : x i ∈ s <;> simp [hxi]
    · intro i _
      by_cases hxi : x i ∈ s <;> simp [hxi]

/-- The real-valued mass of a measurable set under an empirical measure is the proportion of the
first `n + 1` terms lying in it, counted with multiplicity. -/
theorem empiricalMeasure_real_apply_eq_card_filter {x : ℕ → α} {n : ℕ} {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (empiricalMeasure x n : Measure α).real s =
      ((Finset.range (n + 1)).filter fun i ↦ x i ∈ s).card / (n + 1 : ℝ) := by
  rw [measureReal_def, empiricalMeasure_apply_toReal hs, inv_mul_eq_div, Nat.cast_add_one]
  simp [Set.indicator_apply, Finset.sum_boole]

omit [MeasurableSpace Ω] in
/-- Evaluation of a path's empirical measure, written as indicators on the sample space. -/
theorem empiricalMeasure_process_apply_toReal {X : ℕ → Ω → α} {ω : Ω} {n : ℕ}
    {s : Set α} (hs : MeasurableSet s) :
    ((empiricalMeasure (fun i => X i ω) n : Measure α) s).toReal = ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), (X i ⁻¹' s).indicator (1 : Ω → ℝ) ω := by
  rw [empiricalMeasure_apply_toReal hs]
  refine congrArg (fun z : ℝ => ((n + 1 : ℕ) : ℝ)⁻¹ * z) ?_
  apply Finset.sum_congr rfl
  intro i _
  by_cases hxi : X i ω ∈ s <;> simp [hxi]

/-- Integrating against an empirical measure is averaging over the sampled values. -/
theorem integral_empiricalMeasure [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → α} {n : ℕ} {f : α → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empiricalMeasure x n : Measure α) =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), f (x i) := by
  rw [empiricalMeasure, integral_empiricalMeasureOfFintype hf, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => f (x i))]

/-- The characteristic function of the empirical measure of the first `n + 1` terms of a real
sequence is the average of the exponentials `exp (i t x_k)`. -/
theorem charFun_empiricalMeasure (x : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    charFun (empiricalMeasure x n : Measure ℝ) t =
      (∑ i ∈ Finset.range (n + 1), Complex.exp (t * x i * Complex.I)) / (n + 1 : ℂ) := by
  rw [charFun_apply_real, integral_empiricalMeasure (by fun_prop : Continuous fun y : ℝ ↦
    Complex.exp (t * y * Complex.I)).stronglyMeasurable]
  simp [Complex.real_smul, div_eq_inv_mul]

/-- Integrating against the uniform probability measure on `{1, …, m + 1}` is averaging the values
at `1, …, m + 1`. -/
theorem integral_empiricalMeasure_add_one [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (f : ℕ → E) :
    ∫ n, f n ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      (m + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (m + 1), f (k + 1) := by
  rw [integral_empiricalMeasure .of_discrete, Nat.cast_add_one]

/-- When singletons are measurable, every function is integrable against an empirical measure. -/
theorem integrable_empiricalMeasure [MeasurableSingletonClass α] [NormedAddCommGroup E]
    {x : ℕ → α} {n : ℕ} (f : α → E) : Integrable f (empiricalMeasure x n : Measure α) := by
  rw [empiricalMeasure_toMeasure_eq_empiricalFiniteMeasure]
  exact integrable_empiricalFiniteMeasure f

/-- The Lebesgue integral against an empirical measure is the average of the sampled values. -/
theorem lintegral_empiricalMeasure {x : ℕ → α} {n : ℕ} {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(empiricalMeasure x n : Measure α) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ Finset.range (n + 1), f (x i) := by
  rw [empiricalMeasure, lintegral_empiricalMeasureOfFintype hf, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => f (x i))]

/-- Empirical measures depend measurably on a sequence of measurable observations. -/
theorem measurable_empiricalMeasure {X : ℕ → Ω → α}
    (n : ℕ) (hX : ∀ i ∈ Finset.range (n + 1), Measurable (X i)) :
    Measurable fun ω => empiricalMeasure (fun i => X i ω) n := by
  simp only [empiricalMeasure]
  exact measurable_empiricalMeasureOfFintype.comp <|
    .of_eval fun i : Fin (n + 1) => hX i (Finset.mem_range.2 i.isLt)

/-- The `n`-th empirical measure gives no mass to a measurable set that contains none of the
terms `x 0, …, x n`. -/
theorem empiricalMeasure_apply_eq_zero {x : ℕ → α} {n : ℕ} {s : Set α} (hs : MeasurableSet s)
    (hx : ∀ i ≤ n, x i ∉ s) : (empiricalMeasure x n : Measure α) s = 0 := by
  rw [empiricalMeasure_apply hs]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => ?_)
  simp [hx i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-- **Equidistribution reaches the support.** If the empirical measures of a sequence converge
weakly to a probability measure `μ`, every point of the support of `μ` is a cluster point of the
sequence: each of its neighbourhoods contains infinitely many terms.

Adapted from LML (https://github.com/anhhuyalex/LML at commit
f5adb9c714b7b0527d02aa8de8c77786ab12a332, Apache 2.0), file
`LeanMachineLearning/ForMathlib/Probability/EmpiricalConvergence.lean`
(`MeasureTheory.mapClusterPt_of_tendsto_empiricalMeasure`). -/
theorem _root_.Filter.Tendsto.mapClusterPt_of_empiricalMeasure [TopologicalSpace α]
    [OpensMeasurableSpace α] [HasOuterApproxClosed α] {x : ℕ → α} {μ : ProbabilityMeasure α}
    (h : Filter.Tendsto (empiricalMeasure x) Filter.atTop (nhds μ)) {p : α}
    (hp : p ∈ (μ : Measure α).support) : MapClusterPt p Filter.atTop x := by
  refine mapClusterPt_iff_frequently.2 fun U hU ↦ by_contra fun hfreq ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.1 hfreq)
  -- Only the first `N` terms lie in the open set `interior U`, so the indicators of its visits
  -- vanish eventually and their Cesàro means, the empirical masses, tend to zero.
  have hV : IsOpen (interior U) := isOpen_interior
  have hu : Filter.Tendsto (fun k ↦ (interior U).indicator (1 : α → ℝ≥0∞) (x k)) Filter.atTop
      (nhds 0) :=
    tendsto_const_nhds.congr' <| Filter.eventually_atTop.2 ⟨N, fun k hk ↦
      (Set.indicator_of_notMem (fun hmem ↦ hN k hk (interior_subset hmem)) _).symm⟩
  have hzero : Filter.Tendsto (fun n ↦ (empiricalMeasure x n : Measure α) (interior U))
      Filter.atTop (nhds 0) := by
    have h := (ENNReal.tendsto_sum_range_div_of_tendsto (fun k ↦ by
      by_cases hk : x k ∈ interior U <;> simp [hk]) hu).comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, empiricalMeasure_apply hV.measurableSet,
      ENNReal.div_eq_inv_mul] using h
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hV
  rw [hzero.liminf_eq] at hle
  exact ((μ : Measure α).mem_support_iff_forall p |>.1 hp _ (interior_mem_nhds.2 hU)).ne'
    (le_antisymm hle zero_le)

/-- **Equidistribution forces dense range.** If the empirical measures of a sequence converge
weakly to a probability measure that charges every nonempty open set, the sequence has dense
range. This is `Filter.Tendsto.mapClusterPt_of_empiricalMeasure` for a measure whose support is
the whole space. -/
theorem denseRange_of_tendsto_empiricalMeasure [TopologicalSpace α] [OpensMeasurableSpace α]
    [HasOuterApproxClosed α] {x : ℕ → α} {μ : ProbabilityMeasure α}
    [(μ : Measure α).IsOpenPosMeasure]
    (h : Filter.Tendsto (empiricalMeasure x) Filter.atTop (nhds μ)) : DenseRange x := fun p ↦
  closure_mono (Set.image_subset_range x _) <| mapClusterPt_atTop_iff_forall_mem_closure.1
    (h.mapClusterPt_of_empiricalMeasure (by simp [Measure.support_eq_univ])) 0

end Probability

end TauCeti
