/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Elementary real-measure identities and maps

This file records elementary identities for real-valued measures and for measures on the real
line. Bounds by finite sums divided by a nonzero constant pass from extended to real values
when every measure in the sum is finite, and the real measure is countably additive on families
of sets of finite measure.
The absolute-value map folds the negative half-line onto the positive half-line. Squaring loses
the sign of a real number
and nothing else, so it determines a measure on the line as soon as the measure cannot tell the two
signs apart. For a reflection-invariant measure, the pushforward under squaring is a complete
invariant: such a measure is determined by its mass on subsets of `(0, ∞)` and on `{0}`, and the
squared pushforward records both. For a measure carried by the nonnegative
half-line, squaring and `Real.sqrt` induce mutually inverse pushforwards, so either pushforward
determines the measure outright.

Some member of a nonempty finite pairwise disjoint family of measurable sets has real measure
at most the total mass divided by the size of the family.

## Main results

* `MeasureTheory.Measure.exists_measureReal_le_div_card_of_pairwise_disjoint` bounds the real
  measure of one member of a finite disjoint family by the average mass.

* `MeasureTheory.Measure.bddAbove_abs_measureReal_sub` — the absolute differences of two finite
  measures on any family of sets are bounded above;
* `MeasureTheory.Measure.measureReal_le_sum_div_of_le` — a bound by a finite sum divided by a
  nonzero constant passes to real-valued measures when each summand is finite;
* `MeasureTheory.Measure.measureReal_iUnion_fintype_le_card_mul` — a uniform bound on the real
  measures of a finite family gives a bound on the real measure of its union;
* `MeasureTheory.Measure.sum_measureReal_sub_le_measureReal_iInter` — the first Bonferroni
  lower bound for the real measure of a finite intersection;
* `MeasureTheory.Measure.measureReal_eq_sum_indicator_one_mul` — on a finite space, the real
  mass of a set is the sum of the masses of its points;
* `MeasureTheory.sum_measureReal_preimage_singleton_inter` — the measurable fibres of a map into
  a finite type split the mass of every set of finite measure;
* `MeasureTheory.measureReal_preimage_singleton_eq_inv_card` — a random element of a finite set
  that takes all values with the same probability takes each with probability one over their
  number;
* `MeasureTheory.measureReal_pos_iff` — a set of finite measure has positive real measure exactly
  when it has positive measure;
* `MeasureTheory.sum_sq_mul_measureReal_singleton_pos` — on a finite space, a nonzero function
  has positive weighted squared norm under a finite measure charging every point;
* `MeasureTheory.measureReal_iUnion` — the real measure is countably additive on disjoint
  measurable families of sets of finite measure;
* `MeasureTheory.isFiniteMeasure_of_measureReal_univ_ne_zero`,
  `MeasureTheory.eq_zero_or_not_isFiniteMeasure_of_measureReal_univ_eq_zero` — a measure is finite
  when its real total mass is nonzero, and `0` or infinite when it is `0`;
* `MeasureTheory.hasSum_measureReal_singleton` — on a countable type with measurable singletons,
  the point masses of a finite measure sum to its total mass;
* `TauCeti.volume_Ioc_inter_Ioo_of_le_of_le` — the portion of an interval inside a larger open
  interval keeps its full length;
* `TauCeti.ae_measureReal_preimage_ne_zero` — for a finite measure, almost every point lies in a
  fibre of positive mass of a countable label;
* `MeasureTheory.Measure.map_abs_eq_restrict_add_restrict` — decomposition of the image under
  absolute value into the two half-lines;
* `MeasureTheory.Measure.map_abs_apply_zero` — the image under absolute value preserves the atom
  at zero;
* `MeasureTheory.Measure.ae_eq_preimage_Ioc`,
  `MeasureTheory.Measure.measureReal_eq_sub_of_preimage_Ioo_subset` — for a law without atoms,
  endpoint conventions of an interval with extended bounds do not matter;
* `MeasureTheory.Measure.eq_of_map_sq_eq_of_map_neg_eq_self` — two symmetric real
  measures with the same pushforward after squaring are equal.
* `MeasureTheory.Measure.map_sqrt_map_sq` — on the nonnegative half-line, taking square roots
  undoes squaring.
* `MeasureTheory.Measure.map_sq_map_sqrt` — on the nonnegative half-line, squaring undoes
  taking square roots.
* `MeasureTheory.Measure.sqrtSymmetrization_univ` — symmetrization preserves total mass.
* `MeasureTheory.Measure.sqrtSymmetrization_map_sq` — symmetrization undoes squaring for a
  reflection-invariant measure.
* `MeasureTheory.Measure.sqrtSymmetrization`, `MeasureTheory.Measure.map_neg_sqrtSymmetrization`,
  `MeasureTheory.Measure.map_sq_sqrtSymmetrization` — the image of a measure under `x ↦ ±√x`
  with equal weights is reflection invariant, and squaring maps it back to the measure when that
  is carried by the nonnegative half-line.
* `MeasureTheory.Measure.map_sq_eq_self_iff_compl_pair_zero_one`,
  `MeasureTheory.Measure.map_sq_eq_self_iff_pair_zero_one` — a finite (or probability) measure on
  `ℝ` is invariant under squaring exactly when it is carried by `{0, 1}`.
-/

public section

open MeasureTheory Set in
/-- Some member of a nonempty finite disjoint family has measure at most the total mass
divided by the size of the family. -/
theorem MeasureTheory.Measure.exists_measureReal_le_div_card_of_pairwise_disjoint
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
    (μ : Measure X) [IsFiniteMeasure μ] {D : ι → Set X} (hD : ∀ i, MeasurableSet (D i))
    (hdis : Pairwise (fun i j ↦ Disjoint (D i) (D j))) :
    ∃ i, μ.real (D i) ≤ μ.real univ / Fintype.card ι := by
  classical
  have hsum : ∑ i, μ.real (D i) ≤ μ.real univ :=
    sum_measureReal_le_measureReal_univ (fun i _ ↦ hD i) (fun i _ j _ hij ↦ hdis hij)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset ι),
      μ.real (D i) ≤ μ.real univ / Fintype.card ι := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hcard]
    exact hsum
  exact ⟨i, hi⟩

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace MeasureTheory.Measure

/-- The absolute differences of two finite measures on any family of sets are bounded above. -/
theorem bddAbove_abs_measureReal_sub {α ι : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : ι → Set α) :
    BddAbove (range fun i ↦ |μ.real (s i) - ν.real (s i)|) := by
  refine ⟨μ.real univ + ν.real univ, forall_mem_range.2 fun i ↦ (abs_sub _ _).trans ?_⟩
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
  exact add_le_add (measureReal_mono (subset_univ _)) (measureReal_mono (subset_univ _))

/-- The real measure of a finite union is at most the number of sets times a uniform bound
on their real measures. -/
theorem measureReal_iUnion_fintype_le_card_mul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) {E : ι → Set Ω} {c : ℝ} (h : ∀ i, μ.real (E i) ≤ c) :
    μ.real (⋃ i, E i) ≤ Fintype.card ι * c := by
  refine (measureReal_iUnion_fintype_le E).trans ?_
  simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i))

/-- **The first Bonferroni lower bound.** For a finite measure `μ` and finitely many null
measurable sets `s i`,
`μ.real (⋂ i, s i) ≥ ∑ i, μ.real (s i) - (d - 1) * μ.real univ` with `d = Fintype.card ι`. -/
theorem sum_measureReal_sub_le_measureReal_iInter {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : ι → Set Ω} (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∑ i, μ.real (s i) - ((Fintype.card ι : ℝ) - 1) * μ.real univ ≤ μ.real (⋂ i, s i) := by
  have hunion := measureReal_iUnion_fintype_le (μ := μ) fun i ↦ (s i)ᶜ
  rw [← compl_iInter, measureReal_compl₀ (NullMeasurableSet.iInter hs)] at hunion
  have hsum : ∑ i, μ.real (s i)ᶜ = Fintype.card ι * μ.real univ - ∑ i, μ.real (s i) := by
    rw [Fintype.sum_congr _ _ fun i ↦ measureReal_compl₀ (hs i)]
    simp [Finset.sum_sub_distrib]
  linarith

/-- A bound by a finite sum of measures divided by a nonzero constant passes to real-valued
measures when each summand is finite. -/
theorem measureReal_le_sum_div_of_le {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {I : Finset ι} {s : Set Ω} {t : ι → Set Ω} {c : ℝ≥0∞}
    (hc : c ≠ 0) (h : P s ≤ (∑ i ∈ I, P (t i)) / c)
    (ht : ∀ i ∈ I, P (t i) ≠ ∞ := by finiteness) :
    P.real s ≤ (∑ i ∈ I, P.real (t i)) / c.toReal := by
  simpa only [ENNReal.toReal_div, ENNReal.toReal_sum ht, measureReal_def] using
    ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr ht) hc) h

/-- On a finite space with measurable singletons, the real mass of a set under a finite measure is
the sum of the masses of its points: `μ s = ∑ x, 𝟙_s x μ {x}`. -/
theorem measureReal_eq_sum_indicator_one_mul {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω) :
    μ.real s = ∑ x, s.indicator 1 x * μ.real {x} := by
  classical
  simp only [indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    sum_measureReal_singleton, Finset.coe_filter, Finset.mem_univ, true_and, ofPred_mem_eq]

/-- **The folded law.** Folding keeps the nonnegative half of `μ` in place and reflects its
negative half onto the positive half-line. -/
theorem map_abs_eq_restrict_add_restrict (μ : Measure ℝ) :
    μ.map (|·|) = μ.restrict (Ici 0) + μ.neg.restrict (Ioi 0) := by
  ext s hs
  have hpre : (|·|) ⁻¹' s = (s ∩ Ici 0) ∪ (-s ∩ Iio 0) := by
    ext x
    rcases le_or_gt 0 x with hx | hx
    · simp [hx, abs_of_nonneg hx, not_lt.2 hx]
    · simp [hx, abs_of_neg hx, not_le.2 hx]
  have hdisj : Disjoint (s ∩ Ici 0) (-s ∩ Iio 0) :=
    disjoint_left.2 fun x hx hx' => not_le.2 hx'.2 hx.2
  rw [Measure.map_apply (by fun_prop) hs, hpre,
    measure_union hdisj (hs.neg.inter measurableSet_Iio)]
  simp [Measure.restrict_apply hs]

/-- The atom of the folded law at `0` is the atom of `μ` at `0`. -/
@[simp]
theorem map_abs_apply_zero (μ : Measure ℝ) : μ.map (|·|) {0} = μ {0} := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  congr 1
  ext x
  simp

section NullSingleton

variable {μ : Measure ℝ} [NullSingletonClass μ] {s : Set ℝ} {l r : EReal}

/-- For a law without atoms, a set between the open and the closed interval with extended bounds
`l, r` agrees with the half-open interval `(l, r]` off a null set: the two candidate endpoints
carry no mass. -/
theorem ae_eq_preimage_Ioc (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s)
    (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc l r) :
    s =ᵐ[μ] Real.toEReal ⁻¹' Ioc l r := by
  have hnull : μ (Real.toEReal ⁻¹' Icc l r \ Real.toEReal ⁻¹' Ioo l r) = 0 := by
    refine measure_mono_null (t := {l.toReal, r.toReal}) ?_ ((toFinite _).measure_zero _)
    rintro x ⟨⟨hlx, hxr⟩, hx⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact hx ⟨hlx.lt_of_ne fun h => hne.1 (by rw [h, EReal.toReal_coe]),
      hxr.lt_of_ne fun h => hne.2 (by rw [← h, EReal.toReal_coe])⟩
  have hopen {t : Set ℝ} (h₁ : Real.toEReal ⁻¹' Ioo l r ⊆ t)
      (h₂ : t ⊆ Real.toEReal ⁻¹' Icc l r) :
      t =ᵐ[μ] Real.toEReal ⁻¹' Ioo l r :=
    (ae_subset.2 (measure_mono_null (sdiff_subset_sdiff_left h₂) hnull)).antisymm
        h₁.eventuallySubset
  exact (hopen hs₁ hs₂).trans (hopen (preimage_mono Ioo_subset_Ioc_self)
    (preimage_mono Ioc_subset_Icc_self)).symm

/-- For a finite law without atoms, the mass of a set between the open and the closed interval
with extended bounds `l ≤ r` is the difference of the masses up to the two bounds. -/
theorem measureReal_eq_sub_of_preimage_Ioo_subset [IsFiniteMeasure μ] (hlr : l ≤ r)
    (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc l r) :
    μ.real s = μ.real (Real.toEReal ⁻¹' Iic r) - μ.real (Real.toEReal ⁻¹' Iic l) := by
  rw [measureReal_congr (μ.ae_eq_preimage_Ioc hs₁ hs₂), ← Iic_sdiff_Iic, preimage_sdiff,
    measureReal_sdiff (preimage_mono (Iic_subset_Iic.2 hlr))
      (measurableSet_Iic.preimage measurable_coe_real_ereal)]

end NullSingleton

/-- Two reflection-invariant measures on `ℝ` are equal if their pushforwards under squaring are
equal. Neither measure needs to be finite. -/
theorem eq_of_map_sq_eq_of_map_neg_eq_self (μ ν : Measure ℝ)
    (hμneg : μ.map (fun x : ℝ ↦ -x) = μ) (hνneg : ν.map (fun x : ℝ ↦ -x) = ν)
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = ν.map (fun x : ℝ ↦ x ^ 2)) :
    μ = ν := by
  have hmeas : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  -- A reflection-invariant measure is determined by its masses of measurable subsets of the open
  -- positive half-line and of the origin: the negative half-line is the reflection of the former.
  have hsplit : ∀ ρ : Measure ℝ, ρ.map (fun x : ℝ ↦ -x) = ρ → ∀ s, MeasurableSet s →
      ρ s = ρ (s ∩ Ioi 0) + ρ (-s ∩ Ioi 0) + ρ (s ∩ {0}) := by
    intro ρ hρ s hs
    have : ρ.IsNegInvariant := ⟨hρ⟩
    have hneg : ρ (s ∩ Iio 0) = ρ (-s ∩ Ioi 0) := by
      rw [← Measure.measure_neg (μ := ρ) (s ∩ Iio 0), inter_neg, neg_Iio, neg_zero]
    have hdiff : s \ Ioi 0 = (s ∩ {0}) ∪ (s ∩ Iio 0) := by
      rw [sdiff_eq, compl_Ioi, ← Iio_union_right, inter_union_distrib_left, union_comm]
    rw [← measure_inter_add_sdiff s (measurableSet_Ioi (a := (0 : ℝ))), hdiff,
      measure_union ((disjoint_singleton_left.2 self_notMem_Iio).mono inter_subset_right
        inter_subset_right) (hs.inter measurableSet_Iio), hneg]
    ring
  -- Squaring followed by `Real.sqrt` is folding, so the squared pushforward determines the folded
  -- law, which records the atom at zero and twice the mass of a subset of the positive half-line.
  have hfold : ∀ ρ : Measure ℝ, (ρ.map (fun x : ℝ ↦ x ^ 2)).map Real.sqrt = ρ.map (|·|) :=
    fun ρ ↦ by
      rw [Measure.map_map (by fun_prop) hmeas]
      exact congrArg ρ.map (funext Real.sqrt_sq_eq_abs)
  have hpos : ∀ ρ : Measure ℝ, ρ.map (fun x : ℝ ↦ -x) = ρ → ∀ t ⊆ Ioi 0,
      ρ.map (|·|) t = 2 * ρ t := by
    intro ρ hρ t hts
    have hneg : ρ.neg = ρ := hρ
    rw [Measure.map_abs_eq_restrict_add_restrict, hneg, _root_.add_apply,
      Measure.restrict_eq_self _ (hts.trans Ioi_subset_Ici_self), Measure.restrict_eq_self _ hts,
      two_mul]
  have habs : μ.map (|·|) = ν.map (|·|) := by rw [← hfold μ, ← hfold ν, hsq]
  ext s hs
  have hμν : ∀ t ⊆ Ioi 0, μ t = ν t := fun t hts ↦ by
    refine (ENNReal.mul_right_inj two_ne_zero (by finiteness)).1 ?_
    rw [← hpos μ hμneg t hts, ← hpos ν hνneg t hts, habs]
  have h0 : μ (s ∩ {0}) = ν (s ∩ {0}) := by
    by_cases h : (0 : ℝ) ∈ s
    · rw [inter_singleton_of_mem h, ← Measure.map_abs_apply_zero μ, ← Measure.map_abs_apply_zero ν,
        habs]
    · rw [inter_singleton_eq_empty.2 h]
      simp
  rw [hsplit μ hμneg s hs, hsplit ν hνneg s hs, hμν _ inter_subset_right,
    hμν _ inter_subset_right, h0]

/-- **Square roots undo squaring** for a measure carried by the nonnegative half-line: the
pushforward of `μ` under `x ↦ x ^ 2` returns to `μ` under `Real.sqrt`. -/
@[simp]
theorem map_sqrt_map_sq (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t) :
    (μ.map fun t : ℝ ↦ t ^ 2).map Real.sqrt = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hμ] with t ht
  simpa using Real.sqrt_sq ht

/-- **Squaring undoes square roots** for a measure carried by the nonnegative half-line. -/
@[simp]
theorem map_sq_map_sqrt (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t) :
    (μ.map Real.sqrt).map (fun t : ℝ ↦ t ^ 2) = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hμ] with t ht
  exact Real.sq_sqrt ht

/-- The **square-root symmetrization** of a measure `μ` on `ℝ`: the image of `μ` under
`x ↦ ±√x`, with equal weights `1 / 2`. For `μ` carried by `[0, ∞)` it is the reflection-invariant
measure whose image under squaring is `μ` (`map_sq_sqrtSymmetrization`), and its moments of
order `2 n` are the moments of order `n` of `μ`. -/
noncomputable def sqrtSymmetrization (μ : Measure ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (μ.map Real.sqrt + μ.map fun x ↦ -√x)

/-- The defining equation of the square-root symmetrization. -/
theorem sqrtSymmetrization_def (μ : Measure ℝ) :
    μ.sqrtSymmetrization = (2 : ℝ≥0∞)⁻¹ • (μ.map Real.sqrt + μ.map fun x ↦ -√x) := (rfl)

/-- Square-root symmetrization preserves total mass. -/
@[simp]
theorem sqrtSymmetrization_univ (μ : Measure ℝ) : μ.sqrtSymmetrization univ = μ univ := by
  rw [sqrtSymmetrization_def, _root_.smul_apply, _root_.add_apply,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, preimage_univ,
    smul_eq_mul, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by finiteness),
    one_mul]

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure μ.sqrtSymmetrization :=
  ⟨by rw [sqrtSymmetrization_univ]; exact measure_lt_top μ univ⟩

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.sqrtSymmetrization :=
  ⟨by rw [sqrtSymmetrization_univ, measure_univ]⟩

/-- The square-root symmetrization is invariant under the reflection `x ↦ -x`. -/
theorem map_neg_sqrtSymmetrization (μ : Measure ℝ) :
    μ.sqrtSymmetrization.map (fun x ↦ -x) = μ.sqrtSymmetrization := by
  rw [sqrtSymmetrization_def, Measure.map_smul _ (by fun_prop), Measure.map_add _ _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    add_comm]
  simp [Function.comp_def]

instance (μ : Measure ℝ) : IsNegInvariant μ.sqrtSymmetrization :=
  ⟨map_neg_sqrtSymmetrization μ⟩

/-- A measure carried by `[0, ∞)` is the image of its square-root symmetrization under
`x ↦ x ^ 2`. -/
@[simp]
theorem map_sq_sqrtSymmetrization (μ : Measure ℝ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t) :
    μ.sqrtSymmetrization.map (fun x ↦ x ^ 2) = μ := by
  have hneg : (μ.map fun x ↦ -√x).map (fun x : ℝ ↦ x ^ 2) = μ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hμ] with t ht
    simp [Real.sq_sqrt ht]
  rw [sqrtSymmetrization_def, Measure.map_smul _ (by fun_prop), Measure.map_add _ _ (by fun_prop),
    map_sq_map_sqrt μ hμ, hneg]
  simp [← two_smul ℝ≥0∞ μ, smul_smul, ENNReal.inv_mul_cancel]

/-- Square-root symmetrization recovers a reflection-invariant measure from its squared image. -/
@[simp]
theorem sqrtSymmetrization_map_sq (μ : Measure ℝ) (hμ : μ.map (fun x ↦ -x) = μ) :
    (μ.map fun x ↦ x ^ 2).sqrtSymmetrization = μ := by
  refine eq_of_map_sq_eq_of_map_neg_eq_self _ _ (map_neg_sqrtSymmetrization _) hμ
    (map_sq_sqrtSymmetrization _ ?_)
  exact (ae_map_iff (by fun_prop) measurableSet_Ici).2 (.of_forall fun x ↦ sq_nonneg x)

private theorem measure_Iio_zero_eq_zero_of_map_sq_eq {μ : Measure ℝ}
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = μ) : μ (Iio 0) = 0 := by
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iio 0 = ∅ := by
    ext x
    simp [not_lt.2 (sq_nonneg x)]
  rw [← hsq, Measure.map_apply (by fun_prop) measurableSet_Iio, hpre, measure_empty]

private theorem measure_Ioc_sq_eq_of_map_sq_eq {μ : Measure ℝ}
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = μ) {r : ℝ} (hr : 0 < r) :
    μ (Ioc 0 (r ^ 2)) = μ (Ioc 0 r) := by
  have hneg : μ (Iio 0) = 0 := measure_Iio_zero_eq_zero_of_map_sq_eq hsq
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Ioc 0 (r ^ 2) = Ico (-r) 0 ∪ Ioc 0 r := by
    ext x
    constructor
    · intro ⟨h0, hle⟩
      have hlt : x ≠ 0 := fun hx ↦ by simp [hx] at h0
      have habs : |x| ≤ r := by
        rw [← Real.sqrt_sq hr.le, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hle
      rcases lt_or_gt_of_ne hlt with h | h
      · exact .inl ⟨by linarith [abs_of_neg h], h⟩
      · exact .inr ⟨h, by linarith [abs_of_pos h]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨sq_pos_of_neg h2, by nlinarith⟩
      · exact ⟨sq_pos_of_pos h1, by nlinarith⟩
  have hsub : μ (Ico (-r) 0) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hneg
  calc μ (Ioc 0 (r ^ 2))
      = (μ.map fun x : ℝ ↦ x ^ 2) (Ioc 0 (r ^ 2)) := by rw [hsq]
    _ = μ ((fun x : ℝ ↦ x ^ 2) ⁻¹' Ioc 0 (r ^ 2)) :=
          Measure.map_apply (by fun_prop) measurableSet_Ioc
    _ = μ (Ico (-r) 0 ∪ Ioc 0 r) := by rw [hpre]
    _ = μ (Ioc 0 r) := by
          rw [measure_union (disjoint_left.2 fun _ (hx : _ ∈ Ico (-r) 0) (hy : _ ∈ Ioc 0 r) ↦
            not_lt.2 hx.2.le hy.1) measurableSet_Ioc, hsub, zero_add]

private theorem measure_Ioc_eq_zero_of_map_sq_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = μ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    μ (Ioc 0 r) = 0 := by
  have hiter : ∀ n : ℕ, μ (Ioc 0 (r ^ (2 ^ n))) = μ (Ioc 0 r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, measure_Ioc_sq_eq_of_map_sq_eq hsq (pow_pos hr0 _), ih]
  have hanti : Antitone fun n : ℕ ↦ Ioc (0 : ℝ) (r ^ (2 ^ n)) := fun m n hmn ↦
    Ioc_subset_Ioc_right (pow_le_pow_of_le_one hr0.le hr1.le (Nat.pow_le_pow_right two_pos hmn))
  have hinter : ⋂ n : ℕ, Ioc (0 : ℝ) (r ^ (2 ^ n)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall, not_and, not_le]
    by_cases hpos : 0 < x
    · have htend : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
      exact ⟨n, fun _ ↦ (pow_le_pow_of_le_one hr0.le hr1.le Nat.lt_two_pow_self.le).trans_lt hn⟩
    · exact ⟨0, fun h ↦ absurd h hpos⟩
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop
    (fun n ↦ measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  simp only [Function.comp_def, hiter, hinter, measure_empty] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private theorem measure_Ioo_zero_one_eq_zero_of_map_sq_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = μ) : μ (Ioo 0 1) = 0 := by
  have hunion : Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Ioc 0 (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    ext x
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
      refine ⟨n, hx0, ?_⟩
      have hmul : 1 < (n : ℝ) * (1 - x) := (div_lt_iff₀ (sub_pos.2 hx1)).1 hn
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rintro ⟨n, hx0, hxle⟩
      exact ⟨hx0, hxle.trans_lt ((div_lt_one (by positivity)).2 (by linarith))⟩
  rw [hunion]
  exact measure_iUnion_null fun n ↦ measure_Ioc_eq_zero_of_map_sq_eq hsq (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))

private theorem measure_Ioi_sq_eq_of_map_sq_eq {μ : Measure ℝ}
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = μ) {r : ℝ} (hr : 0 < r) :
    μ (Ioi (r ^ 2)) = μ (Ioi r) := by
  have hneg : μ (Iio 0) = 0 := measure_Iio_zero_eq_zero_of_map_sq_eq hsq
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Ioi (r ^ 2) = Iio (-r) ∪ Ioi r := by
    ext x
    constructor
    · intro hgt
      have habs : r < |x| := by
        rw [← Real.sqrt_sq hr.le, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg r) hgt
      rcases lt_or_ge x 0 with h | h
      · exact .inl (show x < -r by linarith [abs_of_neg h])
      · exact .inr (show r < x by linarith [abs_of_nonneg h])
    · rintro (h | h)
      · exact show r ^ 2 < x ^ 2 by nlinarith [mem_Iio.1 h]
      · exact show r ^ 2 < x ^ 2 by nlinarith [mem_Ioi.1 h]
  have hsub : μ (Iio (-r)) = 0 :=
    measure_mono_null (fun x (hx : x < -r) ↦ show x < 0 by linarith) hneg
  calc μ (Ioi (r ^ 2))
      = (μ.map fun x : ℝ ↦ x ^ 2) (Ioi (r ^ 2)) := by rw [hsq]
    _ = μ ((fun x : ℝ ↦ x ^ 2) ⁻¹' Ioi (r ^ 2)) :=
          Measure.map_apply (by fun_prop) measurableSet_Ioi
    _ = μ (Iio (-r) ∪ Ioi r) := by rw [hpre]
    _ = μ (Ioi r) := by
          rw [measure_union (disjoint_left.2 fun _ (hx : _ < -r) (hy : r < _) ↦ by linarith)
            measurableSet_Ioi, hsub, zero_add]

private theorem measure_Ioi_eq_zero_of_map_sq_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = μ) {r : ℝ} (hr1 : 1 < r) :
    μ (Ioi r) = 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hiter : ∀ n : ℕ, μ (Ioi (r ^ (2 ^ n))) = μ (Ioi r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, measure_Ioi_sq_eq_of_map_sq_eq hsq (pow_pos hr0 _), ih]
  have hanti : Antitone fun n : ℕ ↦ Ioi (r ^ (2 ^ n)) := fun m n hmn ↦
    Ioi_subset_Ioi (pow_le_pow_right₀ hr1.le (Nat.pow_le_pow_right two_pos hmn))
  have hinter : ⋂ n : ℕ, Ioi (r ^ (2 ^ n)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr1).eventually_ge_atTop x).exists
    exact ⟨n, hn.trans (pow_le_pow_right₀ hr1.le Nat.lt_two_pow_self.le)⟩
  have hlim := MeasureTheory.tendsto_measure_iInter_atTop
    (fun n ↦ measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  simp only [Function.comp_def, hiter, hinter, measure_empty] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private theorem measure_Ioi_one_eq_zero_of_map_sq_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2) = μ) : μ (Ioi 1) = 0 := by
  have hunion : Ioi (1 : ℝ) = ⋃ n : ℕ, Ioi (1 + ((n : ℝ) + 1)⁻¹) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - 1))
      refine ⟨n, ?_⟩
      have hinv : ((n : ℝ) + 1)⁻¹ < x - 1 := by
        rw [inv_lt_comm₀ (by positivity) (sub_pos.2 hx)]
        exact ((one_div (x - 1)).symm ▸ hn).trans (by linarith)
      linarith
    · rintro ⟨n, hx⟩
      linarith [inv_pos.2 (show 0 < (n : ℝ) + 1 by positivity)]
  rw [hunion]
  exact measure_iUnion_null fun n ↦
    measure_Ioi_eq_zero_of_map_sq_eq hsq
      (by linarith [inv_pos.2 (show 0 < (n : ℝ) + 1 by positivity)])

/-- A finite measure on `ℝ` is invariant under squaring if and only if the complement of `{0, 1}`
is null. -/
theorem map_sq_eq_self_iff_compl_pair_zero_one {μ : Measure ℝ} [IsFiniteMeasure μ] :
    μ.map (fun x : ℝ ↦ x ^ 2) = μ ↔ μ ({0, 1}ᶜ) = 0 := by
  constructor
  · intro hsq
    have hsub : ({0, 1}ᶜ : Set ℝ) ⊆ Iio 0 ∪ Ioo 0 1 ∪ Ioi 1 := by
      intro x hx
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
      rcases lt_trichotomy x 0 with h0 | rfl | h0
      · exact .inl (.inl h0)
      · exact absurd rfl hx.1
      · rcases lt_trichotomy x 1 with h1 | rfl | h1
        · exact .inl (.inr ⟨h0, h1⟩)
        · exact absurd rfl hx.2
        · exact .inr h1
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
    · exact measure_Iio_zero_eq_zero_of_map_sq_eq hsq
    · exact measure_Ioo_zero_one_eq_zero_of_map_sq_eq hsq
    · exact measure_Ioi_one_eq_zero_of_map_sq_eq hsq
  · intro hnull
    have hae : (fun x : ℝ ↦ x ^ 2) =ᵐ[μ] id := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not] at hx
      rcases hx with rfl | rfl <;> norm_num
    exact (Measure.map_congr hae).trans Measure.map_id

/-- A probability measure on `ℝ` is invariant under squaring if and only if it assigns mass `1`
to `{0, 1}`. -/
theorem map_sq_eq_self_iff_pair_zero_one {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    μ.map (fun x : ℝ ↦ x ^ 2) = μ ↔ μ {0, 1} = 1 := by
  have hm : MeasurableSet ({0, 1} : Set ℝ) :=
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  rw [map_sq_eq_self_iff_compl_pair_zero_one, prob_compl_eq_zero_iff hm]

end MeasureTheory.Measure

namespace MeasureTheory

/-- A set of finite measure has positive real measure exactly when it has positive measure. -/
theorem measureReal_pos_iff {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω} {s : Set Ω}
    (h : μ s ≠ ∞ := by finiteness) : 0 < μ.real s ↔ 0 < μ s := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨And.left, fun hs => ⟨hs, h.lt_top⟩⟩

/-- On a finite space, the weighted squared norm `Σ_x f(x)² μ {x}` of a nonzero real function is
positive under a finite measure that charges every point. -/
theorem sum_sq_mul_measureReal_singleton_pos {Ω : Type*} {_ : MeasurableSpace Ω} [Fintype Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hpos : ∀ x, 0 < μ {x}) {f : Ω → ℝ} (hf : f ≠ 0) :
    0 < ∑ x, f x ^ 2 * μ.real {x} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hf
  exact Finset.sum_pos' (fun y _ => mul_nonneg (sq_nonneg _) measureReal_nonneg)
    ⟨x, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hx) ((measureReal_pos_iff).2 (hpos x))⟩

variable {Ω A : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype A]

/-- The measurable fibres of a map `X` into a finite type partition every set additively: for an
arbitrary set `S` of finite measure, the masses of `X ⁻¹' {a} ∩ S` sum to the mass of `S`. -/
theorem sum_measureReal_preimage_singleton_inter {X : Ω → A}
    (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) (S : Set Ω) (hS : μ S ≠ ∞ := by finiteness) :
    ∑ a, μ.real (X ⁻¹' {a} ∩ S) = μ.real S := by
  have := isFiniteMeasure_restrict.mpr hS
  simp only [← measureReal_restrict_apply (hX _)]
  rw [sum_measureReal_preimage_singleton _ fun a _ ↦ hX a]
  simp [measureReal_def]

/-- Under a probability measure the measurable fibres of a map into a finite type have total
mass one. -/
theorem sum_measureReal_preimage_singleton_eq_one [IsProbabilityMeasure μ] {X : Ω → A}
    (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) : ∑ a, μ.real (X ⁻¹' {a}) = 1 := by
  simpa using sum_measureReal_preimage_singleton_inter (μ := μ) hX univ

omit [Fintype A] in
/-- If a random element almost surely lies in a finite set and takes every value in that set with
the same probability as `y`, then this probability is one over the number of values. -/
theorem measureReal_preimage_singleton_eq_inv_card [IsProbabilityMeasure μ] {X : Ω → A}
    {s : Finset A} {y : A} (hX : ∀ a ∈ s, MeasurableSet (X ⁻¹' {a})) (hs : ∀ᵐ ω ∂μ, X ω ∈ s)
    (h : ∀ a ∈ s, μ.real (X ⁻¹' {a}) = μ.real (X ⁻¹' {y})) :
    μ.real (X ⁻¹' {y}) = (s.card : ℝ)⁻¹ := by
  have hsum := sum_measureReal_preimage_singleton (μ := μ) s hX
  have hone : μ.real (X ⁻¹' s) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 hs)).trans probReal_univ
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, hone] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

omit [Fintype A] in
/-- **Countable additivity of the real measure.** The real measure of a countable disjoint union
of measurable sets of finite measure is the sum of the real measures. -/
theorem measureReal_iUnion {ι : Type*} [Countable ι] {f : ι → Set Ω}
    (hn : Pairwise (Function.onFun Disjoint f)) (hm : ∀ i, MeasurableSet (f i))
    (h : ∀ i, μ (f i) ≠ ∞ := by finiteness) :
    μ.real (⋃ i, f i) = ∑' i, μ.real (f i) := by
  simp only [measureReal_def]
  rw [measure_iUnion hn hm, ENNReal.tsum_toReal_eq h]

omit [Fintype A] in
/-- A measure whose total mass is nonzero as a real number is finite. -/
theorem isFiniteMeasure_of_measureReal_univ_ne_zero (h : μ.real univ ≠ 0) : IsFiniteMeasure μ :=
  ⟨(ENNReal.toReal_ne_zero.1 h).2.lt_top⟩

omit [Fintype A] in
/-- A measure whose total mass is `0` as a real number is `0` or infinite. -/
theorem eq_zero_or_not_isFiniteMeasure_of_measureReal_univ_eq_zero (h : μ.real univ = 0) :
    μ = 0 ∨ ¬IsFiniteMeasure μ := by
  by_cases hfin : IsFiniteMeasure μ
  · rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h
    exact .inl h
  · exact .inr hfin

omit [Fintype A] in
/-- On a countable type with measurable singletons, the real masses of the points of a finite
measure sum to its total real mass. -/
theorem hasSum_measureReal_singleton [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : HasSum (fun x ↦ μ.real {x}) (μ.real univ) := by
  simpa only [measureReal_def] using
    (CompleteLattice.summable.hasSum_iff.2 μ.tsum_apply_singleton).toReal (measure_ne_top μ _)

end MeasureTheory

namespace TauCeti

/-- The pushforward of Lebesgue measure under an invertible affine map.
Translation preserves volume, while scaling contributes the reciprocal absolute slope. -/
theorem map_volume_mul_add {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    volume.map (fun t ↦ c * t + d) = ENNReal.ofReal |c⁻¹| • volume := by
  have hcomp : (fun t : ℝ ↦ c * t + d) = (fun t ↦ t + d) ∘ (fun t ↦ c * t) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const d) (measurable_const_mul c),
    Real.map_volume_mul_left hc, Measure.map_smul, map_add_right_eq_self]
  exact (measurable_add_const d).aemeasurable

/-- For `c ≤ a` and `b ≤ d`, the part of `Ioc a b` lying in the open interval `Ioo c d` has the
full length `b - a`: the two sets differ at most at the endpoint `d`. -/
@[simp]
theorem volume_Ioc_inter_Ioo_of_le_of_le {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    volume (Ioc a b ∩ Ioo c d) = ENNReal.ofReal (b - a) := by
  refine le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_Ioc) ?_
  rw [← Real.volume_Ioo]
  exact measure_mono fun t ht ↦ ⟨Ioo_subset_Ioc_self ht, hca.trans_lt ht.1, ht.2.trans_le hbd⟩

/-- Almost every point lies in a fibre `b ⁻¹' {b x}` of positive mass, for a finite measure and
a label `b` into a countable type. -/
theorem ae_measureReal_preimage_ne_zero {X κ : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    [IsFiniteMeasure μ] [Countable κ] {b : X → κ} :
    ∀ᵐ x ∂μ, μ.real (b ⁻¹' {b x}) ≠ 0 := by
  have h : ∀ j, ∀ᵐ x ∂μ, b x = j → μ.real (b ⁻¹' {j}) ≠ 0 := fun j ↦ by
    by_cases hj : μ.real (b ⁻¹' {j}) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hj)] with x hx hbx
      exact absurd hbx hx
    · exact Filter.Eventually.of_forall fun _ _ ↦ hj
  filter_upwards [ae_all_iff.mpr h] with x hx using hx (b x) rfl

end TauCeti
