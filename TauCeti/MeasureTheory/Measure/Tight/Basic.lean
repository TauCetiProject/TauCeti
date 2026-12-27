/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Tight sets of measures

A tight set of measures has a common σ-compact carrier: compact sets `K j` whose complements have
mass at most `j⁻¹` under every measure of the set, so that the union of the `K j` carries every
measure of the set.

Mathlib's `MeasureTheory.isTightMeasureSet_singleton` says that a single finite measure on a
complete second-countable pseudo-metrizable space is tight, and `IsTightMeasureSet.union` says
that tightness survives a binary union. Together they give tightness of any *finite* set of
finite measures, which is the form the Prokhorov extraction arguments need in order to discard
the finitely many exceptional members of a family for which a uniform tail bound is unavailable.

## Main declarations

* `MeasureTheory.IsTightMeasureSet.exists_seq_isCompact_measure_compl_le`: a tight set of measures
  has compact sets `K j` with uniform tail bounds `j⁻¹` whose union carries every measure of the
  set.
* `TauCeti.isTightMeasureSet_of_forall_exists_isCompact_closure`: a set of measures is tight if
  countably many events of arbitrarily small mass can be removed so that what remains is relatively
  compact.
* `TauCeti.isTightMeasureSet_of_forall_exists_finset_compl_closedBall_le`: in a complete
  pseudometric space, a set of measures is tight if for every `r > 0` and `ε > 0` finitely many
  closed `r`-balls leave mass at most `ε` uniformly.
* `TauCeti.isTightMeasureSet_of_finite_of_isTightMeasureSet_singleton`: a finite set of
  individually tight measures is tight in any topological space.
* `TauCeti.isTightMeasureSet_of_finite`: a finite set of finite measures is tight.
* `TauCeti.isTightMeasureSet_range_of_finite`: a family of finite measures indexed by a finite type
  has tight range.
* `TauCeti.isTightMeasureSet_range_of_eventually_eq`: a family of finite measures that is equal to
  a fixed measure off finitely many indices has tight range.
* `MeasureTheory.IsTightMeasureSet.of_map`: a set of measures is tight if its images under a map
  that tends to infinity at infinity, such as a closed embedding, are tight.
* `MeasureTheory.IsTightMeasureSet.exists_isCompact_forall_mem_of_dirac`,
  `TauCeti.isTightMeasureSet_range_dirac_iff`: a family of Dirac masses is tight if and only if
  their atoms lie in one compact set.
* `Filter.Tendsto.isTightMeasureSet_range_dirac`: the Dirac masses at the terms of a convergent
  sequence form a tight set.
* `TauCeti.not_isTightMeasureSet_range_dirac_of_pairwise_le_dist`: the Dirac masses at infinitely
  many points with mutual distances bounded below do not form a tight set.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α]

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α] in
/-- **A tight set of measures has a common σ-compact carrier.** There are compact sets `K j` whose
complements have mass at most `j⁻¹` under every measure of the set, and their union carries every
measure of the set. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.exists_seq_isCompact_measure_compl_le
    {S : Set (Measure α)} (hS : IsTightMeasureSet S) :
    ∃ K : ℕ → Set α, (∀ j, IsCompact (K j)) ∧ (∀ j, ∀ μ ∈ S, μ (K j)ᶜ ≤ (j : ℝ≥0∞)⁻¹) ∧
      ∀ μ ∈ S, μ (⋃ j, K j)ᶜ = 0 := by
  choose K hKc hKS using fun j : ℕ ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    hS (j : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
  refine ⟨K, hKc, hKS, fun μ hμ ↦ nonpos_iff_eq_zero.mp <|
    ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun j ↦ ?_⟩
  exact (measure_mono (compl_subset_compl.2 (subset_iUnion K j))).trans (hKS j μ hμ)

/-- **Tightness by removing countably many events.** A set `S` of measures is tight if, for every
family of positive bounds `ε i` indexed by a countable type, there are events `B i` with
`P (B i) ≤ ε i` for every `P ∈ S` such that the complement of their union is relatively compact. -/
theorem isTightMeasureSet_of_forall_exists_isCompact_closure {ι β : Type*} [Countable ι]
    [MeasurableSpace β] [TopologicalSpace β] {S : Set (Measure β)}
    (h : ∀ ε : ι → ℝ≥0∞, (∀ i, 0 < ε i) → ∃ B : ι → Set β,
      (∀ P ∈ S, ∀ i, P (B i) ≤ ε i) ∧ IsCompact (closure (⋃ i, B i)ᶜ)) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun η hη ↦ ?_
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη.ne' ι
  obtain ⟨B, hBS, hB⟩ := h ε hε
  refine ⟨_, hB, fun P hP ↦ ?_⟩
  calc P (closure (⋃ i, B i)ᶜ)ᶜ ≤ P (⋃ i, B i) :=
        measure_mono (compl_subset_comm.1 subset_closure)
    _ ≤ ∑' i, P (B i) := measure_iUnion_le B
    _ ≤ ∑' i, ε i := tsum_le_tsum (hBS P hP)
    _ ≤ η := hsum.le

/-- **Tightness from uniform finite closed-ball covers.** In a complete pseudometric space, a set
`S` of measures is tight if for every radius `r > 0` and tolerance `ε > 0` there is a finite set
`F` whose closed `r`-balls leave mass at most `ε` under every measure in `S`. -/
theorem isTightMeasureSet_of_forall_exists_finset_compl_closedBall_le {β : Type*}
    [MeasurableSpace β] [PseudoMetricSpace β] [CompleteSpace β] {S : Set (Measure β)}
    (h : ∀ r > 0, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ F : Finset β, ∀ μ ∈ S, μ (⋃ x ∈ F, Metric.closedBall x r)ᶜ ≤ ε) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_of_forall_exists_isCompact_closure (ι := ℕ) fun ε hε ↦ ?_
  choose F hF using fun m : ℕ ↦ h ((m : ℝ) + 1)⁻¹ (by positivity) (ε m) (hε m)
  refine ⟨fun m ↦ (⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹)ᶜ, fun μ hμ m ↦ hF m μ hμ, ?_⟩
  have hclosed : IsClosed (⋂ m : ℕ, ⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹) :=
    isClosed_iInter fun m ↦
      (F m).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hcomp : IsCompact (⋂ m : ℕ, ⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹) := by
    refine isCompact_iff_totallyBounded_isComplete.2 ⟨Metric.totallyBounded_iff.2 fun r hr ↦ ?_,
      hclosed.isComplete⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    rw [one_div] at hm
    exact ⟨(F m : Set β), (F m).finite_toSet,
      (iInter_subset _ m).trans (iUnion₂_mono fun _ _ ↦ Metric.closedBall_subset_ball hm)⟩
  have heqset : (⋃ m : ℕ, (⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹)ᶜ)ᶜ =
      ⋂ m : ℕ, ⋃ x ∈ F m, Metric.closedBall x ((m : ℝ) + 1)⁻¹ := by
    simp [compl_iUnion]
  rw [heqset, hclosed.closure_eq]
  exact hcomp

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α] in
/-- **A finite set of individually tight measures is tight** in any topological space. -/
theorem isTightMeasureSet_of_finite_of_isTightMeasureSet_singleton {S : Set (Measure α)}
    (hS : S.Finite) (htight : ∀ ν ∈ S, IsTightMeasureSet {ν}) : IsTightMeasureSet S := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
      exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun _ _ ↦
        ⟨∅, isCompact_empty, fun _ h ↦ h.elim⟩
  | @insert ν S _ _ ih =>
      exact (htight ν (mem_insert _ _)).union (ih fun ρ hρ ↦ htight ρ (mem_insert_of_mem _ hρ))

/-- **A finite set of finite measures is tight.** -/
theorem isTightMeasureSet_of_finite {S : Set (Measure α)} (hS : S.Finite)
    (hfin : ∀ ν ∈ S, IsFiniteMeasure ν) : IsTightMeasureSet S :=
  isTightMeasureSet_of_finite_of_isTightMeasureSet_singleton hS fun ν hν ↦
    have := hfin ν hν
    isTightMeasureSet_singleton

/-- **A family of finite measures indexed by a finite type has tight range.** -/
theorem isTightMeasureSet_range_of_finite {ι : Type*} [Finite ι] (μ : ι → Measure α)
    [∀ i, IsFiniteMeasure (μ i)] : IsTightMeasureSet (range μ) :=
  isTightMeasureSet_of_finite (finite_range μ) (by rintro _ ⟨i, rfl⟩; infer_instance)

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α] in
/-- **Tightness is reflected by maps that tend to infinity at infinity**, for instance by closed
embeddings (`Topology.IsClosedEmbedding.tendsto_cocompact`). If `g` is such a map, almost everywhere
measurable for every measure of a set `S`, and the images under `g` of the measures of `S` are
tight, then `S` is tight. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.of_map {β : Type*} [TopologicalSpace β]
    [MeasurableSpace β] {g : α → β} {S : Set (Measure α)}
    (hS : IsTightMeasureSet (Measure.map g '' S)) (hgm : ∀ ν ∈ S, AEMeasurable g ν)
    (hg : Tendsto g (cocompact α) (cocompact β)) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hS ε hε
  obtain ⟨K', hK', hsub⟩ := mem_cocompact.1 (hg hK.compl_mem_cocompact)
  exact ⟨K', hK', fun ν hν ↦ (measure_mono hsub).trans <|
    (Measure.le_map_apply (hgm ν hν) Kᶜ).trans (hKS _ (mem_image_of_mem _ hν))⟩

/-- **Eventually constant families of finite measures are tight.** A family of finite measures
that equals a fixed measure `ν` off finitely many indices has finite range, so it is tight. No
finiteness assumption on `ν` is needed: `ν` lies in the range only if it is one of the `μ i`. -/
theorem isTightMeasureSet_range_of_eventually_eq {ι : Type*} {μ : ι → Measure α}
    [∀ i, IsFiniteMeasure (μ i)] {ν : Measure α} (h : ∀ᶠ i in cofinite, μ i = ν) :
    IsTightMeasureSet (range μ) := by
  refine isTightMeasureSet_of_finite (((eventually_cofinite.1 h).image μ).insert ν |>.subset ?_)
    (by rintro _ ⟨i, rfl⟩; infer_instance)
  rintro _ ⟨i, rfl⟩
  exact (em (μ i = ν)).imp id fun hi ↦ ⟨i, hi, rfl⟩

/-- If a family of Dirac masses is tight, then their atoms lie in one compact set. No separation
or measurability hypothesis is needed. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.exists_isCompact_forall_mem_of_dirac {ι β : Type*}
    [MeasurableSpace β] [TopologicalSpace β] {x : ι → β}
    (h : IsTightMeasureSet (range fun i ↦ Measure.dirac (x i))) :
    ∃ K, IsCompact K ∧ ∀ i, x i ∈ K := by
  obtain ⟨K, hK, hKx⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h 2⁻¹ (by simp)
  refine ⟨K, hK, fun i ↦ by_contra fun hi ↦ ?_⟩
  have := hKx _ (mem_range_self i)
  rw [Measure.dirac_apply_of_mem hi] at this
  exact ENNReal.one_half_lt_one.not_ge this

/-- **Tight families of Dirac masses.** A family of Dirac masses is tight if and only if their
atoms lie in one compact set. -/
theorem isTightMeasureSet_range_dirac_iff {ι β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    [R1Space β] [OpensMeasurableSpace β] {x : ι → β} :
    IsTightMeasureSet (range fun i ↦ Measure.dirac (x i)) ↔ ∃ K, IsCompact K ∧ ∀ i, x i ∈ K := by
  refine ⟨fun h ↦ h.exists_isCompact_forall_mem_of_dirac, fun ⟨K, hK, hKx⟩ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ ↦ ⟨closure K, hK.closure, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  simp [Measure.dirac_apply' _ isClosed_closure.measurableSet.compl, subset_closure (hKx i)]

/-- The Dirac masses at the terms of a convergent sequence form a tight set of measures. -/
theorem _root_.Filter.Tendsto.isTightMeasureSet_range_dirac {β : Type*} [MeasurableSpace β]
    [TopologicalSpace β] [R1Space β] [OpensMeasurableSpace β] {x : ℕ → β} {y : β}
    (h : Tendsto x atTop (𝓝 y)) : IsTightMeasureSet (range fun n ↦ Measure.dirac (x n)) :=
  isTightMeasureSet_range_dirac_iff.2 ⟨_, h.isCompact_insert_range,
    fun n ↦ mem_insert_of_mem _ (mem_range_self n)⟩

/-- The Dirac masses at infinitely many points with mutual distances bounded below by a positive
constant do not form a tight set of measures. -/
theorem not_isTightMeasureSet_range_dirac_of_pairwise_le_dist {ι β : Type*} [MeasurableSpace β]
    [PseudoMetricSpace β] [Infinite ι] {x : ι → β} {ε : ℝ} (hε : 0 < ε)
    (hx : Pairwise fun i j ↦ ε ≤ dist (x i) (x j)) :
    ¬IsTightMeasureSet (range fun i ↦ Measure.dirac (x i)) := by
  intro h
  obtain ⟨K, hK, hKx⟩ := h.exists_isCompact_forall_mem_of_dirac
  -- With the discrete topology on `ι`, the map `x` into the metric quotient of the space is a
  -- closed embedding, hence proper.
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hfin := (Metric.isClosedEmbedding_of_pairwise_le_dist (f := SeparationQuotient.mk ∘ x) hε
    (by simpa only [Function.comp_apply, SeparationQuotient.dist_mk] using hx)).isCompact_preimage
    (hK.image SeparationQuotient.continuous_mk)
  rw [eq_univ_of_forall (s := SeparationQuotient.mk ∘ x ⁻¹' _) fun i ↦ mem_image_of_mem _ (hKx i),
    isCompact_iff_finite] at hfin
  exact infinite_univ hfin

end TauCeti

end
