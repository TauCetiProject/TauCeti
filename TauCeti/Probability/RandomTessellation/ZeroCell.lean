/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomTessellation.TypicalFace

import TauCeti.Topology.Algebra.Module.SecondCountable
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Geometry.Convex.Tessellation.Measure
import TauCeti.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Integral.Prod.Chebyshev

/-!
# The zero cell of a stationary random tessellation

In this overview we assume a stationary random tessellation under a probability measure.
Almost surely exactly one cell contains the origin in its interior
(`TauCeti.IsStationaryTessellation.ae_existsUnique_mem_interior`). This is the *zero cell* `Z₀`.
Restricting cell intensity to sets with the origin in their interior gives its probability law
`MeasureTheory.Measure.zeroCellLaw`, also realized by the random compact set `Set.zeroCell`.

For the typical-cell interpretation in `ℝ^d`, assume finite cell intensity `γ^(d)`. Sample a
typical cell `Z` with its law weighted by `γ^(d) V_d(Z)`, then translate a conditionally uniform
point of that cell to the origin. This gives the zero-cell law. Thus for translation-invariant
`f ≥ 0`, `𝔼 f(Z₀) = γ^(d) 𝔼 [f(Z) V_d(Z)]`. The typical cell has mean volume `1 / γ^(d)`, and
Chebyshev's association inequality gives stochastic dominance of `V_d(Z₀)` over `V_d(Z)`.

The integral identities against `TauCeti.centredFaceMeasure` allow s-finite base measures,
infinite intensity and arbitrary windows in finite-dimensional real normed spaces. For a
measurable window under a probability measure, integrating volume gives the expected total
volume of cells centred in the window, equal to the window's volume.

## Main definitions

* `MeasureTheory.Measure.zeroCellLaw P X`: the law of the zero cell of the random tessellation `X`.
* `Set.zeroCell T`: the cell of `T` having the origin in its interior, or `{0}`.

## Main results

* `TauCeti.IsStationaryTessellation.ae_existsUnique_mem_interior`: almost surely a given point lies
  in the interior of exactly one cell.
* `TauCeti.IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw`: the zero-cell law is a
  probability measure.
* `TauCeti.IsRandomTessellation.aemeasurable_zeroCell` and
  `TauCeti.IsStationaryTessellation.map_zeroCell`: the zero cell is an a.e. measurable random
  compact set with law `MeasureTheory.Measure.zeroCellLaw`.
* `TauCeti.IsStationaryTessellation.lintegral_setLIntegral_centredFaceMeasure`: the zero cell is
  a volume-biased typical cell viewed from a conditionally uniform point.
* `TauCeti.IsStationaryTessellation.lintegral_mul_measure_centredFaceMeasure` and
  `TauCeti.IsStationaryTessellation.lintegral_zeroCell`: the volume bias of the zero cell.
* `TauCeti.IsStationaryTessellation.lintegral_inv_volume_zeroCellLaw` and
  `TauCeti.IsStationaryTessellation.lintegral_typicalFace_eq_div`: `γ^(d) = 𝔼 [V_d(Z₀)⁻¹]`, and the
  typical cell in terms of the zero cell.
* `TauCeti.IsStationaryTessellation.lintegral_measure_centredFaceMeasure_finrank` and
  `TauCeti.IsStationaryTessellation.lintegral_volume_centredFaceMeasure_unitCube`: integrating
  volume against the centred face measure gives the window volume, one for the unit cube.
* `TauCeti.IsStationaryTessellation.faceIntensity_dim_ne_zero` and
  `TauCeti.IsStationaryTessellation.lintegral_volume_typicalFace`: the cell intensity is positive,
  and the typical cell has mean volume `1 / γ^(d)`.
* `TauCeti.IsStationaryTessellation.zeroCellLaw_volume_le_le`,
  `TauCeti.IsStationaryTessellation.lintegral_comp_volume_typicalFace_le` and
  `TauCeti.IsStationaryTessellation.lintegral_volume_pow_typicalFace_le`: the volume of the
  zero cell stochastically dominates that of the typical cell, and its moments are at least as
  large.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, (10.3)–(10.4), p. 450,
  and §10.4, Theorems 10.4.1–10.4.3, pp. 493–495.
* G. Last, M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2017,
  Proposition 9.7, (9.20)–(9.21), p. 89.
* S. N. Chiu, D. Stoyan, W. S. Kendall, J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §9.3.3, (9.31)–(9.32).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module
open scoped ENNReal

namespace TauCeti

attribute [local instance] compactsMeasurableSpace

section Definitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {Ω : Type*} [MeasurableSpace Ω]

/-- The **law of the zero cell** of a random tessellation `X`: the measure
`A ↦ 𝔼 #{K ∈ X : 0 ∈ interior K, K ∈ A}`, the restriction of the intensity measure of the cells to
the nonempty compact sets having the origin in their interior. No choice of a cell is made, and the
measure is defined for every `X`; it is the law of a random cell when almost surely exactly one
cell has the origin in its interior. -/
def _root_.MeasureTheory.Measure.zeroCellLaw (P : Measure Ω) (X : Ω → Set (NonemptyCompacts E)) :
    Measure (NonemptyCompacts E) :=
  (Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω)).restrict
    {K | (0 : E) ∈ interior (K : Set E)}

open MeasureTheory.Measure (zeroCellLaw)

/-- The defining formula of `MeasureTheory.Measure.zeroCellLaw`. -/
theorem _root_.MeasureTheory.Measure.zeroCellLaw_def (P : Measure Ω)
    (X : Ω → Set (NonemptyCompacts E)) :
    zeroCellLaw P X = (Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω)).restrict
      {K | (0 : E) ∈ interior (K : Set E)} :=
  (rfl)

end Definitions

open MeasureTheory.Measure (zeroCellLaw zeroCellLaw_def)

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- Under the zero measure the zero-cell law is zero. -/
@[simp]
theorem zeroCellLaw_zero_left (X : Ω → Set (NonemptyCompacts E)) : zeroCellLaw 0 X = 0 := by
  simp [zeroCellLaw_def, Measure.intensity_def]

/-- For a test function a.e. measurable under the zero-cell law and an a.e. measurable cell
counting measure, the lower integral is the mean sum over cells whose interior contains zero. -/
theorem _root_.AEMeasurable.lintegral_zeroCellLaw_eq [T1Space E] [FirstCountableTopology E]
    (hX : AEMeasurable (fun ω ↦ faceMeasure (finrank ℝ E) (X ω)) P)
    {f : NonemptyCompacts E → ℝ≥0∞} (hf : AEMeasurable f (zeroCellLaw P X)) :
    ∫⁻ K, f K ∂zeroCellLaw P X = ∫⁻ ω, ∫⁻ K in {K | (0 : E) ∈ interior (K : Set E)}, f K
      ∂faceMeasure (finrank ℝ E) (X ω) ∂P := by
  have h0 := measurableSet_setOf_mem_interior (0 : E)
  rw [zeroCellLaw_def] at hf
  simp only [zeroCellLaw_def, ← lintegral_indicator h0]
  exact Measure.lintegral_intensity hX
    ((aemeasurable_indicator_iff h0).2 hf)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- The law of the zero cell gives to a measurable set `A` the mean number of cells which lie in `A`
and have the origin in their interior. -/
theorem IsRandomTessellation.zeroCellLaw_apply (hX : IsRandomTessellation P X)
    {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A) :
    zeroCellLaw P X A =
      ∫⁻ ω, ({K ∈ X ω | (0 : E) ∈ interior (K : Set E) ∧ K ∈ A}.encard : ℝ≥0∞) ∂P := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have := SecondCountableTopology.of_locallyCompact_module ℝ E
  have h0 := measurableSet_setOf_mem_interior (0 : E)
  rw [zeroCellLaw_def, Measure.restrict_apply hA,
    Measure.intensity_apply (hX.measurable_faceMeasure _).aemeasurable (hA.inter h0)]
  refine lintegral_congr_ae (hX.ae_isTessellation.mono fun ω hω ↦ ?_)
  simp only [faceMeasure_apply _ _ (hA.inter h0), hω.tessFaces_finrank]
  congr 2
  ext K
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- The zero cell of a random tessellation is an a.e. measurable random compact set. -/
theorem IsRandomTessellation.aemeasurable_zeroCell (hX : IsRandomTessellation P X) :
    AEMeasurable (fun ω ↦ zeroCell (X ω)) P := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have := SecondCountableTopology.of_locallyCompact_module ℝ E
  have := borelSpace_nonemptyCompacts E
  have h0 := measurableSet_setOf_mem_interior (0 : E)
  refine NullMeasurable.aemeasurable fun A hA ↦ ?_
  have hnull {B : Set (NonemptyCompacts E)} (hB : MeasurableSet B) :
      MeasurableSet {ω | faceMeasure (finrank ℝ E) (X ω) B = 0} :=
    (Measure.measurable_coe hB).comp (hX.measurable_faceMeasure _) (measurableSet_singleton 0)
  -- Either some cell in `A` has the origin in its interior, or no cell does and `{0} ∈ A`.
  refine ((hnull (hA.inter h0)).compl.union
    ((hnull h0).inter (.const ({0} ∈ A)))).nullMeasurableSet.congr ?_
  filter_upwards [hX.ae_isTessellation] with ω hω
  simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq,
    hω.faceMeasure_finrank_eq_zero_iff, mem_preimage]
  by_cases h : ∃ K ∈ X ω, (0 : E) ∈ interior (K : Set E)
  · have hiff : (∀ K ∈ X ω, ¬(K ∈ A ∧ (0 : E) ∈ interior (K : Set E))) ↔ zeroCell (X ω) ∉ A :=
      ⟨fun hA hz ↦ hA _ (zeroCell_mem h) ⟨hz, zero_mem_interior_zeroCell h⟩,
        fun hz K hK hKA ↦ hz (hω.zeroCell_eq hK hKA.2 ▸ hKA.1)⟩
    rw [hiff, not_not, or_iff_left fun h' ↦ ?_]
    obtain ⟨K, hK, h0K⟩ := h
    exact h'.1 K hK h0K
  · rw [zeroCell_eq_singleton h]
    push Not at h
    exact ⟨fun h' ↦ h'.resolve_left (not_not.2 fun K hK hKA ↦ h K hK hKA.2) |>.2,
      fun h' ↦ .inr ⟨h, h'⟩⟩

/-- If a function is a.e. measurable, a.e. positive and has finite integral under the zero-cell
law of a stationary random tessellation, then the base measure `P` is σ-finite. -/
theorem IsStationaryTessellation.sigmaFinite_of_lintegral_zeroCellLaw_ne_top
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    {f : NonemptyCompacts E → ℝ≥0∞} (hf : AEMeasurable f (zeroCellLaw P X))
    (hf0 : ∀ᵐ K ∂zeroCellLaw P X, f K ≠ 0)
    (hfin : ∫⁻ K, f K ∂zeroCellLaw P X ≠ ∞) : SigmaFinite P := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · infer_instance
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
  have := SecondCountableTopology.of_locallyCompact_module ℝ E
  obtain ⟨g, hg, hg0, heq⟩ := hf.exists_ae_eq_range_subset (t := {x | x ≠ 0}) hf0 ⟨1, one_ne_zero⟩
  rw [lintegral_congr_ae heq] at hfin
  have h0 := measurableSet_setOf_mem_interior (0 : E)
  have hg := hg.indicator h0
  have hsh (x : E) := NonemptyCompacts.measurable_shift_left (-x)
  have hgs (x : E) : Measurable fun K ↦
      {K : NonemptyCompacts E | (0 : E) ∈ interior (K : Set E)}.indicator g
        (NonemptyCompacts.shift (-x, K)) := hg.comp (hsh x)
  -- For each `n`, sum `g (K - x)` over the cells `K` with interior point `x`, the `n`-th point of a
  -- dense sequence; by stationarity the mean of this sum does not depend on `x`.
  refine sigmaFinite_of_ae_exists_ne_zero (f := fun (n : ℕ) ω ↦
    ∫⁻ K, {K : NonemptyCompacts E | (0 : E) ∈ interior (K : Set E)}.indicator g
      (NonemptyCompacts.shift (-denseSeq E n, K)) ∂faceMeasure (finrank ℝ E) (X ω))
    (fun n ↦ ((Measure.measurable_lintegral (hgs _)).comp
      (hX.measurable_faceMeasure _)).aemeasurable) (fun n ↦ ?_) ?_
  · rwa [← Measure.lintegral_intensity (hX.measurable_faceMeasure _).aemeasurable
      (hgs _).aemeasurable, ← lintegral_map hg (hsh _),
      hs.map_shift_intensity_faceMeasure hX, lintegral_indicator h0, ← zeroCellLaw_def]
  · filter_upwards [hX.ae_isTessellation] with ω hω
    obtain ⟨K, hK, -⟩ := hω.exists_mem 0
    obtain ⟨n, hn⟩ := (denseRange_denseSeq E).exists_mem_open isOpen_interior
      (hω.interior_nonempty K hK)
    refine ⟨n, fun h ↦ ?_⟩
    rw [lintegral_eq_zero_iff (hgs _), Filter.EventuallyEq, ae_iff,
      hω.faceMeasure_finrank_eq_zero_iff] at h
    refine h K hK ((indicator_of_mem (?_ : _ ∈ {K | _}) g).trans_ne (hg0 (mem_range_self _)))
    rwa [mem_ofPred_eq, NonemptyCompacts.mem_interior_shift, zero_sub, neg_neg]

end General

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- **Almost surely, a given point lies in the interior of exactly one cell** of a stationary
random tessellation (Schneider–Weil, p. 493). -/
theorem IsStationaryTessellation.ae_existsUnique_mem_interior [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (x : E) :
    ∀ᵐ ω ∂P, ∃! K, K ∈ X ω ∧ x ∈ interior (K : Set E) := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp
  borelize E
  set N := fun ω ↦ faceMeasure (finrank ℝ E) (X ω)
  have hN : Measurable N := hX.measurable_faceMeasure _
  set U : E → Set (NonemptyCompacts E) := fun y ↦ {K | y ∈ interior (K : Set E)}
  have hU (y : E) : MeasurableSet (U y) := measurableSet_setOf_mem_interior y
  -- By stationarity the probability that `y` is interior to no cell does not depend on `y`.
  have hconst (y : E) : P {ω | N ω (U y) = 0} = P {ω | N ω (U 0) = 0} := by
    have hH : MeasurableSet {ν : Measure (NonemptyCompacts E) | ν (U 0) = 0} :=
      Measure.measurable_coe (hU 0) (measurableSet_singleton 0)
    have hsh := NonemptyCompacts.measurable_shift_left (-y)
    have h := congr($(hs.map_shift_faceMeasure_eq hX (finrank ℝ E) (-y)) {ν | ν (U 0) = 0})
    rw [Measure.map_apply (f := fun ω ↦ (N ω).map fun K ↦ NonemptyCompacts.shift (-y, K))
      ((Measure.measurable_map _ hsh).comp hN) hH, Measure.map_apply hN hH] at h
    rw [← preimage_ofPred_eq (p := fun ν : Measure (NonemptyCompacts E) ↦ ν (U 0) = 0), ← h]
    congr 1
    ext ω
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, Measure.map_apply hsh (hU 0)]
    simp only [U, preimage_ofPred_eq, NonemptyCompacts.mem_interior_shift, zero_sub, neg_neg, N]
  -- This probability integrates to zero, since almost no point lies in the interior of no cell.
  have hZ := hN.measurableSet_setOf_measure_mem_interior_eq_zero
  set μ : Measure E := Measure.addHaar
  have hint : ∫⁻ y, P {ω | N ω (U y) = 0} ∂μ = 0 := by
    refine (Measure.prod_apply hZ).symm.trans ((Measure.prod_apply_symm hZ).trans ?_)
    refine lintegral_eq_zero_of_ae_eq_zero (hX.ae_isTessellation.mono fun ω hω ↦ ?_)
    exact (congrArg μ (ext fun y ↦ hω.faceMeasure_finrank_eq_zero_iff)).trans
      (hω.measure_setOf_forall_notMem_interior μ)
  simp only [hconst, lintegral_const, mul_eq_zero, Measure.measure_univ_eq_zero,
    NeZero.ne μ, or_false] at hint
  filter_upwards [hX.ae_isTessellation, measure_eq_zero_iff_ae_notMem.1 ((hconst x).trans hint)]
    with ω hω hxω
  replace hxω := mt hω.faceMeasure_finrank_eq_zero_iff.2 hxω
  push Not at hxω
  obtain ⟨K, hK, hxK : x ∈ interior (K : Set E)⟩ := hxω
  refine ⟨K, ⟨hK, hxK⟩, fun L hL ↦ by_contra fun hne ↦ ?_⟩
  exact disjoint_left.1 (hω.pairwise_disjoint_interior hL.1 hK hne) hL.2 hxK

/-- Almost surely, the cells of a stationary random tessellation having the origin in their
interior are counted by the point mass at the zero cell. -/
private theorem IsStationaryTessellation.ae_restrict_faceMeasure_eq_dirac [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) :
    ∀ᵐ ω ∂P, (faceMeasure (finrank ℝ E) (X ω)).restrict {K | (0 : E) ∈ interior (K : Set E)} =
      Measure.dirac (zeroCell (X ω)) := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp
  have := borelSpace_nonemptyCompacts E
  filter_upwards [hX.ae_isTessellation, hs.ae_existsUnique_mem_interior hX 0] with ω hω h0
  obtain ⟨K, ⟨hK, h0K⟩, huniq⟩ := h0
  have hKX : {K : NonemptyCompacts E | (0 : E) ∈ interior (K : Set E)} ∩ X ω = {K} :=
    ext fun L ↦ ⟨fun hL ↦ huniq L ⟨hL.2, hL.1⟩, fun hL ↦ hL ▸ ⟨h0K, hK⟩⟩
  rw [hω.faceMeasure_finrank, Measure.restrict_restrict (measurableSet_setOf_mem_interior 0), hKX,
    hω.zeroCell_eq hK h0K, Measure.restrict_singleton, Measure.count_singleton, one_smul]

/-- The zero cell of a stationary tessellation has law `MeasureTheory.Measure.zeroCellLaw`. -/
theorem IsStationaryTessellation.map_zeroCell [SFinite P] (hs : IsStationaryTessellation P X)
    (hX : IsRandomTessellation P X) :
    P.map (fun ω ↦ zeroCell (X ω)) = zeroCellLaw P X := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map' (measurable_one.indicator hA).aemeasurable hX.aemeasurable_zeroCell,
    (hX.measurable_faceMeasure _).aemeasurable.lintegral_zeroCellLaw_eq
      (measurable_one.indicator hA).aemeasurable]
  refine lintegral_congr_ae ((hs.ae_restrict_faceMeasure_eq_dirac hX).mono fun ω hω ↦ ?_)
  simp only [hω, lintegral_dirac' _ (measurable_one.indicator hA)]

/-- The zero-cell law of a stationary random tessellation has the total mass of `P`. -/
theorem IsStationaryTessellation.zeroCellLaw_univ (hs : IsStationaryTessellation P X)
    (hX : IsRandomTessellation P X) : zeroCellLaw P X univ = P univ := by
  by_cases hP : SFinite P
  · rw [← hs.map_zeroCell hX, Measure.map_apply_of_aemeasurable hX.aemeasurable_zeroCell
      MeasurableSet.univ, preimage_univ]
  · -- Both measures are infinite, as otherwise `P` would be s-finite.
    have h : P univ = ∞ := by
      by_contra h
      have : IsFiniteMeasure P := ⟨lt_top_iff_ne_top.2 h⟩
      exact hP inferInstance
    rw [h]
    by_contra h'
    have := hs.sigmaFinite_of_lintegral_zeroCellLaw_ne_top hX aemeasurable_const
      (f := fun _ ↦ 1) (.of_forall fun _ ↦ one_ne_zero) (by simpa using h')
    exact hP inferInstance

/-- **The zero cell is a cell** (Schneider–Weil, p. 493): the zero-cell law of a stationary random
tessellation under a probability measure is a probability measure. -/
theorem IsStationaryTessellation.isProbabilityMeasure_zeroCellLaw [IsProbabilityMeasure P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) :
    IsProbabilityMeasure (zeroCellLaw P X) :=
  ⟨(hs.zeroCellLaw_univ hX).trans measure_univ⟩

/-- For a stationary random tessellation it makes no difference in the zero-cell law whether the
origin is required to lie in the interior of the cell or only in the cell. -/
theorem IsStationaryTessellation.zeroCellLaw_eq_restrict_setOf_mem [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) :
    zeroCellLaw P X = (Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω)).restrict
      {K | (0 : E) ∈ K} := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp [Measure.intensity_def]
  borelize E
  have := borelSpace_nonemptyCompacts E
  have h0 := measurableSet_setOf_mem_interior (0 : E)
  have h1 : MeasurableSet {K : NonemptyCompacts E | (0 : E) ∈ K} := by
    simpa using (NonemptyCompacts.isClosed_supersets ({0} : Set E)).measurableSet
  rw [zeroCellLaw_def]
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · exact measure_mono_null (fun (K : NonemptyCompacts E) hK ↦
      hK.2 (interior_subset (s := (K : Set E)) hK.1)) measure_empty
  · rw [(hX.measurable_faceMeasure _).aemeasurable.intensity_apply_eq_zero_iff
      (h1.diff h0).nullMeasurableSet]
    filter_upwards [hX.ae_isTessellation, hs.ae_existsUnique_mem_interior hX 0] with ω hω h
    obtain ⟨K, ⟨hK, h0K⟩, -⟩ := h
    rw [hω.faceMeasure_finrank_eq_zero_iff]
    rintro L hL ⟨h0L, h0L'⟩
    have hne : K ≠ L := fun h ↦ h0L' (h ▸ h0K)
    exact disjoint_left.1 (hω.disjoint_interior_of_ne hK hL hne) h0K h0L

end Finite

section VolumeBias

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}
  {c : NonemptyCompacts E → E}

/-- **Mass transport between the cells and the zero cell.** Let `A` be a measurable set of nonempty
compact sets. Moving each point `x` of each cell `F ∈ A` to the origin and integrating `f (F - x)`
over `x ∈ F` gives the integral of `f F * μ {x | F + x ∈ A}` over the cells `F` containing the
origin. -/
private theorem IsStationaryTessellation.lintegral_setLIntegral_shift_neg [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (μ : Measure E) [μ.IsAddHaarMeasure] {A : Set (NonemptyCompacts E)} (hA : MeasurableSet A)
    {f : NonemptyCompacts E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ F in A, ∫⁻ x in (F : Set E), f (NonemptyCompacts.shift (-x, F)) ∂μ
        ∂Measure.intensity P (fun ω ↦ faceMeasure (finrank ℝ E) (X ω)) =
      ∫⁻ F, f F * μ {x | NonemptyCompacts.shift (x, F) ∈ A} ∂zeroCellLaw P X := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp [Measure.intensity_def]
  classical
  have := borelSpace_nonemptyCompacts E
  have := hX.sFinite_intensity_faceMeasure (finrank ℝ E)
  have hmem : MeasurableSet {p : E × NonemptyCompacts E | p.1 ∈ p.2} :=
    NonemptyCompacts.isClosed_setOfPred_mem.measurableSet
  have h0 : MeasurableSet {K : NonemptyCompacts E | (0 : E) ∈ K} := measurable_prodMk_left hmem
  set Θ := Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω)
  have hΘ (x : E) : Θ.map (fun K ↦ NonemptyCompacts.shift (x, K)) = Θ :=
    hs.map_shift_intensity_faceMeasure hX (finrank ℝ E) x
  -- The transport from `x` to the cell `F`.
  set g : E × NonemptyCompacts E → ℝ≥0∞ := {p | p.2 ∈ A ∧ p.1 ∈ p.2}.indicator
    fun p ↦ f (NonemptyCompacts.shift (-p.1, p.2))
  have hg : Measurable g :=
    (hf.comp (NonemptyCompacts.measurable_shift.comp
      (measurable_fst.neg.prodMk measurable_snd))).indicator ((measurable_snd hA).inter hmem)
  calc _ = ∫⁻ F, ∫⁻ x, g (x, F) ∂μ ∂Θ := by
        simp only [← lintegral_indicator hA, ← lintegral_indicator (NonemptyCompacts.isCompact _
          |>.measurableSet)]
        refine lintegral_congr fun F ↦ ?_
        by_cases hF : F ∈ A <;> simp [g, indicator_apply, hF]
    _ = ∫⁻ x, ∫⁻ F, g (x, F) ∂Θ ∂μ :=
        (lintegral_lintegral_swap (f := fun x F ↦ g (x, F)) hg.aemeasurable).symm
    -- Translate the cells by `x`: this moves the point `0` of `F` to the point `x` of `F + x`.
    _ = ∫⁻ x, ∫⁻ F, g (x, NonemptyCompacts.shift (x, F)) ∂Θ ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        conv_lhs => rw [← hΘ x]
        exact lintegral_map (hg.comp measurable_prodMk_left)
          (NonemptyCompacts.measurable_shift_left x)
    _ = ∫⁻ F, ∫⁻ x, g (x, NonemptyCompacts.shift (x, F)) ∂μ ∂Θ :=
        lintegral_lintegral_swap (f := fun x F ↦ g (x, NonemptyCompacts.shift (x, F)))
          (hg.comp (measurable_fst.prodMk NonemptyCompacts.measurable_shift)).aemeasurable
    _ = ∫⁻ F, {K : NonemptyCompacts E | (0 : E) ∈ K}.indicator
          (fun F ↦ f F * μ {x | NonemptyCompacts.shift (x, F) ∈ A}) F ∂Θ := by
        refine lintegral_congr fun F ↦ ?_
        have hAF : MeasurableSet {x | NonemptyCompacts.shift (x, F) ∈ A} :=
          (NonemptyCompacts.measurable_shift.comp measurable_prodMk_right) hA
        by_cases hF : (0 : E) ∈ F <;>
          simp [g, indicator_apply, hF, NonemptyCompacts.mem_shift, ← lintegral_indicator_const hAF]
    _ = _ := by rw [lintegral_indicator h0, hs.zeroCellLaw_eq_restrict_setOf_mem hX]

/-- The uniform-point identity for measurable test functions. -/
private theorem IsStationaryTessellation.lintegral_setLIntegral_centredFaceMeasure_of_measurable
    [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : Set E)
    {f : NonemptyCompacts E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ K, ∫⁻ x in (K : Set E), f (NonemptyCompacts.shift (-x, K)) ∂μ
        ∂centredFaceMeasure P X c (finrank ℝ E) U = μ U * ∫⁻ K, f K ∂zeroCellLaw P X := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp [centredFaceMeasure_def, Measure.intensity_def]
  have := borelSpace_nonemptyCompacts E
  have := hX.sFinite_intensity_faceMeasure (finrank ℝ E)
  set Θ := Measure.intensity P fun ω ↦ faceMeasure (finrank ℝ E) (X ω)
  -- `G K` is the inner integral; it does not change under translations of `K`.
  set G : NonemptyCompacts E → ℝ≥0∞ := fun K ↦
    ∫⁻ x in (K : Set E), f (NonemptyCompacts.shift (-x, K)) ∂μ
  have hGm : Measurable G := by
    simp only [G, ← lintegral_indicator (NonemptyCompacts.isCompact _ |>.measurableSet)]
    exact Measurable.lintegral_prod_left' (f := {p : E × NonemptyCompacts E | p.1 ∈ p.2}.indicator
      fun p ↦ f (NonemptyCompacts.shift (-p.1, p.2)))
      ((hf.comp (NonemptyCompacts.measurable_shift.comp
        (measurable_fst.neg.prodMk measurable_snd))).indicator
          NonemptyCompacts.isClosed_setOfPred_mem.measurableSet)
  have hGc (K : NonemptyCompacts E) : G (NonemptyCompacts.center c K) = G K := by
    classical
    simp only [G, ← lintegral_indicator (NonemptyCompacts.isCompact _ |>.measurableSet)]
    refine Eq.trans (lintegral_congr fun x ↦ ?_) (lintegral_add_right_eq_self _ (c K))
    simp only [indicator_apply, SetLike.mem_coe, NonemptyCompacts.center_eq_shift,
      NonemptyCompacts.mem_shift, NonemptyCompacts.shift_shift, sub_neg_eq_add, neg_add_rev]
  -- A measurable set `A` of cells which replaces the possibly nonmeasurable condition `c F ∈ U`.
  set A := toMeasurable Θ (c ⁻¹' U) ∩ c ⁻¹' toMeasurable μ U
  have hA : MeasurableSet A :=
    (measurableSet_toMeasurable _ _).inter (hc.measurable (measurableSet_toMeasurable _ _))
  have hUA : c ⁻¹' U ⊆ A :=
    subset_inter (subset_toMeasurable _ _) (preimage_mono (subset_toMeasurable _ _))
  have hΘA : Θ.restrict A = Θ.restrict (c ⁻¹' U) :=
    le_antisymm ((Measure.restrict_mono inter_subset_left le_rfl).trans_eq
      (Measure.restrict_toMeasurable_of_sfinite _)) (Measure.restrict_mono hUA le_rfl)
  have hμA (F : NonemptyCompacts E) : μ {x | NonemptyCompacts.shift (x, F) ∈ A} = μ U := by
    refine le_antisymm ?_ ?_
    · refine (measure_mono fun x hx ↦ ?_).trans_eq
        ((measure_preimage_add μ (c F) (toMeasurable μ U)).trans (measure_toMeasurable U))
      simpa only [mem_preimage, hc.apply_shift] using hx.2
    · refine (measure_preimage_add μ (c F) U).symm.trans_le (measure_mono fun x hx ↦ hUA ?_)
      simpa only [mem_preimage, hc.apply_shift] using hx
  rw [centredFaceMeasure_def, lintegral_map hGm (NonemptyCompacts.measurable_center hc.measurable),
    ← hΘA]
  simp only [hGc, G]
  rw [hs.lintegral_setLIntegral_shift_neg hX μ hA hf]
  simp only [hμA, lintegral_mul_const _ hf, mul_comm (μ U)]

/-- **Volume bias and translation to a uniform point** (compare Schneider–Weil, proof of
Theorem 10.4.1). For `f` a.e. measurable under the zero-cell law, integrate `f (K - x)` over
`x ∈ K`, then over the centred face measure for the window `U`.
The result is `μ U` times the integral against the zero-cell law. Neither side need be finite
and `U` need not be measurable. -/
theorem IsStationaryTessellation.lintegral_setLIntegral_centredFaceMeasure [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : Set E)
    {f : NonemptyCompacts E → ℝ≥0∞} (hf : AEMeasurable f (zeroCellLaw P X)) :
    ∫⁻ K, ∫⁻ x in (K : Set E), f (NonemptyCompacts.shift (-x, K)) ∂μ
        ∂centredFaceMeasure P X c (finrank ℝ E) U = μ U * ∫⁻ K, f K ∂zeroCellLaw P X := by
  classical
  -- Bound the test function from both sides by changing its representative on a null set.
  obtain ⟨s, hsbad, hsm, hsnull⟩ := exists_measurable_superset_of_null hf.ae_eq_mk
  let g (a : ℝ≥0∞) := s.piecewise (fun _ ↦ a) (hf.mk f)
  have heq (a : ℝ≥0∞) : f =ᵐ[zeroCellLaw P X] g a := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsnull, hf.ae_eq_mk] with K hK h
    exact h.trans (piecewise_eq_of_notMem _ _ _ hK).symm
  have h (a : ℝ≥0∞) := hs.lintegral_setLIntegral_centredFaceMeasure_of_measurable hX hc μ U
    (f := g a) (measurable_const.piecewise hsm hf.measurable_mk)
  have bounds (K : NonemptyCompacts E) : g 0 K ≤ f K ∧ f K ≤ g ∞ K := by
    by_cases hK : K ∈ s
    · simp [g, hK]
    · have he : f K = hf.mk f K := by_contra fun hn ↦ hK (hsbad hn)
      simp [g, hK, he]
  refine le_antisymm ?_ ?_
  · rw [lintegral_congr_ae (heq ∞), ← h ∞]
    exact lintegral_mono fun K ↦ lintegral_mono fun x ↦ (bounds _).2
  · rw [lintegral_congr_ae (heq 0), ← h 0]
    exact lintegral_mono fun K ↦ lintegral_mono fun x ↦ (bounds _).1

/-- **Volume bias of the zero cell** (Schneider–Weil, Theorem 10.4.1). For a stationary random
tessellation, a window `U` and a translation-invariant function `f ≥ 0`, the lower
integral of `f K * μ K` over the centred cells with centre in `U` is `μ U` times the lower integral
of `f` against the zero-cell law. Neither side need be finite, and `f` need not be measurable. -/
theorem IsStationaryTessellation.lintegral_mul_measure_centredFaceMeasure [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : Set E)
    {f : NonemptyCompacts E → ℝ≥0∞} (hfi : ∀ x K, f (NonemptyCompacts.shift (x, K)) = f K) :
    ∫⁻ K, f K * μ K ∂centredFaceMeasure P X c (finrank ℝ E) U =
      μ U * ∫⁻ K, f K ∂zeroCellLaw P X := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp [centredFaceMeasure_def, Measure.intensity_def]
  have hμ := μ.measurable_measure_coe_nonemptyCompacts
  refine le_antisymm ?_ ?_
  · -- Take a measurable minorant under the volume-weighted measure, then centre it.
    let ν := centredFaceMeasure P X c (finrank ℝ E) U
    have density := lintegral_withDensity_eq_lintegral_mul_non_measurable ν hμ
      (.of_forall fun K ↦ K.isCompact.measure_lt_top)
    obtain ⟨h, hh, hhf, heq⟩ := exists_measurable_le_lintegral_eq
      (ν.withDensity fun K ↦ μ K) f
    have hcent := NonemptyCompacts.measurable_center hc.measurable
    have hhm : Measurable fun K ↦ h (NonemptyCompacts.center c K) := hh.comp hcent
    rw [density f, density h] at heq
    simp only [Pi.mul_apply, mul_comm (μ _)] at heq
    refine heq.trans_le ?_
    trans μ U * ∫⁻ K, h (NonemptyCompacts.center c K) ∂zeroCellLaw P X
    · rw [← hs.lintegral_setLIntegral_centredFaceMeasure hX hc μ U hhm.aemeasurable]
      simp only [hc.center_shift, setLIntegral_const, ν]
      rw [centredFaceMeasure_def, lintegral_map (f := fun K ↦ h K * μ K) (hh.mul hμ) hcent,
        lintegral_map (f := fun K ↦ h (NonemptyCompacts.center c K) * μ K) (hhm.mul hμ) hcent]
      simp only [hc.center_center, le_refl]
    · gcongr with K
      simpa only [NonemptyCompacts.center_eq_shift, hfi] using hhf (NonemptyCompacts.center c K)
  · obtain ⟨h, hh, hhf, heq⟩ := exists_measurable_le_lintegral_eq (zeroCellLaw P X) f
    rw [heq, ← hs.lintegral_setLIntegral_centredFaceMeasure hX hc μ U hh.aemeasurable]
    gcongr with K
    exact (setLIntegral_mono' K.isCompact.measurableSet fun x _ ↦ hhf _).trans_eq
      (by simp only [hfi, setLIntegral_const])

/-- For a translation-invariant function `f ≥ 0`, the lower integral of `f` over the centred cells
with centre in `U` is `μ U` times the lower integral of `f K / μ K` against the zero-cell law. -/
theorem IsStationaryTessellation.lintegral_centredFaceMeasure_finrank [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : Set E)
    {f : NonemptyCompacts E → ℝ≥0∞} (hfi : ∀ x K, f (NonemptyCompacts.shift (x, K)) = f K) :
    ∫⁻ K, f K ∂centredFaceMeasure P X c (finrank ℝ E) U =
      μ U * ∫⁻ K, f K / μ K ∂zeroCellLaw P X := by
  obtain rfl | _ := hX.eq_zero_or_finiteDimensional
  · simp [centredFaceMeasure_def, Measure.intensity_def]
  rw [← hs.lintegral_mul_measure_centredFaceMeasure hX hc μ U fun x K ↦ by
    rw [hfi, μ.measure_coe_shift]]
  -- Almost every centred cell has nonzero measure, as a translate of a cell.
  have h : ∀ᵐ (K : NonemptyCompacts E) ∂centredFaceMeasure P X c (finrank ℝ E) U,
      μ (K : Set E) ≠ 0 := by
    have := borelSpace_nonemptyCompacts E
    have hm : MeasurableSet {K : NonemptyCompacts E | μ (K : Set E) ≠ 0} :=
      μ.measurable_measure_coe_nonemptyCompacts (measurableSet_singleton 0).compl
    rw [centredFaceMeasure_def,
      ae_map_iff (NonemptyCompacts.measurable_center hc.measurable).aemeasurable hm]
    refine ae_restrict_of_ae (hX.ae_interior_nonempty_intensity_faceMeasure.mono fun K hK ↦ ?_)
    rw [NonemptyCompacts.center_eq_shift, μ.measure_coe_shift]
    exact (Measure.measure_pos_of_nonempty_interior μ hK).ne'
  exact lintegral_congr_ae (h.mono fun K hK ↦
    (ENNReal.div_mul_cancel hK K.isCompact.measure_ne_top).symm)

/-- Integrating cell volume against the centred face measure for any window `U` gives
`μ U * P univ`. For measurable `U` under a probability measure this is the expected total
volume of cells with centre in `U`, even when the expected number of cells is infinite. -/
theorem IsStationaryTessellation.lintegral_measure_centredFaceMeasure_finrank [SFinite P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (μ : Measure E) [μ.IsAddHaarMeasure] (U : Set E) :
    ∫⁻ K, μ K ∂centredFaceMeasure P X c (finrank ℝ E) U = μ U * P univ := by
  simpa [hs.zeroCellLaw_univ hX] using
    hs.lintegral_mul_measure_centredFaceMeasure hX hc μ U (f := fun _ ↦ 1) fun _ _ ↦ rfl

end VolumeBias

section Euclidean

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Set (NonemptyCompacts (EuclideanSpace ℝ (Fin d)))}
  {c : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}

/-- **The cells with centre in the unit cube have mean total volume one** (Schneider–Weil,
(10.3)), for a stationary random tessellation of `ℝ^d` under a probability measure. -/
theorem IsStationaryTessellation.lintegral_volume_centredFaceMeasure_unitCube
    [IsProbabilityMeasure P] (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) :
    ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂centredFaceMeasure P X c d (unitCube d) =
      1 := by
  simpa using hs.lintegral_measure_centredFaceMeasure_finrank hX hc volume (unitCube d)

/-- **The cell intensity is positive.** A stationary random tessellation of `ℝ^d` under a nonzero
measure has cells, so its cell intensity `γ^(d)` is nonzero. -/
theorem IsStationaryTessellation.faceIntensity_dim_ne_zero [NeZero P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X)
    (hc : IsCentreFunction c) : faceIntensity P X c d ≠ 0 := by
  intro h0
  have := hs.sigmaFinite_of_faceIntensity_ne_top hX hc (h0 ▸ ENNReal.zero_ne_top)
  have h := hs.lintegral_measure_centredFaceMeasure_finrank hX hc volume (unitCube d)
  rw [faceIntensity_def, Measure.measure_univ_eq_zero] at h0
  simp only [finrank_euclideanSpace_fin, h0, lintegral_zero_measure, volume_unitCube, one_mul] at h
  exact NeZero.ne P (Measure.measure_univ_eq_zero.mp h.symm)

/-- **Mean volume of the typical cell** (Schneider–Weil, (10.4)). For a stationary random
tessellation of `ℝ^d` under a probability measure, the typical cell has mean volume `1 / γ^(d)`. For
infinite cell intensity `γ^(d)` the typical cell is the zero measure, and both sides are `0`. -/
theorem IsStationaryTessellation.lintegral_volume_typicalFace [IsProbabilityMeasure P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c) :
    ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂typicalFace P X c d =
      (faceIntensity P X c d)⁻¹ := by
  rw [typicalFace_def, lintegral_smul_measure,
    hs.lintegral_volume_centredFaceMeasure_unitCube hX hc, smul_eq_mul, mul_one]

/-- **Volume bias of the zero cell** on `ℝ^d` (Schneider–Weil, Theorem 10.4.1). For a stationary
random tessellation with finite cell intensity `γ^(d)`, the zero cell `Z₀` and the typical cell `Z`
satisfy `𝔼 f(Z₀) = γ^(d) 𝔼 [f(Z) V_d(Z)]` for every translation-invariant function `f ≥ 0`. -/
theorem IsStationaryTessellation.lintegral_zeroCell
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hfin : faceIntensity P X c d ≠ ∞) {f : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hfi : ∀ x K, f (NonemptyCompacts.shift (x, K)) = f K) :
    ∫⁻ K, f K ∂zeroCellLaw P X = faceIntensity P X c d *
      ∫⁻ K, f K * volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂typicalFace P X c d := by
  have := hs.sigmaFinite_of_faceIntensity_ne_top hX hc hfin
  rw [← smul_eq_mul, ← lintegral_smul_measure, faceIntensity_smul_typicalFace hfin]
  simpa using
    (hs.lintegral_mul_measure_centredFaceMeasure hX hc volume (unitCube d) hfi).symm

/-- **The cell intensity is the mean inverse volume of the zero cell**, `γ^(d) = 𝔼 [V_d(Z₀)⁻¹]`
(Last–Penrose, (9.21)), finite or not. -/
theorem IsStationaryTessellation.lintegral_inv_volume_zeroCellLaw
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c) :
    ∫⁻ K, (volume (K : Set (EuclideanSpace ℝ (Fin d))))⁻¹ ∂zeroCellLaw P X =
      faceIntensity P X c d := by
  by_cases hP : SFinite P
  · simpa [faceIntensity_def] using (hs.lintegral_centredFaceMeasure_finrank hX hc volume
      (unitCube d) (f := fun _ ↦ 1) fun _ _ ↦ rfl).symm
  · -- Both sides are infinite, as otherwise `P` would be σ-finite.
    trans ∞
    · by_contra h
      have := hs.sigmaFinite_of_lintegral_zeroCellLaw_ne_top hX
        (f := fun K ↦ (volume (K : Set (EuclideanSpace ℝ (Fin d))))⁻¹)
        volume.measurable_measure_coe_nonemptyCompacts.inv.aemeasurable
        (.of_forall fun K ↦ ENNReal.inv_ne_zero.2 K.isCompact.measure_ne_top) h
      exact hP inferInstance
    · by_contra h
      have := hs.sigmaFinite_of_faceIntensity_ne_top hX hc (Ne.symm h)
      exact hP inferInstance

/-- **The typical cell in terms of the zero cell** (Last–Penrose, (9.20)). For a stationary random
tessellation of `ℝ^d` and a translation-invariant function `f ≥ 0`,
`𝔼 f(Z) = 𝔼 [f(Z₀) / V_d(Z₀)] / 𝔼 [V_d(Z₀)⁻¹]`. For infinite cell intensity the typical cell is the
zero measure, and both sides are `0`. -/
theorem IsStationaryTessellation.lintegral_typicalFace_eq_div
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    {f : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hfi : ∀ x K, f (NonemptyCompacts.shift (x, K)) = f K) :
    ∫⁻ K, f K ∂typicalFace P X c d =
      (∫⁻ K, f K / volume (K : Set (EuclideanSpace ℝ (Fin d))) ∂zeroCellLaw P X) /
        ∫⁻ K, (volume (K : Set (EuclideanSpace ℝ (Fin d))))⁻¹ ∂zeroCellLaw P X := by
  rcases eq_or_ne (faceIntensity P X c d) ∞ with hfin | hfin
  · simp [typicalFace_def, hfin, hs.lintegral_inv_volume_zeroCellLaw hX hc]
  have := hs.sigmaFinite_of_faceIntensity_ne_top hX hc hfin
  have h := hs.lintegral_centredFaceMeasure_finrank hX hc volume (unitCube d) hfi
  rw [finrank_euclideanSpace_fin, volume_unitCube, one_mul] at h
  rw [hs.lintegral_inv_volume_zeroCellLaw hX hc, typicalFace_def, lintegral_smul_measure, h,
    smul_eq_mul, ENNReal.div_eq_inv_mul]

/-- **The volume of the zero cell stochastically dominates that of the typical cell**
(Schneider–Weil, Theorem 10.4.2): `𝔼 φ(V_d(Z)) ≤ 𝔼 φ(V_d(Z₀))` for every monotone
`φ : [0, ∞] → [0, ∞]`. For infinite cell intensity the left side is `0`. -/
theorem IsStationaryTessellation.lintegral_comp_volume_typicalFace_le [IsProbabilityMeasure P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Monotone φ) :
    ∫⁻ K, φ (volume (K : Set (EuclideanSpace ℝ (Fin d)))) ∂typicalFace P X c d ≤
      ∫⁻ K, φ (volume (K : Set (EuclideanSpace ℝ (Fin d)))) ∂zeroCellLaw P X := by
  rcases eq_or_ne (faceIntensity P X c d) ∞ with hfin | hfin
  · simp [typicalFace_def, hfin]
  have h0 := hs.faceIntensity_dim_ne_zero hX hc
  have := isProbabilityMeasure_typicalFace h0 hfin
  have hmono : Monovary (fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
      φ (volume (K : Set (EuclideanSpace ℝ (Fin d)))))
      fun K ↦ volume (K : Set (EuclideanSpace ℝ (Fin d))) := fun _ _ h ↦ hφ h.le
  -- Chebyshev's association inequality for the typical cell, multiplied by `γ^(d)`.
  have h := hmono.lintegral_mul_lintegral_le (typicalFace P X c d)
  rw [measure_univ, one_mul, hs.lintegral_volume_typicalFace hX hc, mul_comm,
    ENNReal.inv_mul_le_iff h0 hfin] at h
  rwa [hs.lintegral_zeroCell hX hc hfin fun x K ↦ by rw [volume.measure_coe_shift]]

/-- **Stochastic order of the volumes of the zero cell and the typical cell** (Schneider–Weil,
Theorem 10.4.2): `ℙ(V_d(Z₀) ≤ x) ≤ ℙ(V_d(Z) ≤ x)`, for finite cell intensity. -/
theorem IsStationaryTessellation.zeroCellLaw_volume_le_le [IsProbabilityMeasure P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (hfin : faceIntensity P X c d ≠ ∞) (x : ℝ≥0∞) :
    zeroCellLaw P X {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) ≤ x} ≤
      typicalFace P X c d {K | volume (K : Set (EuclideanSpace ℝ (Fin d))) ≤ x} := by
  have := isProbabilityMeasure_typicalFace (hs.faceIntensity_dim_ne_zero hX hc) hfin
  have := hs.isProbabilityMeasure_zeroCellLaw hX
  let V := fun K : NonemptyCompacts (EuclideanSpace ℝ (Fin d)) ↦
    volume (K : Set (EuclideanSpace ℝ (Fin d)))
  have hV : Measurable V := volume.measurable_measure_coe_nonemptyCompacts
  have hle : StochasticLE ((typicalFace P X c d).map V) ((zeroCellLaw P X).map V) := by
    rw [stochasticLE_def]
    intro s hsm hsu
    have hφ : Monotone (s.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
      hsu.monotone_indicator (monotone_const.monotoneOn s) fun _ _ ↦ zero_le_one
    simp only [← lintegral_indicator_one hsm, lintegral_map (measurable_one.indicator hsm) hV]
    exact hs.lintegral_comp_volume_typicalFace_le hX hc hφ
  have h := hle.measure_le_of_isLowerSet (by simp [Measure.map_apply hV])
    measurableSet_Iic (IsLowerSet.Iic x)
  simp only [Measure.map_apply hV measurableSet_Iic] at h
  exact h

/-- **Moments of the volumes of the zero cell and the typical cell** (Schneider–Weil, Theorem
10.4.3): `𝔼 [V_d(Z)^k] ≤ 𝔼 [V_d(Z₀)^k]` for every `k`. -/
theorem IsStationaryTessellation.lintegral_volume_pow_typicalFace_le [IsProbabilityMeasure P]
    (hs : IsStationaryTessellation P X) (hX : IsRandomTessellation P X) (hc : IsCentreFunction c)
    (k : ℕ) :
    ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ^ k ∂typicalFace P X c d ≤
      ∫⁻ K, volume (K : Set (EuclideanSpace ℝ (Fin d))) ^ k ∂zeroCellLaw P X :=
  hs.lintegral_comp_volume_typicalFace_le hX hc fun _ _ h ↦ pow_le_pow_left h k

end Euclidean

end TauCeti
