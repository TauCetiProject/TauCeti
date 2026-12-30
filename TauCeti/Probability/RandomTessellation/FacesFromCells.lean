/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomTessellation.Basic
import TauCeti.Analysis.Normed.Affine.NonemptyCompacts
import TauCeti.Geometry.Convex.Tessellation.Intersection
import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.NonemptyCompacts
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.MeasureTheory.Measure.Count.Range
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.LocallyFinite
import TauCeti.MeasureTheory.Measure.IntegerValued.Measurable
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.Probability.RandomClosedSet.Operations
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The faces of a tessellation are measurable functions of its cells

For a face-to-face tessellation of a real normed space, the face counting measure of every
dimension is a measurable function of the counting measure of the cells: there is one measurable
map `Φ` on measures, for each dimension `k`, with `faceMeasure k T = Φ (count.restrict T)` for all
face-to-face tessellations `T` (`TauCeti.exists_measurable_faceMeasure_eq`). Hence a map `X` into
the face-to-face tessellations is a random tessellation as soon as the counting measure of its
cells is measurable, and a random tessellation is stationary exactly when the law of the counting
measure of its cells is invariant under translations.

The `k`-faces are the nonempty intersections of finitely many cells whose affine hull has
dimension `k`. Only finitely many cells meet a given ball, so the cells can be enumerated
measurably, as `K₀, K₁, …`, from their counting measure. The intersections of the cells with
indices in the nonempty finite sets of natural numbers are then countably many random closed sets,
the dimension of the affine hull of a compact set is a measurable function of the set, and the
number of distinct values of countably many measurable functions in a measurable set is measurable.

## Main results

* `TauCeti.exists_measurable_faceMeasure_eq`: the face counting measures of a face-to-face
  tessellation are measurable functions of the counting measure of its cells.
* `TauCeti.measurable_faceMeasure_of_measurable_count_restrict` and
  `TauCeti.aemeasurable_faceMeasure_of_aemeasurable_count_restrict`: if the counting measure of the
  cells is (almost everywhere) measurable, then so are the face counting measures.
* `TauCeti.aemeasurable_pi_faceMeasure_iff`: the face counting measures are jointly almost
  everywhere measurable exactly when the counting measure of the cells is.
* `TauCeti.isRandomTessellation_iff_measurable_count_restrict`: a map into the face-to-face
  tessellations is a random tessellation exactly when the counting measure of its cells is
  measurable.
* `TauCeti.isStationaryTessellation_iff_map_shift_count_restrict` and
  `TauCeti.IsRandomTessellation.isStationaryTessellation_iff_map_shift_count_restrict`:
  stationarity is translation invariance of the law of the counting measure of the cells.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Lemma 10.1.2, p. 448.
-/

public section

open MeasureTheory Set TopologicalSpace Module
open scoped ENNReal

namespace TauCeti

attribute [local instance] compactsMeasurableSpace fellMeasurableSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- The compact sets that meet the closed ball of radius `n` about the origin. -/
private def window (E : Type*) [NormedAddCommGroup E] (n : ℕ) : Set (NonemptyCompacts E) :=
  {K | ((K : Set E) ∩ Metric.closedBall 0 n).Nonempty}

private theorem measurableSet_window (n : ℕ) : MeasurableSet (window E n) := by
  have := borelSpace_nonemptyCompacts E
  exact (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed
    Metric.isClosed_closedBall).measurableSet

private theorem iUnion_window : ⋃ n, window E n = univ := by
  refine eq_univ_of_forall fun K ↦ mem_iUnion.2 ?_
  obtain ⟨x, hx⟩ := K.nonempty
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact ⟨n, x, hx, mem_closedBall_zero_iff.2 hn⟩

variable [NormedSpace ℝ E]

/-- The nonempty intersections of finitely many atoms of the measure `μ` whose affine hull has
dimension `k`. -/
private def atomFaces (k : ℕ) (μ : Measure (NonemptyCompacts E)) : Set (NonemptyCompacts E) :=
  {F | finrank ℝ (vectorSpan ℝ (F : Set E)) = k ∧
    ∃ s : Finset (NonemptyCompacts E), s.Nonempty ∧ (∀ K ∈ s, μ {K} ≠ 0) ∧
      (F : Set E) = ⋂ K ∈ s, (K : Set E)}

/-- If `C n` runs through the atoms of `μ` and the empty set, then the closed sets underlying
`atomFaces k μ` are the sets of dimension `k` among the intersections of finitely many `C n`. -/
private theorem toCloseds_image_inter_atomFaces {k : ℕ} {μ : Measure (NonemptyCompacts E)}
    {e : ℕ → Option (NonemptyCompacts E)} (he : ∀ K, μ {K} ≠ 0 ↔ ∃ n, e n = some K)
    (A : Set (NonemptyCompacts E)) :
    NonemptyCompacts.toCloseds '' (A ∩ {F | finrank ℝ (vectorSpan ℝ (F : Set E)) = k}) ∩
      range (fun s : {s : Finset ℕ // s.Nonempty} ↦
        s.val.inf fun n ↦ (e n).elim (⊥ : Closeds E) NonemptyCompacts.toCloseds) =
      NonemptyCompacts.toCloseds '' (atomFaces k μ ∩ A) := by
  classical
  ext G
  constructor
  · rintro ⟨⟨F, ⟨hFA, hFk⟩, rfl⟩, ⟨s, hs⟩, hF⟩
    have hF' : (F : Set E) =
        ⋂ n ∈ s, (((e n).elim ⊥ NonemptyCompacts.toCloseds : Closeds E) : Set E) := by
      rw [← NonemptyCompacts.coe_toCloseds, ← hF, Closeds.coe_finset_inf, Finset.inf_set_eq_iInter]
      simp only [Function.comp_apply]
    have hsome (n) (hn : n ∈ s) : ∃ K, e n = some K := by
      refine Option.ne_none_iff_exists'.1 fun h ↦ F.nonempty.ne_empty ?_
      rw [hF']
      exact subset_empty_iff.1 ((iInter₂_subset n hn).trans (by simp [h]))
    choose K hK using hsome
    refine ⟨F, ⟨⟨hFk, s.attach.image fun n ↦ K n.val n.property, hs.attach.image _, ?_, ?_⟩, hFA⟩,
      rfl⟩
    · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      rintro _ ⟨n, hn, rfl⟩
      exact (he _).2 ⟨n, hK n hn⟩
    · rw [hF']
      ext x
      simp only [mem_iInter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        forall_exists_index]
      refine ⟨?_, fun h n hn ↦ ?_⟩
      · rintro h _ n hn rfl
        simpa [hK n hn] using h n hn
      · simpa [hK n hn] using h _ n hn rfl
  · rintro ⟨F, ⟨⟨hFk, s, hs, hsμ, hF⟩, hFA⟩, rfl⟩
    choose n hn using fun K (hK : K ∈ s) ↦ (he K).1 (hsμ K hK)
    refine ⟨⟨F, ⟨hFA, hFk⟩, rfl⟩, ⟨s.attach.image fun K ↦ n K.val K.property, hs.attach.image _⟩,
      Closeds.ext ?_⟩
    rw [NonemptyCompacts.coe_toCloseds, hF, Closeds.coe_finset_inf, Finset.inf_set_eq_iInter]
    ext x
    simp only [mem_iInter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      forall_exists_index, Function.comp_apply]
    refine ⟨fun h K hK ↦ by simpa [hn K hK] using h _ K hK rfl, ?_⟩
    rintro h _ K hK rfl
    simpa [hn K hK] using h K hK

/-- The integer-valued measures on the nonempty compact sets which are finite on the windows; the
empty set of measures when `E` is infinite-dimensional. The cell counting measure of a tessellation
is one of them. -/
private def cellMeasures (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (Measure (NonemptyCompacts E)) :=
  {μ | FiniteDimensional ℝ E ∧ μ.IsIntegerValued ∧ ∀ n, μ (window E n) ≠ ∞}

open Classical in
/-- The counting measure of `atomFaces k μ` is a measurable function of `μ` in `cellMeasures E`. -/
private theorem measurable_count_restrict_atomFaces (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) :
    Measurable fun μ : Measure (NonemptyCompacts E) ↦
      Measure.count.restrict (atomFaces k (if μ ∈ cellMeasures E then μ else 0)) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [cellMeasures, hE]
  have := borelSpace_nonemptyCompacts E
  have hM : MeasurableSet (cellMeasures E) := by
    simpa only [cellMeasures, hE, true_and] using
      Measure.measurableSet_setOf_isIntegerValued_and_ne_top measurableSet_window iUnion_window
  have hm : Measurable fun μ : Measure (NonemptyCompacts E) ↦
      if μ ∈ cellMeasures E then μ else 0 := measurable_id.ite hM measurable_const
  have hmem (μ : Measure (NonemptyCompacts E)) :
      (if μ ∈ cellMeasures E then μ else 0).IsIntegerValued ∧
        ∀ n, (if μ ∈ cellMeasures E then μ else 0) (window E n) ≠ ∞ := by
    split_ifs with h
    exacts [h.2, ⟨by simp, by simp⟩]
  let : TopologicalSpace (Closeds E) := fellTopology E
  have : BorelSpace (Closeds E) := ⟨(fellMeasurableSpace_eq (X := E)).1⟩
  have : T2Space (Closeds E) := t2Space_fell
  have : SecondCountableTopology (Closeds E) := secondCountableTopology_fell
  have : PolishSpace (NonemptyCompacts E) :=
    polishSpace_of_weaklyLocallyCompactSpace (NonemptyCompacts E)
  obtain ⟨e, hem, he⟩ := hm.exists_occurrence_enumeration_of_cover (fun μ ↦ (hmem μ).1)
    (window E) measurableSet_window iUnion_window fun μ ↦ (hmem μ).2
  have he' (a) (K : NonemptyCompacts E) :
      (if a ∈ cellMeasures E then a else 0) {K} ≠ 0 ↔ ∃ n, e a n = some K := by
    rw [he a, Measure.sum_apply _ (measurableSet_singleton K), Ne, tsum_eq_zero_iff, not_forall]
    refine exists_congr fun n ↦ ?_
    cases e a n <;> simp
  have hC (s : Finset ℕ) : Measurable fun a ↦
      s.inf fun n ↦ (e a n).elim (⊥ : Closeds E) NonemptyCompacts.toCloseds := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s _ ih =>
      simp only [Finset.inf_insert]
      exact measurable_fell_inf.comp (((Option.measurable_elim _
        measurable_fell_toCloseds).comp (measurable_pi_iff.1 hem n)).prodMk ih)
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hdim : MeasurableSet {F : NonemptyCompacts E | finrank ℝ (vectorSpan ℝ (F : Set E)) = k} :=
    NonemptyCompacts.lowerSemicontinuous_finrank_vectorSpan.measurable (measurableSet_singleton k)
  have h (a) : Measure.count.restrict
      (atomFaces k (if a ∈ cellMeasures E then a else 0)) A = _ :=
    (Measure.restrict_count_apply_of_measurableSet _ hA).trans <| congrArg _ <|
      (NonemptyCompacts.toCloseds_injective.encard_image _).symm.trans <| congrArg _
        (toCloseds_image_inter_atomFaces (he' a) A).symm
  simp only [h]
  exact measurable_encard_inter_range (fun s : {s : Finset ℕ // s.Nonempty} ↦ hC s.val)
    (measurableEmbedding_fell_toCloseds.measurableSet_image.2 (hA.inter hdim))

/-- **The faces of a tessellation are measurable functions of its cells.** For every `k` there is a
measurable map `Φ` on the measures on the nonempty compact sets such that the `k`-face counting
measure of every face-to-face tessellation `T` is `Φ (count.restrict T)`. -/
theorem exists_measurable_faceMeasure_eq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∃ Φ : Measure (NonemptyCompacts E) → Measure (NonemptyCompacts E), Measurable Φ ∧
      ∀ T : Set (NonemptyCompacts E), IsTessellation T → IsFaceToFace T →
        faceMeasure k T = Φ (Measure.count.restrict T) := by
  classical
  refine ⟨_, measurable_count_restrict_atomFaces E k, fun T hT hT' ↦ ?_⟩
  have := borelSpace_nonemptyCompacts E
  have := hT.finiteDimensional
  have hTM : Measure.count.restrict T ∈ cellMeasures E := by
    refine ⟨this, Measure.isIntegerValued_count.restrict, fun n ↦ ?_⟩
    rw [Measure.restrict_count_apply_of_measurableSet _ (measurableSet_window n)]
    simpa [window, inter_def] using hT.finite_setOf_inter_nonempty (isCompact_closedBall 0 n)
  rw [ite_eq_left hTM, faceMeasure_def]
  congr 1
  ext F
  have hatom (K : NonemptyCompacts E) : Measure.count.restrict T {K} ≠ 0 ↔ K ∈ T := by
    rw [Measure.restrict_count_apply_of_measurableSet _ (measurableSet_singleton K)]
    simp [Set.inter_singleton_eq_empty]
  simp only [hT.mem_tessFaces_iff_exists_finset hT', atomFaces, hatom, mem_ofPred_eq]

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set (NonemptyCompacts E)}

/-- If the counting measure of the cells of face-to-face tessellations `X ω` is measurable in `ω`,
then so are their face counting measures. -/
theorem measurable_faceMeasure_of_measurable_count_restrict (hT : ∀ ω, IsTessellation (X ω))
    (hT' : ∀ ω, IsFaceToFace (X ω)) (hX : Measurable fun ω ↦ Measure.count.restrict (X ω)) (k : ℕ) :
    Measurable fun ω ↦ faceMeasure k (X ω) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_measurable_faceMeasure_eq E k
  simp only [h _ (hT _) (hT' _)]
  exact hΦ.comp hX

/-- If the sets of cells `X ω` are almost surely face-to-face tessellations and their counting
measure is almost everywhere measurable in `ω`, then so are their face counting measures. -/
theorem aemeasurable_faceMeasure_of_aemeasurable_count_restrict
    (hT : ∀ᵐ ω ∂P, IsTessellation (X ω)) (hT' : ∀ᵐ ω ∂P, IsFaceToFace (X ω))
    (hX : AEMeasurable (fun ω ↦ Measure.count.restrict (X ω)) P) (k : ℕ) :
    AEMeasurable (fun ω ↦ faceMeasure k (X ω)) P := by
  obtain ⟨Φ, hΦ, h⟩ := exists_measurable_faceMeasure_eq E k
  refine (hΦ.comp_aemeasurable hX).congr ?_
  filter_upwards [hT, hT'] with ω hω hω' using (h _ hω hω').symm

/-- For sets of cells `X ω` which are almost surely face-to-face tessellations, the joint face
counting measure `k ↦ faceMeasure k (X ω)` is almost everywhere measurable in `ω` exactly when the
counting measure of the cells is. -/
theorem aemeasurable_pi_faceMeasure_iff (hT : ∀ᵐ ω ∂P, IsTessellation (X ω))
    (hT' : ∀ᵐ ω ∂P, IsFaceToFace (X ω)) :
    AEMeasurable (fun ω k ↦ faceMeasure k (X ω)) P ↔
      AEMeasurable (fun ω ↦ Measure.count.restrict (X ω)) P :=
  ⟨fun h ↦ (aemeasurable_pi_iff.1 h (finrank ℝ E)).congr
      (hT.mono fun _ hω ↦ hω.faceMeasure_finrank),
    fun h ↦ aemeasurable_pi_iff.2
      (aemeasurable_faceMeasure_of_aemeasurable_count_restrict hT hT' h)⟩

/-- **A random tessellation is a tessellation with random cells.** A map `X` into the face-to-face
tessellations is a random tessellation exactly when the counting measure of its cells is
measurable. -/
theorem isRandomTessellation_iff_measurable_count_restrict (hT : ∀ ω, IsTessellation (X ω))
    (hT' : ∀ ω, IsFaceToFace (X ω)) :
    IsRandomTessellation P X ↔ Measurable fun ω ↦ Measure.count.restrict (X ω) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨.of_forall hT, .of_forall hT',
    measurable_faceMeasure_of_measurable_count_restrict hT hT' h⟩⟩
  simpa only [(hT _).faceMeasure_finrank] using h.measurable_faceMeasure (finrank ℝ E)

omit [NormedSpace ℝ E] in
/-- Translating a family of measures by a fixed vector does not change whether it is almost
everywhere measurable. -/
private theorem aemeasurable_map_shift_iff {μ : Ω → Measure (NonemptyCompacts E)} (x : E) :
    AEMeasurable (fun ω ↦ (μ ω).map fun K ↦ NonemptyCompacts.shift (x, K)) P ↔
      AEMeasurable μ P := by
  have hm (y : E) := NonemptyCompacts.measurable_shift_left (E := E) y
  refine ⟨fun h ↦ ?_, fun h ↦ (Measure.measurable_map _ (hm x)).comp_aemeasurable h⟩
  refine ((Measure.measurable_map _ (hm (-x))).comp_aemeasurable h).congr (.of_forall fun ω ↦ ?_)
  have hid : ((fun K ↦ NonemptyCompacts.shift (-x, K)) ∘ fun K : NonemptyCompacts E ↦
      NonemptyCompacts.shift (x, K)) = id := by
    ext K y
    simp
  simp only [Function.comp_apply]
  rw [Measure.map_map (hm _) (hm _), hid, Measure.map_id]

/-- Let `X` and `Y` be almost surely face-to-face tessellations whose cell counting measures are
both almost everywhere measurable or both not. Then the joint laws of their face counting measures
agree exactly when the laws of their cell counting measures agree. -/
private theorem map_faceMeasure_eq_iff {Y : Ω → Set (NonemptyCompacts E)}
    (hT : ∀ᵐ ω ∂P, IsTessellation (X ω)) (hT' : ∀ᵐ ω ∂P, IsFaceToFace (X ω))
    (hY : ∀ᵐ ω ∂P, IsTessellation (Y ω)) (hY' : ∀ᵐ ω ∂P, IsFaceToFace (Y ω))
    (hXY : AEMeasurable (fun ω ↦ Measure.count.restrict (X ω)) P ↔
      AEMeasurable (fun ω ↦ Measure.count.restrict (Y ω)) P) :
    P.map (fun ω k ↦ faceMeasure k (X ω)) = P.map (fun ω k ↦ faceMeasure k (Y ω)) ↔
      P.map (fun ω ↦ Measure.count.restrict (X ω)) =
        P.map fun ω ↦ Measure.count.restrict (Y ω) := by
  by_cases hYm : AEMeasurable (fun ω ↦ Measure.count.restrict (Y ω)) P
  swap
  · have hXm := hXY.not.2 hYm
    exact iff_of_true (Measure.map_eq_map_of_not_aemeasurable
        ((aemeasurable_pi_faceMeasure_iff hT hT').not.2 hXm)
        ((aemeasurable_pi_faceMeasure_iff hY hY').not.2 hYm))
      (Measure.map_eq_map_of_not_aemeasurable hXm hYm)
  have hXm := hXY.2 hYm
  choose Φ hΦ h using exists_measurable_faceMeasure_eq E
  have hΦ' : Measurable fun (μ : Measure (NonemptyCompacts E)) (k : ℕ) ↦ Φ k μ :=
    .of_eval hΦ
  -- Each of the two laws is the image of the other under a map that is the same for all `Z`.
  have hface {Z : Ω → Set (NonemptyCompacts E)} (hZ : ∀ᵐ ω ∂P, IsTessellation (Z ω))
      (hZ' : ∀ᵐ ω ∂P, IsFaceToFace (Z ω))
      (hZm : AEMeasurable (fun ω ↦ Measure.count.restrict (Z ω)) P) :
      P.map (fun ω k ↦ faceMeasure k (Z ω)) =
        (P.map fun ω ↦ Measure.count.restrict (Z ω)).map fun μ k ↦ Φ k μ := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ'.aemeasurable hZm]
    refine Measure.map_congr ?_
    filter_upwards [hZ, hZ'] with ω hω hω' using funext fun k ↦ h k _ hω hω'
  have hcell {Z : Ω → Set (NonemptyCompacts E)} (hZ : ∀ᵐ ω ∂P, IsTessellation (Z ω))
      (hZ' : ∀ᵐ ω ∂P, IsFaceToFace (Z ω))
      (hZm : AEMeasurable (fun ω ↦ Measure.count.restrict (Z ω)) P) :
      P.map (fun ω ↦ Measure.count.restrict (Z ω)) =
        (P.map fun ω k ↦ faceMeasure k (Z ω)).map fun μ ↦ μ (finrank ℝ E) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable
      ((aemeasurable_pi_faceMeasure_iff hZ hZ').2 hZm)]
    exact Measure.map_congr (hZ.mono fun _ hω ↦ hω.faceMeasure_finrank.symm)
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rw [hcell hT hT' hXm, hcell hY hY' hYm, hs]
  · rw [hface hT hT' hXm, hface hY hY' hYm, hs]

/-- **Stationarity is a property of the cells.** Let the sets of cells `X ω` be almost surely
face-to-face tessellations. Then `X` is stationary exactly when the law of the counting measure of
its cells is invariant under translations. When that counting measure is not almost everywhere
measurable in `ω`, both sides hold, since `Measure.map` takes one default value on all such maps. -/
theorem isStationaryTessellation_iff_map_shift_count_restrict
    (hT : ∀ᵐ ω ∂P, IsTessellation (X ω)) (hT' : ∀ᵐ ω ∂P, IsFaceToFace (X ω)) :
    IsStationaryTessellation P X ↔ ∀ x : E,
      P.map (fun ω ↦ (Measure.count.restrict (X ω)).map fun K ↦ NonemptyCompacts.shift (x, K)) =
        P.map fun ω ↦ Measure.count.restrict (X ω) := by
  refine isStationaryTessellation_iff.trans (forall_congr' fun x ↦ ?_)
  have hcellx : (fun ω ↦ (Measure.count.restrict (X ω)).map
      fun K ↦ NonemptyCompacts.shift (x, K)) =ᵐ[P]
      fun ω ↦ Measure.count.restrict ((fun K ↦ NonemptyCompacts.shift (x, K)) '' X ω) :=
    hT.mono fun ω hω ↦ by
      simp only [← hω.faceMeasure_finrank, ← faceMeasure_image_shift,
        (hω.image_shift x).faceMeasure_finrank]
  rw [Measure.map_congr hcellx]
  have hTx : ∀ᵐ ω ∂P, IsTessellation ((fun K ↦ NonemptyCompacts.shift (x, K)) '' X ω) :=
    hT.mono fun _ hω ↦ hω.image_shift x
  have hTx' : ∀ᵐ ω ∂P, IsFaceToFace ((fun K ↦ NonemptyCompacts.shift (x, K)) '' X ω) :=
    hT'.mono fun _ hω ↦ hω.image_shift x
  exact map_faceMeasure_eq_iff hTx hTx' hT hT' <|
    (aemeasurable_congr hcellx).symm.trans (aemeasurable_map_shift_iff x)

/-- A random tessellation is stationary exactly when the law of the counting measure of its cells
is invariant under translations. -/
theorem IsRandomTessellation.isStationaryTessellation_iff_map_shift_count_restrict
    (hX : IsRandomTessellation P X) :
    IsStationaryTessellation P X ↔ ∀ x : E,
      P.map (fun ω ↦ (Measure.count.restrict (X ω)).map fun K ↦ NonemptyCompacts.shift (x, K)) =
        P.map fun ω ↦ Measure.count.restrict (X ω) :=
  TauCeti.isStationaryTessellation_iff_map_shift_count_restrict hX.ae_isTessellation
    hX.ae_isFaceToFace

end Random

end TauCeti
