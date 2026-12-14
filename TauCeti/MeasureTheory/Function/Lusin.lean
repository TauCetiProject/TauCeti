/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Lusin's theorem

A measurable map from a weakly regular measure space into a second-countable topological space is
continuous off a set of arbitrarily small measure: for every null measurable set `s` of finite
measure and every `ε > 0` there is a closed set `F ⊆ s` with `μ (s \ F) < ε` on which the map is
continuous. This is **Lusin's theorem**. Its usual formulation with a compact set is the closed
one followed by inner regularity by compact sets, and its usual hypothesis, a finite Borel measure
on a Polish or metrizable space, is one of the regimes in which measures are weakly regular
(Mathlib's `MeasureTheory.Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure`);
for such a measure the whole space is an admissible `s`, and `μ (Set.univ \ F)` is `μ Fᶜ`.
The admissible sets `s` are those measurable for the completion of `μ`, as in the classical
statement: for Lebesgue measure on `ℝⁿ`, whose measurable space is the Borel σ-algebra, they are
the Lebesgue measurable sets.

The proof first replaces `s` by a measurable subset almost everywhere equal to it. It approximates
that subset itself, the part of it mapped into each member of a countable basis of the target, and
the part of it mapped into its complement, from inside by closed sets, and intersects the
resulting unions; on the intersection every basic preimage is relatively open. For an
almost-everywhere measurable map, the measurable subset is further shrunk by the null set on which
the map differs from a measurable one. A strongly measurable map has separable range, which is
second countable in a pseudometrizable target, so the theorem applies to it through its range.

The theorem is the bridge from measurability to topology in arguments about weak convergence of
measures: it lets a Borel map be treated as a continuous one on a closed set carrying almost all
of the mass, so that the portmanteau theorem, which only sees closed and open sets, applies to
sets defined through the map. The almost-everywhere measurable version is included because the
maps produced by `ProbabilityTheory.HasLaw` are only almost-everywhere measurable.

## Main statements

* `Measurable.exists_isClosed_measure_sdiff_lt_continuousOn` — **Lusin's theorem**: a measurable
  map into a second-countable space is continuous on a closed subset of any null measurable set
  `s` of finite measure whose complement in `s` has measure less than any prescribed `ε > 0`;
* `AEMeasurable.exists_isClosed_measure_sdiff_lt_continuousOn` — the same for an
  almost-everywhere measurable map;
* `MeasureTheory.StronglyMeasurable.exists_isClosed_measure_sdiff_lt_continuousOn` and
  `MeasureTheory.AEStronglyMeasurable.exists_isClosed_measure_sdiff_lt_continuousOn` — the same for
  a strongly measurable, respectively almost-everywhere strongly measurable, map into a
  pseudometrizable space, with no measurable structure and no countability assumption on the
  target;
* `TauCeti.exists_isClosed_measure_sdiff_lt_continuousOn_of_ae_eq` — Lusin's conclusion transfers
  to an almost-everywhere equal map and from the measurable subsets of a null measurable set to the
  set itself, which reduces each almost-everywhere version to its everywhere counterpart and each
  version to measurable sets;
* `LowerSemicontinuous.aemeasurable_comp_of_forall_exists_measurableSet_continuousOn` — a lower
  semicontinuous function, with values in a second-countable linear order, of a map that is
  continuous on measurable sets with arbitrarily small complement mass is almost-everywhere
  measurable.
* `AEMeasurable.exists_isCompact_continuousOn` gives a compact set inside a prescribed
  conull set, using inner regularity of the graph measure. The target can lack a countable basis.

## References

* W. Rudin, *Real and Complex Analysis*, third edition, McGraw-Hill 1987, Theorem 2.24, the
  classical statement for locally compact Hausdorff spaces.
* D. H. Fremlin, *Measure Theory*, Volume 4, Torres Fremlin 2003, §418, Lusin's theorem for
  measurable functions into second-countable spaces from the inner regularity of the measure.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-- Lusin's conclusion passes to a map almost everywhere equal to one for which it holds on every
measurable subset of `s`: shrink `s` to a measurable subset that misses the set where the two
maps differ and is almost everywhere equal to `s`. With `f = g`, this passes Lusin's conclusion
from the measurable subsets of a null measurable set `s` to `s` itself. No topological or
measurable assumption on the target is needed. -/
theorem exists_isClosed_measure_sdiff_lt_continuousOn_of_ae_eq {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] {μ : Measure X} {f g : X → Y}
    {s : Set X} {ε : ℝ≥0∞} (hfg : f =ᵐ[μ] g) (hs : NullMeasurableSet s μ)
    (hg : ∀ t ⊆ s, MeasurableSet t → ∃ F ⊆ t, IsClosed F ∧ μ (t \ F) < ε ∧ ContinuousOn g F) :
    ∃ F ⊆ s, IsClosed F ∧ μ (s \ F) < ε ∧ ContinuousOn f F := by
  obtain ⟨t, hts, ht, hts_ae⟩ := hs.exists_measurable_subset_ae_eq
  set N := toMeasurable μ {x | f x ≠ g x} with hN
  have hNμ : μ N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hfg
  obtain ⟨F, hFt, hF, hFμ, hFg⟩ :=
    hg (t \ N) (sdiff_subset.trans hts) (ht.diff (measurableSet_toMeasurable μ _))
  refine ⟨F, hFt.trans (sdiff_subset.trans hts), hF, ?_, ?_⟩
  · -- `t \ N` is almost everywhere equal to `t`, hence to `s`
    have hs_ae : s =ᵐ[μ] t \ N := ((sdiff_null_ae_eq_self hNμ).trans hts_ae).symm
    rwa [measure_congr (hs_ae.diff .rfl)]
  · refine hFg.congr fun x hx ↦ ?_
    by_contra hne
    exact (hFt hx).2 (subset_toMeasurable μ _ hne)

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure X} [μ.WeaklyRegular] {f : X → Y} {s : Set X} {ε : ℝ≥0∞}

/-- **Lusin's theorem.** A measurable map `f` from a weakly regular measure space into a
second-countable topological space is continuous on a closed set `F ⊆ s` with `μ (s \ F) < ε`,
for every null measurable set `s` of finite measure and every `ε > 0`. -/
theorem _root_.Measurable.exists_isClosed_measure_sdiff_lt_continuousOn (hf : Measurable f)
    (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) (hε : ε ≠ 0) :
    ∃ F ⊆ s, IsClosed F ∧ μ (s \ F) < ε ∧ ContinuousOn f F := by
  -- it suffices to treat the measurable subsets `t` of `s`
  refine exists_isClosed_measure_sdiff_lt_continuousOn_of_ae_eq .rfl hs fun t hts ht ↦ ?_
  have hμt : μ t ≠ ∞ := ne_top_of_le_ne_top hμs (measure_mono hts)
  set B := TopologicalSpace.countableBasis Y
  have : Countable B := (TopologicalSpace.countable_countableBasis Y).to_subtype
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε2 B
  have hδ2 : ∀ U : B, δ U / 2 ≠ 0 := fun U ↦ (ENNReal.half_pos (hδ U).ne').ne'
  have hU : ∀ U : B, MeasurableSet (f ⁻¹' U) := fun U ↦
    hf (TopologicalSpace.isOpen_of_mem_countableBasis U.property).measurableSet
  have hne : ∀ u, u ⊆ t → μ u ≠ ∞ := fun u hu ↦ ne_top_of_le_ne_top hμt (measure_mono hu)
  obtain ⟨K, hKt, hKclosed, hKμ⟩ := ht.exists_isClosed_sdiff_lt hμt hε2
  choose F hFsub hFclosed hFμ using fun U : B ↦
    (ht.inter (hU U)).exists_isClosed_sdiff_lt (hne _ inter_subset_left) (hδ2 U)
  choose G hGsub hGclosed hGμ using fun U : B ↦
    (ht.diff (hU U)).exists_isClosed_sdiff_lt (hne _ sdiff_subset) (hδ2 U)
  refine ⟨K ∩ ⋂ U, F U ∪ G U, inter_subset_left.trans hKt,
    hKclosed.inter (isClosed_iInter fun U ↦ (hFclosed U).union (hGclosed U)), ?_, ?_⟩
  · calc μ (t \ (K ∩ ⋂ U, F U ∪ G U))
        = μ ((t \ K) ∪ ⋃ U, t \ (F U ∪ G U)) := by rw [sdiff_inter, sdiff_iInter]
      _ ≤ μ (t \ K) + μ (⋃ U, t \ (F U ∪ G U)) := measure_union_le _ _
      _ ≤ μ (t \ K) + ∑' U, μ (t \ (F U ∪ G U)) := add_le_add_right (measure_iUnion_le _) _
      _ ≤ μ (t \ K) + ∑' U, δ U := add_le_add_right (tsum_le_tsum fun U ↦ ?_) _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hKμ hδε
      _ = ε := ENNReal.add_halves ε
    have hsub : t \ (F U ∪ G U) ⊆ ((t ∩ f ⁻¹' U) \ F U) ∪ ((t \ f ⁻¹' U) \ G U) := fun x hx ↦ by
      simp only [mem_sdiff, mem_union, not_or] at hx
      by_cases hxU : x ∈ f ⁻¹' U
      · exact Or.inl ⟨⟨hx.1, hxU⟩, hx.2.1⟩
      · exact Or.inr ⟨⟨hx.1, hxU⟩, hx.2.2⟩
    calc μ (t \ (F U ∪ G U))
        ≤ μ ((t ∩ f ⁻¹' U) \ F U) + μ ((t \ f ⁻¹' U) \ G U) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ δ U / 2 + δ U / 2 := add_le_add (hFμ U).le (hGμ U).le
      _ = δ U := ENNReal.add_halves _
  · refine (TopologicalSpace.isBasis_countableBasis Y).continuousOn_iff.2 fun U hU ↦
      ⟨(G ⟨U, hU⟩)ᶜ, (hGclosed _).isOpen_compl, ?_⟩
    ext x
    refine and_congr_left fun hx ↦ ⟨fun hxU hxG ↦ (hGsub ⟨U, hU⟩ hxG).2 hxU, fun hxG ↦ ?_⟩
    rcases mem_iInter.1 hx.2 ⟨U, hU⟩ with hxF | hxG'
    · exact (hFsub ⟨U, hU⟩ hxF).2
    · exact absurd hxG' hxG

/-- **Lusin's theorem** for an almost-everywhere measurable map: it is continuous on a closed set
`F ⊆ s` with `μ (s \ F) < ε`, for every null measurable set `s` of finite measure and every
`ε > 0`. -/
theorem _root_.AEMeasurable.exists_isClosed_measure_sdiff_lt_continuousOn (hf : AEMeasurable f μ)
    (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) (hε : ε ≠ 0) :
    ∃ F ⊆ s, IsClosed F ∧ μ (s \ F) < ε ∧ ContinuousOn f F :=
  exists_isClosed_measure_sdiff_lt_continuousOn_of_ae_eq hf.ae_eq_mk hs fun _t hts ht ↦
    hf.measurable_mk.exists_isClosed_measure_sdiff_lt_continuousOn ht.nullMeasurableSet
      (ne_top_of_le_ne_top hμs (measure_mono hts)) hε

section StronglyMeasurable

/-! A strongly measurable map has separable range, and a separable subset of a pseudometrizable
space is second countable, so Lusin's theorem applies to it with no measurable structure and no
countability assumption on the target. -/

variable {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z] {g : X → Z}

/-- **Lusin's theorem** for a strongly measurable map into a pseudometrizable space: it is
continuous on a closed set `F ⊆ s` with `μ (s \ F) < ε`, for every null measurable set `s` of
finite measure and every `ε > 0`. The target needs no measurable structure and need not be second
countable. -/
theorem _root_.MeasureTheory.StronglyMeasurable.exists_isClosed_measure_sdiff_lt_continuousOn
    (hg : StronglyMeasurable g) (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) (hε : ε ≠ 0) :
    ∃ F ⊆ s, IsClosed F ∧ μ (s \ F) < ε ∧ ContinuousOn g F := by
  borelize Z
  have : SecondCountableTopology (range g) := hg.isSeparable_range.secondCountableTopology
  obtain ⟨F, hFs, hF, hFμ, hFg⟩ :=
    (hg.measurable.subtype_mk : Measurable (rangeFactorization g))
      |>.exists_isClosed_measure_sdiff_lt_continuousOn hs hμs hε
  exact ⟨F, hFs, hF, hFμ, continuous_subtypeVal.comp_continuousOn hFg⟩

/-- **Lusin's theorem** for an almost-everywhere strongly measurable map into a pseudometrizable
space: it is continuous on a closed set `F ⊆ s` with `μ (s \ F) < ε`, for every null measurable set
`s` of finite measure and every `ε > 0`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.exists_isClosed_measure_sdiff_lt_continuousOn
    (hg : AEStronglyMeasurable g μ) (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) (hε : ε ≠ 0) :
    ∃ F ⊆ s, IsClosed F ∧ μ (s \ F) < ε ∧ ContinuousOn g F :=
  exists_isClosed_measure_sdiff_lt_continuousOn_of_ae_eq hg.ae_eq_mk hs fun _t hts ht ↦
    hg.stronglyMeasurable_mk.exists_isClosed_measure_sdiff_lt_continuousOn ht.nullMeasurableSet
      (ne_top_of_le_ne_top hμs (measure_mono hts)) hε

end StronglyMeasurable

/-- A lower semicontinuous function, with values in a second-countable linear order, of a map
that is continuous on measurable sets with arbitrarily small complement mass is
almost-everywhere measurable: the map is continuous on
countably many measurable sets whose union is a full-measure set, and on each of them the
composite is lower semicontinuous. The sets supplied by Lusin's theorem are closed, but only
their measurability matters here. -/
theorem _root_.LowerSemicontinuous.aemeasurable_comp_of_forall_exists_measurableSet_continuousOn
    {Ω W α : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace W] [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] {h : W → α} {Φ : Ω → W} {μ : Measure Ω}
    (hh : LowerSemicontinuous h)
    (hΦ : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C, MeasurableSet C ∧ ContinuousOn Φ C ∧ μ Cᶜ ≤ ε) :
    AEMeasurable (fun x ↦ h (Φ x)) μ := by
  choose C hC hΦC hμC using fun n : ℕ ↦ hΦ (n : ℝ≥0∞)⁻¹ (by simp)
  have hmeas : ∀ n, AEMeasurable (fun x ↦ h (Φ x)) (μ.restrict (C n)) := fun n ↦
    aemeasurable_restrict_of_measurable_subtype (hC n) (hh.comp (hΦC n).domRestrict).measurable
  have hnull : μ (⋃ n, C n)ᶜ = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
    exact hn.not_ge ((measure_mono (compl_subset_compl.2 (subset_iUnion C n))).trans (hμC n))
  rw [← Measure.restrict_eq_self_of_ae_mem (s := ⋃ n, C n) (measure_eq_zero_iff_ae_notMem.1 hnull
    |>.mono fun x hx ↦ not_not.1 hx)]
  exact aemeasurable_iUnion_iff.2 hmeas

end TauCeti

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableEq Y]
  [OpensMeasurableSpace (X × Y)]

/-- Lusin's theorem on a prescribed conull domain. We require inner regularity
only for the measure on the graph. -/
theorem _root_.AEMeasurable.exists_isCompact_continuousOn {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Y} (hf : AEMeasurable f μ)
    [(μ.map fun x ↦ (x, f x)).InnerRegularCompactLTTop]
    {A : Set X} (hA : ∀ᵐ x ∂μ, x ∈ A)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C ⊆ A, IsCompact C ∧ μ Cᶜ < ε ∧ ContinuousOn f C := by
  let g : X → X × Y := fun x ↦ (x, f x)
  have hg : AEMeasurable g μ := aemeasurable_id.prodMk hf
  have h : ∀ᵐ z ∂μ.map g, z.1 ∈ A ∧ f z.1 = z.2 := by
    obtain ⟨N, hn, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (hA.and hf.ae_eq_mk))
    have hs : ∀ᵐ z ∂μ.map g, z.1 ∈ Nᶜ ∧ hf.mk f z.1 = z.2 := by
      apply (ae_map_iff (p := fun z ↦ z.1 ∈ Nᶜ ∧ hf.mk f z.1 = z.2) hg
        ((hm.compl.preimage measurable_fst).inter
        (measurableSet_eq_fun (hf.measurable_mk.comp measurable_fst) measurable_snd))).mpr
      have hN : ∀ᵐ x ∂μ, x ∉ N := by simpa [ae_iff] using hz
      filter_upwards [hN, hf.ae_eq_mk] with x hx he using ⟨hx, he.symm⟩
    filter_upwards [hs] with z hz
    have he : z.1 ∈ A ∧ f z.1 = hf.mk f z.1 := by_contra fun hx ↦ hz.1 (hn hx)
    exact ⟨he.1, he.2.trans hz.2⟩
  obtain ⟨B, hB, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hb (z : X × Y) (hz : z ∈ Bᶜ) : z.1 ∈ A ∧ f z.1 = z.2 :=
    by_contra fun he ↦ hz (hB he)
  obtain ⟨K, hK, hc, hlt⟩ := hm.compl.exists_isCompact_sdiff_lt
    (measure_ne_top (μ.map g) _) hε
  refine ⟨Prod.fst '' K, ?_, hc.image continuous_fst, ?_, ?_⟩
  · rintro _ ⟨z, h, rfl⟩
    exact (hb z (hK h)).1
  · have he : μ (Prod.fst '' K)ᶜ ≤ μ.map g Kᶜ := by
      rw [Measure.map_apply_of_aemeasurable hg hc.measurableSet.compl]
      exact measure_mono fun x hx h ↦ hx ⟨g x, h, rfl⟩
    apply he.trans_lt
    have hs : Kᶜ ⊆ (Bᶜ \ K) ∪ B := by grind
    apply lt_of_le_of_lt ((measure_mono hs).trans (measure_union_le _ _))
    simpa [hz] using hlt
  · rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨Prod.fst '' (K ∩ Prod.snd ⁻¹' t),
      ((hc.inter_right (ht.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, ⟨z, hz, rfl⟩⟩
      have hzt : z.2 ∈ t := (hb z (hK hz)).2 ▸ show f z.1 ∈ t from hx
      exact ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, ht⟩, rfl⟩, hx⟩
      exact ⟨by simpa only [mem_preimage, (hb z (hK hz)).2] using ht, hx⟩

end MeasureTheory
