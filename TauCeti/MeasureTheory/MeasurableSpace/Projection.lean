/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.MeasurableSpace.Analytic
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.MeasurableSpace.Graph

/-!
# Measurable projection on an arbitrary measure space

The projection of a product-measurable set along a standard Borel factor is null-measurable
for every s-finite measure on the other factor. The other factor need not have a topology,
be countably generated, or separate points. For a complete s-finite measure the projection
is measurable.

The proof uses `Measurable.exists_eq_measurable_comp_prodMap` to encode the measurable set
by countably many Boolean coordinates. Only the target coordinate is replaced:
the standard Borel factor remains available for the analytic projection theorem.
Universal measurability on the Boolean coding space then pulls back along its measurable code.
This is the measurable-projection input for debut arguments, not a measurable selection theorem.

Projecting the set of injective `n`-tuples in the sections of a measurable set `s ⊆ X × Ω` shows
that the number of points of the section `{x | (x, ω) ∈ s}` is almost everywhere measurable in `ω`
(`MeasurableSet.aemeasurable_encard_section`). So the expected value of a random count, such as the
number of zeros of a random function in a Borel set, can be computed as a lower integral, possibly
infinite, and it is a measure as a function of the Borel set
(`MeasurableSet.exists_measure_eq_lintegral_encard_section`).

Applied to graphs, measurable projection shows that the image of a measurable set under a
measurable map is null-measurable. Hence `μ.map f s = μ (f ⁻¹' s)` holds for every set `s`, when
`μ` is an s-finite measure on a standard Borel space and `f` is an almost everywhere measurable
map to a space with measurable diagonal
(`MeasureTheory.Measure.map_apply_of_standardBorelSpace`), and likewise for the restriction of `μ`
to a null-measurable set (`MeasureTheory.Measure.map_restrict_apply_of_standardBorelSpace`).

## References

* D. L. Cohn, *Measure Theory*, second edition, Birkhäuser, 2013,
  Proposition 8.4.4 (measurable projection).
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace MeasurableSet

variable {X Ω : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Ω] {s : Set (X × Ω)} {μ : Measure Ω} [SFinite μ]

/-- Projection along a standard Borel factor is null-measurable for every s-finite
measure `μ` on the target, even when the target is an arbitrary measurable space. -/
theorem nullMeasurableSet_image_snd (hs : MeasurableSet s) :
    NullMeasurableSet (Prod.snd '' s) μ := by
  classical
  have hf : Measurable (s.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hs
  obtain ⟨q, r, g, hq, hr, hg, he⟩ := hf.exists_eq_measurable_comp_prodMap
  let A : Set (X × (ℕ → Bool)) := {p | g (q p.1, p.2) = 1}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun (hg.comp (hq.prodMap measurable_id)) measurable_const
  have hproj : AnalyticSet (Prod.snd '' A) := hA.analyticSet_image measurable_snd
  have heq : Prod.snd '' s = r ⁻¹' (Prod.snd '' A) := by
    ext ω
    simp only [mem_image, Prod.exists, exists_eq_right, mem_preimage]
    apply exists_congr
    intro t
    have h := congr_fun he (t, ω)
    dsimp only [Function.comp_def, Prod.map] at h
    simp only [A, mem_ofPred_eq, ← h]
    simp
  rw [heq]
  exact (hproj.nullMeasurableSet (μ.map r)).preimage (hr.quasiMeasurePreserving μ)

/-- On a complete s-finite measure space the projection of a product-measurable set along a
standard Borel factor is measurable. No topological assumption on the target is needed. -/
theorem image_snd_of_complete (hs : MeasurableSet s) (μ : Measure Ω)
    [SFinite μ] [μ.IsComplete] :
    MeasurableSet (Prod.snd '' s) :=
  (hs.nullMeasurableSet_image_snd (μ := μ)).measurable_of_complete

/-- If `s ⊆ X × Ω` is measurable and `X` is standard Borel, the set of `ω` whose section
`{x | (x, ω) ∈ s}` has at least `n` points is null-measurable for every s-finite measure: it is the
projection of the measurable set of injective `n`-tuples in the section. -/
theorem nullMeasurableSet_le_encard_section (hs : MeasurableSet s) (n : ℕ) :
    NullMeasurableSet {ω | (n : ℕ∞) ≤ {x | (x, ω) ∈ s}.encard} μ := by
  have hA : MeasurableSet {p : (Fin n → X) × Ω | (∀ i, (p.1 i, p.2) ∈ s) ∧
      ∀ i j, i ≠ j → p.1 i ≠ p.1 j} := by
    simp only [ofPred_and, ofPred_forall]
    refine .inter (.iInter fun i ↦ hs.preimage (by fun_prop)) (.iInter fun i ↦ .iInter fun j ↦
      .iInter fun _ ↦ (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl)
  convert hA.nullMeasurableSet_image_snd (μ := μ) using 1
  ext ω
  simp only [mem_ofPred_eq, le_encard_iff_exists_fin_injective, mem_image, Prod.exists,
    exists_eq_right]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦
    ⟨fun h i j hij ↦ h.ne hij, fun h i j ↦ not_imp_not.1 (h i j)⟩

/-- **Counting the points of measurable sections.** If `s ⊆ X × Ω` is measurable and `X` is standard
Borel, the number of points of the section `{x | (x, ω) ∈ s}`, in `ℕ∞`, is an almost everywhere
measurable function of `ω` for every s-finite measure on the arbitrary measurable space `Ω`. -/
theorem aemeasurable_encard_section (hs : MeasurableSet s) :
    AEMeasurable (fun ω ↦ ({x | (x, ω) ∈ s}.encard : ℝ≥0∞)) μ := by
  have h (ω : Ω) : ({x | (x, ω) ∈ s}.encard : ℝ≥0∞) = ⨆ n : ℕ,
      {ω | (n : ℕ∞) ≤ {x | (x, ω) ∈ s}.encard}.indicator (fun _ ↦ ((n : ℕ∞) : ℝ≥0∞)) ω := by
    refine le_antisymm ?_ (iSup_le fun n ↦ indicator_apply_le' (fun hn ↦ ENat.toENNReal_mono hn)
      fun _ ↦ zero_le)
    have hsup : {x | (x, ω) ∈ s}.encard ≤ ⨆ n : ℕ,
        {ω | (n : ℕ∞) ≤ {x | (x, ω) ∈ s}.encard}.indicator (fun _ ↦ (n : ℕ∞)) ω :=
      ENat.forall_natCast_le_iff_le.1 fun n hn ↦
        le_iSup_of_le n (by simp [indicator, hn])
    refine (ENat.toENNReal_mono hsup).trans ?_
    rw [ENat.toENNReal_iSup]
    refine iSup_mono fun n ↦ ?_
    by_cases hn : ω ∈ {ω | (n : ℕ∞) ≤ {x | (x, ω) ∈ s}.encard} <;> simp [indicator, hn]
  simp_rw [h]
  exact .iSup fun n ↦ aemeasurable_const.indicator₀ (hs.nullMeasurableSet_le_encard_section n)

/-- **The mean number of points of measurable sections is a measure.** If `s ⊆ X × Ω` is measurable,
`X` is standard Borel and `μ` is an s-finite measure on `Ω`, then the integral over `ω` of the
number of points `x ∈ B` with `(x, ω) ∈ s` is countably additive in the measurable set `B`: it is
the value at `B` of a measure on `X`, the intensity measure of the random set
`{x | (x, ω) ∈ s}`. -/
theorem exists_measure_eq_lintegral_encard_section (hs : MeasurableSet s) (μ : Measure Ω)
    [SFinite μ] :
    ∃ ν : Measure X, ∀ B, MeasurableSet B →
      ν B = ∫⁻ ω, ({x ∈ B | (x, ω) ∈ s}.encard : ℝ≥0∞) ∂μ := by
  have hcount {B : Set X} (hB : MeasurableSet B) (ω : Ω) :
      ({x ∈ B | (x, ω) ∈ s}.encard : ℝ≥0∞) = Measure.count {x ∈ B | (x, ω) ∈ s} :=
    (Measure.count_apply (hB.inter (measurable_prodMk_right hs))).symm
  refine ⟨.ofMeasurable (fun B _ ↦ ∫⁻ ω, ({x ∈ B | (x, ω) ∈ s}.encard : ℝ≥0∞) ∂μ) (by simp)
    fun B hB hd ↦ ?_, fun B hB ↦ Measure.ofMeasurable_apply B hB⟩
  have hm (i : ℕ) : AEMeasurable (fun ω ↦ ({x ∈ B i | (x, ω) ∈ s}.encard : ℝ≥0∞)) μ :=
    aemeasurable_encard_section (s := {p | p.1 ∈ B i ∧ p ∈ s}) ((measurable_fst (hB i)).inter hs)
  rw [← lintegral_tsum hm]
  refine lintegral_congr fun ω ↦ ?_
  simp only [hcount (.iUnion hB), hcount (hB _)]
  have hU : {x ∈ ⋃ i, B i | (x, ω) ∈ s} = ⋃ i, {x ∈ B i | (x, ω) ∈ s} := by
    ext x
    simp
  have hBs (i : ℕ) : MeasurableSet {x ∈ B i | (x, ω) ∈ s} :=
    (hB i).inter (measurable_prodMk_right hs)
  rw [hU, measure_iUnion (fun i j hij ↦ (hd hij).mono (sep_subset _ _) (sep_subset _ _)) hBs]

/-- A measurable map from a standard Borel space to a space with measurable diagonal
sends measurable sets to null-measurable sets for every s-finite target measure. -/
theorem nullMeasurableSet_image [MeasurableEq Ω] {p : X → Ω} {t : Set X}
    (ht : MeasurableSet t) (hp : Measurable p) : NullMeasurableSet (p '' t) μ := by
  rw [← image_snd_graphOn]
  exact (ht.graphOn (hp.comp measurable_subtypeVal)).nullMeasurableSet_image_snd

end MeasurableSet

namespace MeasureTheory

/-- **The mass of an arbitrary set under an image measure.** If `μ` is an s-finite measure on a
standard Borel space and `f` is an almost everywhere measurable map to a space with measurable
diagonal, for example a countably separated space, then `μ.map f s = μ (f ⁻¹' s)` for every set
`s`, measurable or not. For measurable `s` this is
`MeasureTheory.Measure.map_apply_of_aemeasurable`, which needs no hypothesis on the spaces or on
`μ`. -/
theorem Measure.map_apply_of_standardBorelSpace {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableEq β] (μ : Measure α) [SFinite μ]
    {f : α → β} (hf : AEMeasurable f μ) (s : Set β) :
    μ.map f s = μ (f ⁻¹' s) := by
  wlog hm : Measurable f generalizing f
  · rw [Measure.map_congr hf.ae_eq_mk, measure_congr (hf.ae_eq_mk.preimage s)]
    exact this hf.measurable_mk.aemeasurable hf.measurable_mk
  refine le_antisymm ?_ (Measure.le_map_apply hf s)
  -- `t` is a measurable hull of `f ⁻¹' s`, and `s` is contained in the kernel image of `t`, whose
  -- complement `f '' tᶜ` is the projection of a measurable graph.
  let t := toMeasurable μ (f ⁻¹' s)
  have ht : MeasurableSet t := measurableSet_toMeasurable μ _
  have hker : NullMeasurableSet (kernImage f t) (μ.map f) := by
    rw [kernImage_eq_compl]
    exact (ht.compl.nullMeasurableSet_image hm).compl
  calc μ.map f s ≤ μ.map f (kernImage f t) :=
        measure_mono (subset_kernImage_iff.2 (subset_toMeasurable μ _))
    _ = μ (f ⁻¹' kernImage f t) := Measure.map_apply₀ hf hker
    _ ≤ μ t := measure_mono (Set.preimage_kernImage.l_u_le t)
    _ = μ (f ⁻¹' s) := measure_toMeasurable _

/-- The mass of an arbitrary set `s` under the image of the restriction of `μ` to a
null-measurable set `t`, if this restriction is s-finite and the space is standard Borel. -/
theorem Measure.map_restrict_apply_of_standardBorelSpace {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableEq β] (μ : Measure α)
    {f : α → β} {t : Set α} [SFinite (μ.restrict t)] (hf : AEMeasurable f (μ.restrict t))
    (ht : NullMeasurableSet t μ) (s : Set β) :
    (μ.restrict t).map f s = μ (t ∩ f ⁻¹' s) := by
  rw [Measure.map_apply_of_standardBorelSpace _ hf, Measure.restrict_apply₀' ht, inter_comm]

variable {Ω X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
  [MeasurableEq X] {μ : Measure Ω} [SFinite μ] {p : Ω → X}

/-- **Null-measurability descends along maps of standard Borel spaces.** For an s-finite measure `μ`
on a standard Borel space and an almost everywhere measurable map `p`, a set `s` is null-measurable
for the image measure `μ.map p` exactly when `p ⁻¹' s` is null-measurable for `μ`. -/
theorem nullMeasurableSet_map_iff_of_standardBorelSpace (hp : AEMeasurable p μ) {s : Set X} :
    NullMeasurableSet s (μ.map p) ↔ NullMeasurableSet (p ⁻¹' s) μ := by
  refine ⟨fun h ↦ h.preimage ⟨hp, .rfl⟩, fun h ↦ ?_⟩
  wlog hm : Measurable p generalizing p
  · rw [Measure.map_congr hp.ae_eq_mk]
    exact this hp.measurable_mk.aemeasurable (h.congr (hp.ae_eq_mk.preimage s)) hp.measurable_mk
  -- `p ⁻¹' s` has a measurable subset `t` of full measure, whose image is null-measurable
  obtain ⟨t, hts, ht, hae⟩ := h.exists_measurable_subset_ae_eq
  have himage : NullMeasurableSet (p '' t) (μ.map p) := ht.nullMeasurableSet_image hm
  have hnull : (μ.map p) (s \ p '' t) = 0 := by
    rw [Measure.map_apply_of_standardBorelSpace μ hp, preimage_sdiff]
    exact measure_mono_null (sdiff_subset_sdiff_right (subset_preimage_image p t))
      (ae_eq_set.1 hae).2
  have hsub : p '' t \ s = ∅ := sdiff_eq_empty.2 (image_subset_iff.2 hts)
  exact himage.congr (ae_eq_set.2 ⟨by rw [hsub, measure_empty], hnull⟩)

end MeasureTheory
