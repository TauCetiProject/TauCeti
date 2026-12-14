/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Compactification.OnePoint.SecondCountable

/-!
# Limits of probabilities with possible loss of mass

Take a weak limit in the one-point compactification and retain its
restriction to the original space. Compact sets give upper bounds.
Open sets give lower bounds. A limit of symmetries is a symmetry.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}

/-- The open and compact inequalities for a vague limit of measures. -/
structure HasVagueLimit (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop where
  le_liminf {U : Set X} (ho : IsOpen U) : ν U ≤ liminf (fun i ↦ μ i U) l
  limsup_le {K : Set X} (hk : IsCompact K) : limsup (fun i ↦ μ i K) l ≤ ν K

variable [T2Space X] [LocallyCompactSpace X] [l.NeBot]

/-- Every family of probabilities has a vague limit along a finer
nontrivial filter. The limit can have total mass less than one. -/
theorem exists_vague_limit [SecondCountableTopology X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter ι) [l.NeBot] :
    ∃ (l' : Filter ι) (ν : Measure X), l'.NeBot ∧ l' ≤ l ∧ ν univ ≤ 1 ∧
      HasVagueLimit μ l' ν := by
  let _ := borel (OnePoint X)
  have : BorelSpace (OnePoint X) := ⟨rfl⟩
  let j : X → OnePoint X := OnePoint.some
  have hj : MeasurableEmbedding j := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let F (i : ι) : ProbabilityMeasure (OnePoint X) :=
    ⟨(μ i).map j, Measure.isProbabilityMeasure_map_iff hj.measurable.aemeasurable
      |>.mpr inferInstance⟩
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (l.map F)
  let l' := comap F (𝓝 a) ⊓ l
  let ν := (a : Measure (OnePoint X)).comap j
  have hn : l'.NeBot := neBot_inf_comap_iff_map'.mpr ha
  have h : Tendsto F l' (𝓝 a) := tendsto_comap.mono_left inf_le_left
  have he (i : ι) (A : Set X) : (F i : Measure (OnePoint X)) (j '' A) = μ i A := by
    change (μ i).map j _ = _
    rw [hj.map_apply, preimage_image_eq _ hj.injective]
  refine ⟨l', ν, hn, inf_le_right, ?_, ?_, ?_⟩
  · unfold ν
    rw [hj.comap_apply]
    exact prob_le_one
  · intro U hu
    have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
      (show IsOpen (j '' U) from OnePoint.isOpen_image_coe.mpr hu)
    simp only [he] at hb
    exact (hj.comap_apply _ _).le.trans hb
  intro K hk
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (show IsClosed (j '' K) from (hk.image OnePoint.continuous_coe).isClosed)
  simp only [he] at hb
  exact hb.trans_eq (hj.comap_apply _ _).symm

namespace HasVagueLimit

variable [ν.Regular] (h : HasVagueLimit μ l ν)

include h

omit [BorelSpace X] in
/-- Bounds for the masses of moving sets pass to a compact set if the
sets eventually lie in each open neighborhood of that compact set. -/
theorem le_measure_of_eventually_subset {K : Set X} (hk : IsCompact K)
    {A : ι → Set X} {c : ℝ≥0∞} (hm : ∀ᶠ i in l, c ≤ μ i (A i))
    (ha : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ i in l, A i ⊆ U) :
    c ≤ ν K := by
  rw [measure_eq_iInf_isOpen]
  refine le_iInf fun U ↦ le_iInf fun hku ↦ le_iInf fun hu ↦ ?_
  obtain ⟨D, hd, hkd, hdu⟩ := exists_compact_between hk hu hku
  refine le_trans (le_limsup_of_frequently_le ?_) ((h.limsup_le hd).trans (measure_mono hdu))
  apply Eventually.frequently
  filter_upwards [hm, ha _ isOpen_interior hkd] with i hi hi'
  exact hi.trans (measure_mono (hi'.trans interior_subset))

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

private theorem measure_preimage_le {f : ι → G} {g : G} (ht : Tendsto f l (𝓝 g))
    (hf : ∀ᶠ i in l, MeasurePreserving (f i • ·) (μ i) (μ i))
    {U : Set X} (hu : IsOpen U) : ν ((g • ·) ⁻¹' U) ≤ ν U := by
  have ho := hu.preimage (continuous_const_smul g)
  rw [ho.measure_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hku ↦ iSup_le fun hk ↦ ?_
  obtain ⟨D, hd, hkd, hdu⟩ := exists_compact_between (hk.image (continuous_const_smul g))
    hu (image_subset_iff.mpr hku)
  obtain ⟨V, W, hv, hw, hgv, hkw, htube⟩ := generalized_tube_lemma
    (isCompact_singleton (x := g)) hk
    (isOpen_interior.preimage (continuous_fst.smul continuous_snd))
    (by rintro ⟨a, x⟩ ⟨ha, hx⟩; obtain rfl := mem_singleton_iff.mp ha; exact hkd ⟨x, hx, rfl⟩)
  refine (measure_mono hkw).trans ((h.le_liminf hw).trans
    ((liminf_le_limsup).trans ((limsup_le_limsup ?_).trans
      ((h.limsup_le hd).trans (measure_mono hdu)))))
  filter_upwards [hf, ht (hv.mem_nhds (hgv rfl))] with i hi hi'
  rw [← hi.measure_preimage hd.measurableSet.nullMeasurableSet]
  exact measure_mono fun x hx ↦ show f i • x ∈ D from interior_subset
    (htube (show (f i, x) ∈ V ×ˢ W from ⟨hi', hx⟩))

/-- A limit of group elements that preserve the measures also preserves
the limit measure. -/
theorem measurePreserving [ContinuousInv G] {f : ι → G} {g : G} (ht : Tendsto f l (𝓝 g))
    (hf : ∀ᶠ i in l, MeasurePreserving (f i • ·) (μ i) (μ i)) :
    MeasurePreserving (g • ·) ν ν := by
  have : (Measure.map (g • ·) ν).OuterRegular :=
    Measure.OuterRegular.map (Homeomorph.smul g) ν
  refine ⟨measurable_const_smul g, Measure.OuterRegular.ext_isOpen fun U hu ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_smul g) hu.measurableSet]
  refine le_antisymm (h.measure_preimage_le ht hf hu) ?_
  have hi : ∀ᶠ i in l, MeasurePreserving ((f i)⁻¹ • ·) (μ i) (μ i) := by
    filter_upwards [hf] with i hi
    exact (show MeasurePreserving (MeasurableEquiv.smul (f i)) (μ i) (μ i) from hi).symm
  have hh := h.measure_preimage_le ht.inv hi (hu.preimage (continuous_const_smul g))
  simpa only [preimage_preimage, Function.comp_def, smul_inv_smul, preimage_id'] using hh

end HasVagueLimit

end MeasureTheory
