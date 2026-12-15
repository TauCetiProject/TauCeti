/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Urysohn
public import TauCeti.Topology.Compactification.OnePoint.SecondCountable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Vague limits of probability measures

Take a weak limit on the one-point compactification and restrict it to the original
space. The mass at infinity can be positive. The open and compact inequalities
control the masses of sets that approach a compact set.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}

/-- The open and compact inequalities for a vague limit of measures. -/
structure HasVagueLimit (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop where
  le_liminf {U : Set X} (ho : IsOpen U) : ν U ≤ liminf (fun i ↦ μ i U) l
  limsup_le {K : Set X} (hk : IsCompact K) : limsup (fun i ↦ μ i K) l ≤ ν K

variable [LocallyCompactSpace X]

/-- Every family of probabilities has a vague limit of mass at most one along a
finer nontrivial filter. If the space is second-countable and the original filter
is countably generated, this finer filter is countably generated. -/
theorem exists_vague_limit [T2Space X] [BorelSpace X] [HasOuterApproxClosed (OnePoint X)]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter ι) [l.NeBot] :
    ∃ (l' : Filter ι) (ν : Measure X), l'.NeBot ∧ l' ≤ l ∧ ν univ ≤ 1 ∧
      (∀ [SecondCountableTopology X], l.IsCountablyGenerated → l'.IsCountablyGenerated) ∧
      HasVagueLimit μ l' ν := by
  let _ := borel (OnePoint X)
  have : BorelSpace (OnePoint X) := ⟨rfl⟩
  let j : X → OnePoint X := OnePoint.some
  have hj : MeasurableEmbedding j := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let F (i : ι) : ProbabilityMeasure (OnePoint X) := (μ i).toProbabilityMeasure.map j
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (l.map F)
  let l' := comap F (𝓝 a) ⊓ l
  let ν := (a : Measure (OnePoint X)).comap j
  have hn : l'.NeBot := neBot_inf_comap_iff_map'.mpr ha
  have h : Tendsto F l' (𝓝 a) := tendsto_comap.mono_left inf_le_left
  have he (i : ι) (A : Set X) : (F i : Measure (OnePoint X)) (j '' A) = μ i A := by
    unfold F
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
    exact hj.map_apply_image (μ i) A
  refine ⟨l', ν, hn, inf_le_right, ?_, ?_, ?_, ?_⟩
  · unfold ν
    rw [hj.comap_apply]
    exact prob_le_one
  · intro _ _
    unfold l'
    infer_instance
  · intro U hu
    rw [← funext (fun i ↦ he i U)]
    exact (hj.comap_apply _ _).le.trans
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (OnePoint.isOpen_image_coe.mpr hu))
  intro K hk
  rw [← funext (fun i ↦ he i K)]
  exact (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (hk.image OnePoint.continuous_coe).isClosed).trans_eq (hj.comap_apply _ _).symm

/-- If the moving sets eventually lie in every open neighborhood of a compact set,
the upper limit of their masses is at most the mass of that compact set. -/
theorem HasVagueLimit.limsup_measure_le_of_eventually_subset [ν.OuterRegular]
    (h : HasVagueLimit μ l ν) {K : Set X} (hk : IsCompact K)
    {A : ι → Set X} (ha : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ i in l, A i ⊆ U) :
    limsup (fun i ↦ μ i (A i)) l ≤ ν K := by
  rw [measure_eq_iInf_isOpen]
  refine le_iInf fun U ↦ le_iInf fun hku ↦ le_iInf fun hu ↦ ?_
  obtain ⟨D, hd, hkd, hdu⟩ := exists_compact_between hk hu hku
  refine (limsup_le_limsup ?_).trans ((h.limsup_le hd).trans (measure_mono hdu))
  filter_upwards [ha _ isOpen_interior hkd] with i hi using measure_mono (hi.trans interior_subset)

end MeasureTheory
