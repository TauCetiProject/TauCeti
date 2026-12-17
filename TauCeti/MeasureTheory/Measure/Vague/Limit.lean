/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Urysohn
public import TauCeti.MeasureTheory.Measure.Vague.Comparison
public import TauCeti.Topology.Compactification.OnePoint.SecondCountable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Vague limits of probability measures

For `HasVagueLimit μ l ν`, the mass of each open set is at most the lower limit of its
masses. On compact sets the upper limit is at most the mass of the set. These bounds
give convergence of integrals of continuous functions with compact support.

On a second-countable locally compact Hausdorff space with its Borel σ-algebra,
`exists_hasVagueLimit` gives a regular limit of mass at most one along a finer filter.
Without second countability, `exists_hasVagueLimit_of_hasOuterApproxClosed` gives a
limit when the one-point compactification has `HasOuterApproxClosed`.

The upper bound also applies to moving sets that eventually lie in every open
neighborhood of a fixed compact set. This estimate passes symmetries to the limit.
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

/-- A vague limit remains a vague limit along a finer filter. -/
theorem HasVagueLimit.mono {l' : Filter ι} (h : HasVagueLimit μ l ν) (hl : l' ≤ l) :
    HasVagueLimit μ l' ν where
  le_liminf ho := (h.le_liminf ho).trans (liminf_le_liminf_of_le hl)
  limsup_le hk := (limsup_le_limsup_of_le hl).trans (h.limsup_le hk)

section Integrals

variable [OpensMeasurableSpace X] [l.IsCountablyGenerated] [IsFiniteMeasureOnCompacts ν]
  {f : X → ℝ}

/-- Extended integrals of nonnegative continuous functions with compact support converge. -/
theorem HasVagueLimit.tendsto_lintegral (h : HasVagueLimit μ l ν) (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf₀ : ∀ x, 0 ≤ f x) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μ i) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ν)) :=
  tendsto_lintegral_of_liminf_open_limsup_compact (U := univ)
    (fun _ ho _ _ ↦ h.le_liminf ho) (fun _ hk _ ↦ h.limsup_le hk) hf hfc (subset_univ _) hf₀

/-- Integrals of continuous real functions with compact support converge. -/
theorem HasVagueLimit.tendsto_integral [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (h : HasVagueLimit μ l ν) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) :=
  tendsto_integral_of_liminf_open_limsup_compact (U := univ)
    (fun _ ho _ _ ↦ h.le_liminf ho) (fun _ hk _ ↦ h.limsup_le hk) hf hfc (subset_univ _)

end Integrals

variable [LocallyCompactSpace X]

private theorem exists_hasVagueLimit_aux [T2Space X] [BorelSpace X]
    [HasOuterApproxClosed (OnePoint X)]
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
  have hm : ν univ ≤ 1 := by
    unfold ν
    rw [hj.comap_apply]
    exact prob_le_one
  refine ⟨l', ν, hn, inf_le_right, hm, ?_, ?_, ?_⟩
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

/-- Let `X` be a locally compact Hausdorff space with its Borel σ-algebra. If the
one-point compactification has `HasOuterApproxClosed`, each family of probability
measures has a vague limit of mass at most one along a finer nontrivial filter. -/
theorem exists_hasVagueLimit_of_hasOuterApproxClosed [T2Space X] [BorelSpace X]
    [HasOuterApproxClosed (OnePoint X)] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (l : Filter ι) [l.NeBot] :
    ∃ (l' : Filter ι) (ν : Measure X), l'.NeBot ∧ l' ≤ l ∧ ν univ ≤ 1 ∧ HasVagueLimit μ l' ν := by
  obtain ⟨l', ν, hn, hl, hm, -, hv⟩ := exists_hasVagueLimit_aux μ l
  exact ⟨l', ν, hn, hl, hm, hv⟩

/-- On a second-countable locally compact Hausdorff space with its Borel σ-algebra,
each family of probability measures has a regular vague limit of mass at most one
along a finer nontrivial filter. If the original filter is countably generated,
the finer filter is countably generated too. -/
theorem exists_hasVagueLimit [T2Space X] [BorelSpace X] [SecondCountableTopology X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (l : Filter ι) [l.NeBot] :
    ∃ (l' : Filter ι) (ν : Measure X), l'.NeBot ∧ l' ≤ l ∧ ν univ ≤ 1 ∧
      (l.IsCountablyGenerated → l'.IsCountablyGenerated) ∧ ν.Regular ∧ HasVagueLimit μ l' ν := by
  obtain ⟨l', ν, hn, hl, hm, hc, hv⟩ := exists_hasVagueLimit_aux μ l
  have : IsFiniteMeasure ν := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  exact ⟨l', ν, hn, hl, hm, hc, inferInstance, hv⟩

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
