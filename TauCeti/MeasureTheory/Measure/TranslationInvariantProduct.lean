/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import TauCeti.MeasureTheory.Measure.Prod

/-!
# Product factorization of measures invariant under translations in one factor

A measure finite on compact subsets of a product, invariant under every translation in the
first factor, is the product of a chosen additive Haar measure and a unique transverse measure
finite on compact sets. The transverse measure is obtained by restricting the first coordinate
to a compact cell of positive Haar measure, taking the second marginal, and normalizing by
the Haar measure of the cell.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {G F : Type*}

private theorem isFiniteMeasureOnCompacts_map_fst_restrict_prod
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [TopologicalSpace F] [MeasurableSpace F]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ] {T K : Set F}
    (hK : IsCompact K) (hTK : T ⊆ K) :
    IsFiniteMeasureOnCompacts ((μ.restrict (univ ×ˢ T)).map Prod.fst) := by
  refine ⟨fun A hA ↦ ?_⟩
  rw [map_fst_restrict_prod_apply μ univ T hA.measurableSet, inter_univ]
  exact (measure_mono (Set.prod_mono Subset.rfl hTK)).trans_lt (hA.prod hK).measure_lt_top

private theorem isAddLeftInvariant_map_fst_restrict_prod
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableSpace F]
    (μ : Measure (G × F))
    (hμ : ∀ a : G, μ.map (fun p ↦ (a + p.1, p.2)) = μ)
    {T : Set F} (hT : MeasurableSet T) :
    ((μ.restrict (univ ×ˢ T)).map Prod.fst).IsAddLeftInvariant := by
  refine ⟨fun a ↦ ?_⟩
  ext A hA
  rw [map_apply (by fun_prop : Measurable (fun x : G ↦ a + x)) hA,
    map_fst_restrict_prod_apply μ univ T
      (hA.preimage (by fun_prop : Measurable (fun x : G ↦ a + x))), inter_univ,
    map_fst_restrict_prod_apply μ univ T hA, inter_univ]
  have heq := congrArg (fun m : Measure (G × F) ↦ m (A ×ˢ T)) (hμ a)
  rw [map_apply (by fun_prop) (hA.prod hT)] at heq
  exact heq

private theorem isFiniteMeasureOnCompacts_map_snd_restrict_prod
    [TopologicalSpace G] [MeasurableSpace G] [TopologicalSpace F]
    [MeasurableSpace F] [BorelSpace F] [T2Space F]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ] {C L : Set G}
    (hL : IsCompact L) (hCL : C ⊆ L) :
    IsFiniteMeasureOnCompacts ((μ.restrict (C ×ˢ univ)).map Prod.snd) := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [map_apply measurable_snd hK.measurableSet,
    restrict_apply (measurable_snd hK.measurableSet)]
  have hset : Prod.snd ⁻¹' K ∩ C ×ˢ univ = C ×ˢ K := by
    ext p
    simp [and_comm]
  rw [hset]
  exact (measure_mono (Set.prod_mono hCL Subset.rfl)).trans_lt (hL.prod hK).measure_lt_top

private theorem map_snd_restrict_prod_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure (α × β)) (C : Set α) {T : Set β} (hT : MeasurableSet T) :
    ((μ.restrict (C ×ˢ univ)).map Prod.snd) T = μ (C ×ˢ T) := by
  rw [map_apply measurable_snd hT, restrict_apply (measurable_snd hT)]
  congr 1
  ext p
  simp [and_comm]

variable {G F : Type*} [TopologicalSpace G] [AddGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G] [BorelSpace G] [T2Space G] [SigmaCompactSpace G]
  [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [T2Space F] [SigmaCompactSpace F]

omit [BorelSpace F] [T2Space F] [SigmaCompactSpace F] in
private theorem measure_prod_eq_of_subset_compact (η : Measure G) [η.IsAddHaarMeasure]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ a : G, μ.map (fun p ↦ (a + p.1, p.2)) = μ)
    {C : Set G} (hC : MeasurableSet C) (hC0 : η C ≠ 0) (hCfin : η C ≠ ∞)
    (A : Set G) (hA : MeasurableSet A) (T : Set F) (hT : MeasurableSet T)
    (K : Set F) (hK : IsCompact K) (hTK : T ⊆ K) :
    μ (A ×ˢ T) = η A * ((η C)⁻¹ * μ (C ×ˢ T)) := by
  let mT := (μ.restrict (univ ×ˢ T)).map Prod.fst
  have : IsFiniteMeasureOnCompacts mT :=
    isFiniteMeasureOnCompacts_map_fst_restrict_prod μ hK hTK
  have : mT.IsAddLeftInvariant := isAddLeftInvariant_map_fst_restrict_prod μ hμ hT
  have hmarg := measure_add_measure_eq mT η C A hC0 hCfin
  simp only [mT, map_fst_restrict_prod_apply μ univ T hC,
    map_fst_restrict_prod_apply μ univ T hA, inter_univ] at hmarg
  calc
    μ (A ×ˢ T) = (η C)⁻¹ * (η C * μ (A ×ˢ T)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hCfin, one_mul]
    _ = (η C)⁻¹ * (μ (C ×ˢ T) * η A) := by rw [← hmarg]
    _ = η A * ((η C)⁻¹ * μ (C ×ˢ T)) := by ac_rfl

/-- A measure invariant under all translations in the first factor is a product with any chosen
additive Haar measure. Its transverse factor is finite on compact sets and is obtained by
normalizing the second marginal over any compact cell of positive Haar measure. -/
theorem exists_eq_prod_of_map_add_fst_eq (η : Measure G) [η.IsAddHaarMeasure]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ a : G, μ.map (fun p ↦ (a + p.1, p.2)) = μ) :
    ∃ ν : Measure F, IsFiniteMeasureOnCompacts ν ∧ μ = η.prod ν := by
  have hηne : η ≠ 0 :=
    measure_univ_pos.mp (isOpen_univ.measure_pos η Set.univ_nonempty)
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_compactCovering G) hηne
  let C := compactCovering G n
  have hC : IsCompact C := isCompact_compactCovering G n
  have hCmeas : MeasurableSet C := hC.measurableSet
  have hC0 : η C ≠ 0 := hn.ne'
  have hCfin : η C ≠ ∞ := hC.measure_ne_top
  let ν₀ := (μ.restrict ((C : Set G) ×ˢ univ)).map Prod.snd
  let ν := (η (C : Set G))⁻¹ • ν₀
  have : IsFiniteMeasureOnCompacts ν₀ :=
    isFiniteMeasureOnCompacts_map_snd_restrict_prod μ hC Subset.rfl
  have hνfin : IsFiniteMeasureOnCompacts ν :=
    IsFiniteMeasureOnCompacts.smul ν₀ (ENNReal.inv_ne_top.mpr hC0)
  have hν (T : Set F) (hT : MeasurableSet T) :
      ν T = (η (C : Set G))⁻¹ * μ ((C : Set G) ×ˢ T) := by
    change (η (C : Set G))⁻¹ * ν₀ T = _
    rw [map_snd_restrict_prod_apply μ _ hT]
  refine ⟨ν, hνfin, ?_⟩
  symm
  apply prod_eq
  intro A T hA hT
  let Tn (n : ℕ) := T ∩ compactCovering F n
  have hTn : Monotone Tn := fun n m hnm ↦ inter_subset_inter_right _
    (compactCovering_subset F hnm)
  have hcover : ⋃ n, Tn n = T := by simp [Tn, ← inter_iUnion, iUnion_compactCovering]
  have hprod : ⋃ n, A ×ˢ Tn n = A ×ˢ T := by rw [← prod_iUnion, hcover]
  have hAn : Monotone (fun n ↦ A ×ˢ Tn n) := fun i j hij ↦
    Set.prod_mono Subset.rfl (hTn hij)
  have hνsup : ν T = ⨆ n, ν (Tn n) := by rw [← hcover, hTn.measure_iUnion]
  calc
    μ (A ×ˢ T) = ⨆ n, μ (A ×ˢ Tn n) := by rw [← hprod, hAn.measure_iUnion]
    _ = ⨆ n, η A * ν (Tn n) := by
      apply iSup_congr
      intro n
      rw [hν (Tn n) (hT.inter (isCompact_compactCovering F n).measurableSet)]
      exact measure_prod_eq_of_subset_compact η μ hμ hCmeas hC0 hCfin
        A hA (Tn n) (hT.inter (isCompact_compactCovering F n).measurableSet)
        (compactCovering F n) (isCompact_compactCovering F n) inter_subset_right
    _ = η A * ν T := by rw [← ENNReal.mul_iSup, ← hνsup]

/-- The transverse factor of a measure invariant under all translations in the first factor
exists and is unique among measures finite on compact sets. -/
theorem existsUnique_eq_prod_of_map_add_fst_eq (η : Measure G) [η.IsAddHaarMeasure]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ a : G, μ.map (fun p ↦ (a + p.1, p.2)) = μ) :
    ∃! ν : Measure F, IsFiniteMeasureOnCompacts ν ∧ μ = η.prod ν := by
  obtain ⟨ν, hν, hμν⟩ := exists_eq_prod_of_map_add_fst_eq η μ hμ
  have := hν
  refine ⟨ν, ⟨hν, hμν⟩, ?_⟩
  intro ν' hν'
  have := hν'.1
  apply eq_of_prod_eq_left (μ := η)
  · have hηne : η ≠ 0 :=
      measure_univ_pos.mp (isOpen_univ.measure_pos η Set.univ_nonempty)
    obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_compactCovering G) hηne
    exact ⟨compactCovering G n, hn.ne', (isCompact_compactCovering G n).measure_ne_top⟩
  · exact hν'.2.symm.trans hμν

end MeasureTheory.Measure
