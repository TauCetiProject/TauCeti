/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.PavingAnalytic.Basic

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import TauCeti.Topology.Compactness.CompactSystem
import TauCeti.Topology.Order.Interval.Exhaustion

/-!
# Analytic sets of a measurable space

A subset of a measurable space `𝓧` is measurably analytic if it is the projection of a measurable
subset of `𝓧 × ℝ`. These are exactly the analytic sets for the paving of measurable sets
(`TauCeti.isPavingAnalytic_measurableSet_iff`). The projection of a measurable subset of `𝓧 × 𝓚`,
for any standard Borel space `𝓚`, is measurably analytic
(`TauCeti.IsMeasurableAnalyticFor.isMeasurableAnalytic`). The converse fails in general: if `𝓚` is
countable, such projections are measurable.

Let `ι` be a second countable linear order. In the product `𝓧 × ι`, the analytic sets for the
paving of measurable sets are also the analytic sets for the smaller paving of the products of a
measurable set of `𝓧` and a closed interval of `ι`
(`TauCeti.isPavingAnalytic_image2_prod_measurableSet_Icc_iff`). When the closed intervals of `ι`
are compact, they form a compact system, and the projections on `𝓧` are analytic.

## Main definitions

* `TauCeti.IsMeasurableAnalyticFor 𝓚 s`: the set `s` is the projection of a measurable subset of
  `𝓧 × 𝓚`.
* `TauCeti.IsMeasurableAnalytic s`: the set `s` is the projection of a measurable subset of `𝓧 × ℝ`.

## Main statements

* `MeasurableSet.isPavingAnalytic_image2_prod_Icc`: a measurable subset of `𝓧 × ι` is analytic for
  the products of measurable sets and closed intervals.
* `TauCeti.isPavingAnalytic_fst_of_image2_prod_measurableSet_Icc`,
  `MeasurableSet.isPavingAnalytic_fst`: projections of such sets are analytic for the paving of
  measurable sets.
* `TauCeti.isPavingAnalytic_measurableSet_iff`: the analytic sets for the paving of measurable sets
  are the measurably analytic sets.
* `TauCeti.IsMeasurableAnalytic.fst`: the projection along a standard Borel space of a measurably
  analytic set is measurably analytic.

## References

* S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*, CRC Press, 1992,
  Theorem 1.32.

## Provenance

The definitions and statements are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/AnalyticSet.lean` by Rémy Degenne, from
`compl_mem_countableSupClosure_image2_prod_Icc` to `IsMeasurableAnalytic.isPavingAnalytic`. The
equivalence `TauCeti.isPavingAnalytic_measurableSet_iff` is not in that project.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {𝓧 𝓨 𝓚 ι : Type*} [MeasurableSpace 𝓧] {s : Set 𝓧}

/-! ### Products with closed intervals -/

section Interval

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] {t : Set (𝓧 × ι)}

/-- The product of a measurable set and an order-connected set is analytic for the products of
measurable sets and closed intervals. -/
private theorem isPavingAnalytic_prod_of_ordConnected [SecondCountableTopology ι]
    (hs : MeasurableSet s) {V : Set ι} (hV : V.OrdConnected) :
    IsPavingAnalytic (image2 (· ×ˢ ·) {A : Set 𝓧 | MeasurableSet A}
      (insert ∅ {K | ∃ a b, Icc a b = K})) (s ×ˢ V) := by
  rcases V.eq_empty_or_nonempty with rfl | hV_nonempty
  · exact isPavingAnalytic_of_mem (mem_image2_of_mem hs (mem_insert _ _))
  obtain ⟨a, b, -, -, rfl⟩ := hV.exists_iUnion_Icc_eq hV_nonempty
  rw [prod_iUnion]
  exact .iUnion fun n ↦ isPavingAnalytic_of_mem
    (mem_image2_of_mem hs (mem_insert_of_mem _ ⟨a n, b n, rfl⟩))

private theorem generateFrom_insert_empty_Icc [SecondCountableTopology ι]
    [m : MeasurableSpace ι] [BorelSpace ι] :
    MeasurableSpace.generateFrom (insert ∅ {K : Set ι | ∃ a b, Icc a b = K}) = m := by
  rw [MeasurableSpace.generateFrom_insert_empty]
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨a, b, rfl⟩
    exact measurableSet_Icc
  · rw [BorelSpace.measurable_eq (X := ι), borel_eq_generateFrom_Icc]
    exact MeasurableSpace.generateFrom_mono fun _ ⟨a, b, _, h⟩ ↦ ⟨a, b, h⟩

/-- A measurable subset of `𝓧 × ι` is analytic for the paving of the products of a measurable set
and a closed interval. -/
theorem _root_.MeasurableSet.isPavingAnalytic_image2_prod_Icc [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] (ht : MeasurableSet t) :
    IsPavingAnalytic (image2 (· ×ˢ ·) {A : Set 𝓧 | MeasurableSet A}
      (insert ∅ {K | ∃ a b, Icc a b = K})) t := by
  have h_nonempty : (image2 (· ×ˢ ·) {A : Set 𝓧 | MeasurableSet A}
      (insert ∅ {K : Set ι | ∃ a b, Icc a b = K})).Nonempty :=
    ⟨_, mem_image2_of_mem MeasurableSet.empty (mem_insert _ _)⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [eq_empty_of_isEmpty t]
    exact isPavingAnalytic_empty h_nonempty
  refine isPavingAnalytic_of_measurableSet_generateFrom h_nonempty ?_ ?_
  · rintro _ ⟨A, hA, K, hK, rfl⟩
    have h_univ := isPavingAnalytic_prod_of_ordConnected (ι := ι) (MeasurableSet.compl hA)
      ordConnected_univ
    rw [compl_prod_eq_union]
    refine h_univ.union ?_
    rcases hK with rfl | ⟨a, b, rfl⟩
    · rw [compl_empty]
      exact isPavingAnalytic_prod_of_ordConnected .univ ordConnected_univ
    · rw [← Ici_inter_Iic, compl_inter, compl_Ici, compl_Iic, prod_union]
      exact (isPavingAnalytic_prod_of_ordConnected .univ ordConnected_Iio).union
        (isPavingAnalytic_prod_of_ordConnected .univ ordConnected_Ioi)
  · obtain ⟨a, b, -, -, h_iUnion⟩ :=
      (ordConnected_univ (α := ι)).exists_iUnion_Icc_eq univ_nonempty
    have h_span : IsCountablySpanning (insert ∅ {K : Set ι | ∃ a b, Icc a b = K}) :=
      ⟨fun n ↦ Icc (a n) (b n), fun n ↦ mem_insert_of_mem _ ⟨a n, b n, rfl⟩, h_iUnion⟩
    rwa [generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
      generateFrom_insert_empty_Icc isCountablySpanning_measurableSet h_span]

/-- A subset of `𝓧 × ι` is analytic for the paving of measurable sets if and only if it is analytic
for the paving of the products of a measurable set and a closed interval. -/
theorem isPavingAnalytic_image2_prod_measurableSet_Icc_iff [SecondCountableTopology ι]
    [MeasurableSpace ι] [BorelSpace ι] :
    IsPavingAnalytic (image2 (· ×ˢ ·) {A : Set 𝓧 | MeasurableSet A}
        (insert ∅ {K | ∃ a b, Icc a b = K})) t ↔
      IsPavingAnalytic {A | MeasurableSet A} t := by
  refine ⟨fun ht ↦ ht.mono ?_, fun ht ↦ isPavingAnalytic_isPavingAnalytic_iff.mp
    (ht.mono fun _ ↦ MeasurableSet.isPavingAnalytic_image2_prod_Icc)⟩
  rintro _ ⟨A, hA, K, rfl | ⟨a, b, rfl⟩, rfl⟩
  · exact MeasurableSet.prod hA .empty
  · exact MeasurableSet.prod hA measurableSet_Icc

/-- If the closed intervals of `ι` are compact, the projection on `𝓧` of an analytic set for the
products of measurable sets and closed intervals is analytic for the measurable sets. -/
theorem isPavingAnalytic_fst_of_image2_prod_measurableSet_Icc [CompactIccSpace ι]
    (ht : IsPavingAnalytic (image2 (· ×ˢ ·) {A : Set 𝓧 | MeasurableSet A}
      (insert ∅ {K | ∃ a b, Icc a b = K})) t) :
    IsPavingAnalytic {A | MeasurableSet A} (Prod.fst '' t) :=
  ht.fst (isCompactSystem_Icc ι).insert_empty

end Interval

/-! ### Projections of measurable sets -/

/-- A set `s` of a measurable space `𝓧` is measurably analytic for a measurable space `𝓚` if it is
the projection of a measurable set of `𝓧 × 𝓚`. -/
def IsMeasurableAnalyticFor (𝓚 : Type*) [MeasurableSpace 𝓚] (s : Set 𝓧) : Prop :=
  ∃ t : Set (𝓧 × 𝓚), MeasurableSet t ∧ s = Prod.fst '' t

/-- A set `s` of a measurable space `𝓧` is measurably analytic if it is the projection of a
measurable set of `𝓧 × ℝ`. -/
def IsMeasurableAnalytic (s : Set 𝓧) : Prop := IsMeasurableAnalyticFor ℝ s

/-- The definition of measurably analytic sets for `𝓚`. -/
theorem isMeasurableAnalyticFor_iff [MeasurableSpace 𝓚] :
    IsMeasurableAnalyticFor 𝓚 s ↔ ∃ t : Set (𝓧 × 𝓚), MeasurableSet t ∧ s = Prod.fst '' t :=
  Iff.rfl

/-- Measurably analytic sets are the measurably analytic sets for `ℝ`. -/
theorem isMeasurableAnalytic_iff : IsMeasurableAnalytic s ↔ IsMeasurableAnalyticFor ℝ s := Iff.rfl

/-- A measurably analytic set for a standard Borel space is measurably analytic. -/
theorem IsMeasurableAnalyticFor.isMeasurableAnalytic [MeasurableSpace 𝓚] [StandardBorelSpace 𝓚]
    (hs : IsMeasurableAnalyticFor 𝓚 s) : IsMeasurableAnalytic s := by
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨Prod.map id (embeddingReal 𝓚) '' t,
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_embeddingReal 𝓚)).measurableSet_image' ht,
    by ext; simp⟩

/-- A measurable set is measurably analytic. -/
theorem _root_.MeasurableSet.isMeasurableAnalytic (hs : MeasurableSet s) :
    IsMeasurableAnalytic s :=
  ⟨s ×ˢ univ, hs.prod .univ, (fst_image_prod s univ_nonempty).symm⟩

/-- The projection along a standard Borel space of a measurably analytic set is measurably
analytic. -/
theorem IsMeasurableAnalytic.fst [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] {t : Set (𝓧 × 𝓨)}
    (ht : IsMeasurableAnalytic t) : IsMeasurableAnalytic (Prod.fst '' t) := by
  obtain ⟨u, hu, rfl⟩ := ht
  exact IsMeasurableAnalyticFor.isMeasurableAnalytic (𝓚 := 𝓨 × ℝ)
    ⟨MeasurableEquiv.prodAssoc '' u, MeasurableEquiv.prodAssoc.measurableSet_image.mpr hu,
      by ext; simp [MeasurableEquiv.prodAssoc]⟩

/-- The preimage of a measurably analytic set by a measurable map is measurably analytic. -/
theorem IsMeasurableAnalytic.preimage [MeasurableSpace 𝓨] (hs : IsMeasurableAnalytic s) {g : 𝓨 → 𝓧}
    (hg : Measurable g) : IsMeasurableAnalytic (g ⁻¹' s) := by
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨Prod.map g id ⁻¹' t, ht.preimage (hg.prodMap measurable_id), by ext; simp⟩

/-- The analytic sets for the paving of measurable sets are the measurably analytic sets. -/
theorem isPavingAnalytic_measurableSet_iff :
    IsPavingAnalytic {A | MeasurableSet A} s ↔ IsMeasurableAnalytic s := by
  constructor
  · intro hs
    obtain ⟨f, hf, rfl⟩ := mem_souslinClosure_iff.mp
      ((isPavingAnalytic_iff_mem_souslinClosure hs.nonempty).mp hs)
    have hf' l : MeasurableSet (f l) := by
      rcases hf l with h | h
      exacts [h ▸ .empty, h]
    refine IsMeasurableAnalyticFor.isMeasurableAnalytic (𝓚 := ℕ → ℕ)
      ⟨⋂ n, {x | x.1 ∈ f (List.ofFn fun i : Fin (n + 1) ↦ x.2 i)}, .iInter fun n ↦ ?_,
        by ext; simp only [mem_souslinOperation_iff, mem_image, mem_iInter, mem_ofPred_eq,
          Prod.exists, exists_and_right, exists_eq_right]⟩
    have h_prod : MeasurableSet {x : 𝓧 × (Fin (n + 1) → ℕ) | x.1 ∈ f (List.ofFn x.2)} :=
      measurableSet_setOfPred.mpr <| measurable_from_prod_countable_left fun v ↦
        measurableSet_setOfPred.mp (hf' (List.ofFn v))
    exact h_prod.preimage (f := fun x : 𝓧 × (ℕ → ℕ) ↦ (x.1, fun i : Fin (n + 1) ↦ x.2 i))
      (by fun_prop)
  · rintro ⟨t, ht, rfl⟩
    exact isPavingAnalytic_fst_of_image2_prod_measurableSet_Icc ht.isPavingAnalytic_image2_prod_Icc

/-- The projection along a standard Borel space of a measurable set is analytic for the paving of
measurable sets. -/
theorem _root_.MeasurableSet.isPavingAnalytic_fst [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨]
    {t : Set (𝓧 × 𝓨)} (ht : MeasurableSet t) :
    IsPavingAnalytic {A | MeasurableSet A} (Prod.fst '' t) :=
  isPavingAnalytic_measurableSet_iff.mpr ht.isMeasurableAnalytic.fst

end TauCeti
