/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
import TauCeti.Data.Finset.SubtypeNe
import TauCeti.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.IdentDistrib
import TauCeti.MeasureTheory.Measure.AESubset

/-!
# Capacity functionals of random closed sets

The **capacity functional** of a random closed set `Z : Ω → Closeds E` under `P` is
`T(C) = P(Z ∩ C ≠ ∅)` (`TauCeti.RandomClosedSet.capacity`), and its **successive differences**
are `S_0(C_0) = 1 − T(C_0)` and
`S_k(C_0; C_1, …, C_k) = S_{k−1}(C_0; C_1, …, C_{k−1}) − S_{k−1}(C_0 ∪ C_k; C_1, …, C_{k−1})`
(`TauCeti.RandomClosedSet.succDiff`). Random closed sets are measurable for the Fell σ-algebra
`TauCeti.fellMeasurableSpace`, used here as a local instance.

## Main results

* `TauCeti.RandomClosedSet.succDiff_eq_sum`: the successive differences are the alternating sums
  `S_k(C_0; C_1, …, C_k) = ∑_J (-1)^|J| (1 - T(C_0 ∪ ⋃_{i ∈ J} C_i))` over the subsets `J` of
  `{1, …, k}`, for any set function `T`.
* `TauCeti.RandomClosedSet.succDiff_eq`: for a probability measure and compact `C_0, …, C_k`,
  `S_k(C_0; C_1, …, C_k) = P(Z ∩ C_0 = ∅, Z ∩ C_i ≠ ∅ for i = 1, …, k)`, in any topological space.
* `TauCeti.RandomClosedSet.capacity_properties`: in a Hausdorff space, under a probability
  measure, `0 ≤ T ≤ 1`, `T(∅) = 0`, `T` is upper semicontinuous along decreasing sequences of
  compact sets, and `T` is completely alternating: `S_k ≥ 0` on compact sets.
* `TauCeti.RandomClosedSet.map_eq_of_capacity_eq`: two random closed sets under probability
  measures whose capacity functionals agree on compact sets have the same law;
  `TauCeti.RandomClosedSet.map_eq_of_measure_univ_eq_of_capacity_eq` is the version for finite
  measures of the same total mass, and `TauCeti.RandomClosedSet.capacity_eq_of_map_eq` is the
  converse.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Definition 2.1.3,
  (2.1)–(2.2) and Theorem 2.1.2, p. 21, and Theorem 2.1.3, p. 22.
* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, 2017, Theorem 1.1.29, p. 15.

Adapted from B. Braams, `lean-MSSS`, `MSSS/StochasticGeometry/ClosedSetCapacity.lean`
(<https://github.com/bjbraams/lean-MSSS>), where the Fell σ-algebra is defined locally.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {E : Type*} [TopologicalSpace E] {Ω : Type*} [MeasurableSpace Ω]

/-- The **capacity functional** `T(C) = P(Z ∩ C ≠ ∅)` of a random closed set `Z` under `P`, the
probability that `Z` hits `C`, as a real number (the junk value `0` if that probability is
infinite). -/
def capacity (P : Measure Ω) (Z : Ω → Closeds E) (C : Set E) : ℝ :=
  (P {ω | ((Z ω : Set E) ∩ C).Nonempty}).toReal

theorem capacity_def (P : Measure Ω) (Z : Ω → Closeds E) (C : Set E) :
    capacity P Z C = (P {ω | ((Z ω : Set E) ∩ C).Nonempty}).toReal :=
  (rfl)

/-- No closed set hits the empty set, so the capacity of `∅` is `0`. -/
@[simp]
theorem capacity_empty (P : Measure Ω) (Z : Ω → Closeds E) : capacity P Z ∅ = 0 := by
  simp [capacity_def]

theorem capacity_nonneg (P : Measure Ω) (Z : Ω → Closeds E) (C : Set E) : 0 ≤ capacity P Z C :=
  ENNReal.toReal_nonneg

/-- Under a probability measure, or the zero measure, the capacity is at most `1`. -/
theorem capacity_le_one (P : Measure Ω) [IsZeroOrProbabilityMeasure P] (Z : Ω → Closeds E)
    (C : Set E) : capacity P Z C ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P))

/-- Under a finite measure the capacity is monotone: a set containing `C` is hit whenever `C`
is. -/
theorem capacity_mono (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → Closeds E) {C D : Set E}
    (h : C ⊆ D) : capacity P Z C ≤ capacity P Z D :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ hω ↦ hω.mono (inter_subset_inter_right _ h))

/-- The preimage of a random closed set `Z` under a continuous map `f` hits `C` exactly when `Z`
hits `f '' C`. -/
@[simp]
theorem capacity_preimage {E' : Type*} [TopologicalSpace E'] (P : Measure Ω) (Z : Ω → Closeds E')
    {f : E → E'} (hf : Continuous f) (C : Set E) :
    capacity P (fun ω ↦ (Z ω).preimage hf) C = capacity P Z (f '' C) := by
  simp only [capacity_def, Closeds.coe_preimage, inter_comm _ C, inter_comm _ (f '' C),
    image_inter_nonempty_iff]

/-- Capacity is additive on a pair of compact sets exactly when almost surely hitting both
implies hitting their intersection. -/
theorem capacity_union_add_inter_eq_iff [T2Space E] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) {K L : Set E} (hK : IsCompact K)
    (hL : IsCompact L) :
    capacity P Z (K ∪ L) + capacity P Z (K ∩ L) = capacity P Z K + capacity P Z L ↔
      ∀ᵐ ω ∂P, ((Z ω : Set E) ∩ K).Nonempty → ((Z ω : Set E) ∩ L).Nonempty →
        ((Z ω : Set E) ∩ (K ∩ L)).Nonempty := by
  let H := fun C : Set E ↦ {ω | ((Z ω : Set E) ∩ C).Nonempty}
  have hm {C : Set E} (hC : IsCompact C) : NullMeasurableSet (H C) P :=
    hZ.nullMeasurableSet_preimage (measurableSet_setOf_inter_nonempty_of_isCompact
      (Z := id) measurable_id hC)
  have hu : H (K ∪ L) = H K ∪ H L := by
    ext
    simp only [H, mem_ofPred_eq, inter_union_distrib_left, union_nonempty, mem_union]
  have hi : H (K ∩ L) ⊆ H K ∩ H L := fun _ h ↦
    ⟨h.mono (inter_subset_inter_right _ inter_subset_left),
      h.mono (inter_subset_inter_right _ inter_subset_right)⟩
  have hc (C : Set E) : capacity P Z C = P.real (H C) := by
    rw [capacity_def, measureReal_def]
  simp only [hc]
  rw [hu, ← measureReal_union_add_inter₀ (s := H K) (hm hL), add_right_inj,
    measureReal_eq_measureReal_iff]
  have he := ae_subset_iff_measure_inter_eq (hm (hK.inter hL)) (measure_ne_top P (H K ∩ H L))
  rw [inter_eq_right.mpr hi] at he
  rw [← he]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ and_imp)

/-- The **successive differences** of a set function `T`: `S_0(C_0) = 1 − T(C_0)` and
`S_k(C_0; C_1, …, C_k) = S_{k−1}(C_0; C_1, …, C_{k−1}) − S_{k−1}(C_0 ∪ C_k; C_1, …, C_{k−1})`. -/
def succDiff (T : Set E → ℝ) : (k : ℕ) → Set E → (Fin k → Set E) → ℝ
  | 0, C₀, _ => 1 - T C₀
  | k + 1, C₀, C => succDiff T k C₀ (Fin.init C) - succDiff T k (C₀ ∪ C (Fin.last k)) (Fin.init C)

omit [TopologicalSpace E] in
@[simp]
theorem succDiff_zero (T : Set E → ℝ) (C₀ : Set E) (C : Fin 0 → Set E) :
    succDiff T 0 C₀ C = 1 - T C₀ := by
  rw [succDiff]

omit [TopologicalSpace E] in
theorem succDiff_succ (T : Set E → ℝ) (k : ℕ) (C₀ : Set E) (C : Fin (k + 1) → Set E) :
    succDiff T (k + 1) C₀ C =
      succDiff T k C₀ (Fin.init C) - succDiff T k (C₀ ∪ C (Fin.last k)) (Fin.init C) := by
  rw [succDiff]

omit [TopologicalSpace E] in
/-- The first successive difference is the increment `S_1(C_0; C_1) = T(C_0 ∪ C_1) − T(C_0)`. -/
theorem succDiff_one (T : Set E → ℝ) (C₀ : Set E) (C : Fin 1 → Set E) :
    succDiff T 1 C₀ C = T (C₀ ∪ C 0) - T C₀ := by
  simp only [succDiff_succ, succDiff_zero, Fin.last_zero]
  ring

omit [TopologicalSpace E] in
/-- The **successive differences as alternating sums**: `S_k(C_0; C_1, …, C_k)` is the sum of
`(-1)^|J| (1 - T(C_0 ∪ ⋃_{i ∈ J} C_i))` over the subsets `J` of `{1, …, k}`. -/
theorem succDiff_eq_sum (T : Set E → ℝ) (k : ℕ) (C₀ : Set E) (C : Fin k → Set E) :
    succDiff T k C₀ C = ∑ J : Finset (Fin k), (-1 : ℝ) ^ J.card * (1 - T (C₀ ∪ ⋃ i ∈ J, C i)) := by
  induction k generalizing C₀ with
  | zero => simp [show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _]
  | succ k ih =>
    let e := finSuccAboveEquiv (Fin.last k)
    have hJ (J : Finset (Fin k)) :
        (⋃ i ∈ (e.finsetCongr J).map (Function.Embedding.subtype _), C i) =
          ⋃ i ∈ J, Fin.init C i := by
      simp only [Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.set_biUnion_finset_image,
        Function.Embedding.coe_subtype, Equiv.coe_toEmbedding, e, finSuccAboveEquiv_last_apply,
        Fin.init_def]
    rw [Fintype.sum_finset_eq_sum_map_subtype_add_sum_insert (Fin.last k),
      ← e.finsetCongr.sum_comp, ← e.finsetCongr.sum_comp, succDiff_succ, ih, ih]
    have hnot (J : Finset {i // i ≠ Fin.last k}) :
        Fin.last k ∉ J.map (Function.Embedding.subtype _) :=
      J.notMem_map_subtype_of_not_property (not_not_intro rfl)
    simp only [Finset.set_biUnion_insert, hJ, Finset.card_insert_of_notMem (hnot _)]
    simp only [Finset.card_map, Equiv.finsetCongr_apply, pow_succ, mul_neg_one, neg_mul,
      Finset.sum_neg_distrib, ← union_assoc, sub_eq_add_neg]

/-- For a random closed set under a finite measure and a compact set `C`, the measure of the event
of missing `C` is the total mass minus `T(C)`. -/
theorem measureReal_setOf_inter_eq_empty_eq_sub_capacity {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) {C : Set E} (hC : IsCompact C) :
    P.real {ω | (Z ω : Set E) ∩ C = ∅} = P.real univ - capacity P Z C := by
  have hhit : NullMeasurableSet {ω | ((Z ω : Set E) ∩ C).Nonempty} P :=
    hZ.nullMeasurableSet_preimage
      (measurableSet_setOf_inter_nonempty_of_isCompact measurable_id hC)
  rw [capacity_def, ← measureReal_def, ← measureReal_compl₀ hhit]
  congr 1
  ext ω
  simp [not_nonempty_iff_eq_empty]

/-- For a random closed set and a compact set `C`, the probability of missing `C` is
`1 − T(C)`. -/
theorem measureReal_setOf_inter_eq_empty_eq_one_sub_capacity {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) {C : Set E}
    (hC : IsCompact C) : P.real {ω | (Z ω : Set E) ∩ C = ∅} = 1 - capacity P Z C := by
  rw [measureReal_setOf_inter_eq_empty_eq_sub_capacity hZ hC, probReal_univ]

/-- **Successive differences as probabilities.** For a random closed set `Z` under a
probability measure and compact sets `C_0, …, C_k`, the successive difference
`S_k(C_0; C_1, …, C_k)` of the capacity functional is the probability that `Z` misses `C_0` and
hits each of `C_1, …, C_k`. -/
theorem succDiff_eq {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Closeds E}
    (hZ : Measurable Z) (k : ℕ) (C₀ : Set E) (C : Fin k → Set E) (hC₀ : IsCompact C₀)
    (hC : ∀ i, IsCompact (C i)) :
    succDiff (capacity P Z) k C₀ C = (P {ω | (Z ω : Set E) ∩ C₀ = ∅ ∧
      ∀ i, ((Z ω : Set E) ∩ C i).Nonempty}).toReal := by
  induction k generalizing C₀ with
  | zero => simp [← measureReal_setOf_inter_eq_empty_eq_one_sub_capacity hZ.aemeasurable hC₀,
    measureReal_def]
  | succ k ih =>
    let A := {ω | (Z ω : Set E) ∩ C₀ = ∅ ∧ ∀ i, ((Z ω : Set E) ∩ Fin.init C i).Nonempty}
    let B := {ω | (Z ω : Set E) ∩ (C₀ ∪ C (Fin.last k)) = ∅ ∧
      ∀ i, ((Z ω : Set E) ∩ Fin.init C i).Nonempty}
    have hB : MeasurableSet B := by
      simp only [B, ofPred_and, ofPred_forall, Fin.init]
      exact (measurableSet_setOf_inter_eq_empty_of_isCompact hZ (hC₀.union (hC (Fin.last k)))).inter
        (MeasurableSet.iInter fun i : Fin k ↦
          measurableSet_setOf_inter_nonempty_of_isCompact hZ (hC i.castSucc))
    have hBA : B ⊆ A := fun ω ⟨hmiss, hhit⟩ ↦
      ⟨eq_empty_of_subset_empty (hmiss ▸ inter_subset_inter_right _ subset_union_left), hhit⟩
    rw [succDiff_succ, ih C₀ (Fin.init C) hC₀ (fun i ↦ hC i.castSucc),
      ih _ (Fin.init C) (hC₀.union (hC _)) (fun i ↦ hC i.castSucc)]
    refine (measureReal_sdiff hBA hB).symm.trans ?_
    congr 2
    ext ω
    simp only [A, B, Set.mem_sdiff, mem_ofPred_eq, inter_union_distrib_left,
      ← not_nonempty_iff_eq_empty, Set.union_nonempty, Fin.forall_iff_castSucc, Fin.init]
    tauto

/-- In a Hausdorff space, the capacity functional of a random closed set is upper
semicontinuous along decreasing sequences of compact sets: `T(C_n) → T(⋂ C_n)`. -/
theorem tendsto_capacity_iInter [T2Space E] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → Closeds E} (hZ : Measurable Z) {C : ℕ → Set E} (hC : ∀ n, IsCompact (C n))
    (hanti : Antitone C) :
    Tendsto (fun n ↦ capacity P Z (C n)) atTop (𝓝 (capacity P Z (⋂ n, C n))) := by
  let H := fun n ↦ {ω | ((Z ω : Set E) ∩ C n).Nonempty}
  have hH : Antitone H := fun i j hij _ h ↦ h.mono (inter_subset_inter_right _ (hanti hij))
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun n ↦ (measurableSet_setOf_inter_nonempty_of_isCompact hZ (hC n)).nullMeasurableSet) hH
    ⟨0, measure_ne_top P (H 0)⟩
  -- Cantor's intersection theorem for the decreasing compact sets `Z ∩ C n`.
  have hi : (⋂ n, H n) = {ω | ((Z ω : Set E) ∩ (⋂ n, C n)).Nonempty} := by
    ext ω
    rw [mem_iInter, mem_ofPred_eq, inter_iInter]
    refine ⟨fun h ↦ ?_, fun h n ↦ h.mono (iInter_subset _ n)⟩
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n ↦ inter_subset_inter_right _ (hanti (Nat.le_succ n))) h
      ((hC 0).inter_left (Z ω).isClosed) (fun n ↦ (Z ω).isClosed.inter (hC n).isClosed)
  rw [hi] at hlim
  exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hlim

/-- **Properties of capacity functionals.** In a Hausdorff space, the capacity functional `T` of
a random closed set under a probability measure satisfies `0 ≤ T ≤ 1` and `T(∅) = 0`, is upper
semicontinuous along decreasing sequences of compact sets, and is completely alternating: its
successive differences on compact sets are nonnegative. -/
theorem capacity_properties [T2Space E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Closeds E} (hZ : Measurable Z) :
    (∀ C, 0 ≤ capacity P Z C ∧ capacity P Z C ≤ 1) ∧ capacity P Z ∅ = 0 ∧
      (∀ C : ℕ → Set E, (∀ n, IsCompact (C n)) → Antitone C →
        Tendsto (fun n ↦ capacity P Z (C n)) atTop (𝓝 (capacity P Z (⋂ n, C n)))) ∧
      ∀ k (C₀ : Set E) (C : Fin k → Set E), IsCompact C₀ → (∀ i, IsCompact (C i)) →
        0 ≤ succDiff (capacity P Z) k C₀ C :=
  ⟨fun C ↦ ⟨capacity_nonneg P Z C, capacity_le_one P Z C⟩, capacity_empty P Z,
    fun _ hC hanti ↦ tendsto_capacity_iInter hZ hC hanti,
    fun k C₀ C hC₀ hC ↦ by rw [succDiff_eq hZ k C₀ C hC₀ hC]; exact ENNReal.toReal_nonneg⟩

/-- **Uniqueness of the law, for finite measures.** Two random closed sets, under finite measures of
the same total mass, whose capacity functionals agree on compact sets have the same law. -/
theorem map_eq_of_measure_univ_eq_of_capacity_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsFiniteMeasure P] (hP : P univ = P' univ) {Z : Ω → Closeds E}
    {Z' : Ω' → Closeds E} (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P')
    (h : ∀ C, IsCompact C → capacity P Z C = capacity P' Z' C) : P.map Z = P'.map Z' := by
  have : IsFiniteMeasure P' := ⟨hP ▸ measure_lt_top P univ⟩
  refine Measure.ext_of_fell_disjoint fun C hC ↦ ?_
  have hmeas := measurableSet_fell_setOf_disjoint (X := E) hC
  rw [Measure.map_apply_of_aemeasurable hZ hmeas, Measure.map_apply_of_aemeasurable hZ' hmeas,
    ← measureReal_eq_measureReal_iff]
  simp only [preimage_ofPred_eq, disjoint_iff_inter_eq_empty]
  rw [measureReal_setOf_inter_eq_empty_eq_sub_capacity hZ hC,
    measureReal_setOf_inter_eq_empty_eq_sub_capacity hZ' hC, h C hC, measureReal_def, hP,
    ← measureReal_def]

/-- **Uniqueness of the law.** Two random closed sets, under probability measures, whose capacity
functionals agree on compact sets have the same law. -/
theorem map_eq_of_capacity_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {Z : Ω → Closeds E}
    {Z' : Ω' → Closeds E} (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P')
    (h : ∀ C, IsCompact C → capacity P Z C = capacity P' Z' C) : P.map Z = P'.map Z' :=
  map_eq_of_measure_univ_eq_of_capacity_eq (by simp) hZ hZ' h

/-- **The law determines the capacity functional.** Two random closed sets with the same law have
capacity functionals that agree on compact sets. -/
theorem capacity_eq_of_map_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {Z : Ω → Closeds E} {Z' : Ω' → Closeds E} (hZ : AEMeasurable Z P) (hZ' : AEMeasurable Z' P')
    (h : P.map Z = P'.map Z') {C : Set E} (hC : IsCompact C) :
    capacity P Z C = capacity P' Z' C := by
  have hmeas : MeasurableSet {F : Closeds E | ((F : Set E) ∩ C).Nonempty} :=
    measurableSet_setOf_inter_nonempty_of_isCompact measurable_id hC
  rw [capacity_def, capacity_def]
  exact congrArg ENNReal.toReal
    (ProbabilityTheory.IdentDistrib.measure_mem_eq ⟨hZ, hZ', h⟩ hmeas)

end TauCeti.RandomClosedSet
