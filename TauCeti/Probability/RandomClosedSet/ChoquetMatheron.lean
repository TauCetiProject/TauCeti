/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.Capacity
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import TauCeti.MeasureTheory.Constructions.Pi.InclusionExclusion
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# The Choquet–Matheron theorem

In a locally compact, second-countable Hausdorff space `E`, a functional `T` on the subsets of
`E` that vanishes at `∅`, is upper semicontinuous along decreasing sequences of compact sets and
is completely alternating on compact sets (`0 ≤ S_k(C_0; C_1, …, C_k)` for the successive
differences `TauCeti.RandomClosedSet.succDiff`) is the capacity functional of a unique law on the
closed sets of `E`, for the Fell σ-algebra `TauCeti.fellMeasurableSpace`. The bounds `0 ≤ T ≤ 1`
on compact sets are consequences of these hypotheses and are not assumed; nothing is claimed about
the values of `T` off the compact sets.

## Main results

* `TauCeti.RandomClosedSet.existsUnique_law_of_capacity`: the **Choquet–Matheron theorem**.

## Proof outline

Fix a countable family of compact sets `U n` such that every compact set `C` inside an open set
`W` has some `U n` with `C ⊆ interior (U n)` and `U n ⊆ W`. For every finite set `I` of indices,
inclusion–exclusion (`TauCeti.allTrueLaw_cylinder_true`) gives a law on `I → Bool` whose atoms are
successive differences of `T` (`TauCeti.RandomClosedSet.succDiff_eq_sum`), hence nonnegative, and
under which the probability that the tests `U i`, `i ∈ A`, are all missed (the event
`FullShift.cylinder A (fun _ ↦ true)`) is `1 - T(⋃_{i ∈ A} U i)`. These laws are projective,
so the Kolmogorov extension theorem gives a law `P` on `ℕ → Bool`. The closed set reconstructed
from `b : ℕ → Bool` is the complement of the union of the interiors of the missed tests. Along a
decreasing sequence of tests shrinking to a compact set `C` (`IsCompact.exists_antitone_iInter_eq`),
upper semicontinuity of `T` shows that
the reconstructed set misses `C` with probability `1 - T(C)`. Uniqueness is
`TauCeti.RandomClosedSet.map_eq_of_capacity_eq`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 2.2.1,
  p. 22, with proof pp. 22–31.
* I. Molchanov, *Theory of Random Sets*, 2nd ed., Springer, 2017, Theorem 1.1.29, p. 15.

Adapted from B. Braams, `lean-MSSS`, `MSSS/StochasticGeometry/ClosedSetCapacity.lean`
(<https://github.com/bjbraams/lean-MSSS>), where `0 ≤ T ≤ 1` is assumed everywhere and the tests
are finite unions of closures of basic open sets.
-/

public section

noncomputable section

open MeasureTheory Set SymbolicDynamics Filter TopologicalSpace
open scoped ENNReal Topology

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {E : Type*}

/-- Complete alternation, reindexed by a finite type: the alternating sum over the subsets of a
finite family of compact sets is nonnegative. -/
private theorem sum_finset_nonneg_of_alternating {T : Set E → ℝ} [TopologicalSpace E]
    (halt : ∀ k (C₀ : Set E) (C : Fin k → Set E), IsCompact C₀ → (∀ i, IsCompact (C i)) →
      0 ≤ succDiff T k C₀ C) {ι : Type*} [Fintype ι] {C₀ : Set E} (hC₀ : IsCompact C₀)
    {C : ι → Set E} (hC : ∀ i, IsCompact (C i)) :
    0 ≤ ∑ J : Finset ι, (-1 : ℝ) ^ J.card * (1 - T (C₀ ∪ ⋃ i ∈ J, C i)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have h := halt _ C₀ (C ∘ e) hC₀ fun i ↦ hC (e i)
  rw [succDiff_eq_sum] at h
  refine h.trans_eq (Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun J ↦ ?_)
  rw [Equiv.finsetCongr_apply, Finset.card_map, Finset.map_eq_image,
    Finset.set_biUnion_finset_image]
  simp only [Function.comp_apply, Equiv.coe_toEmbedding]

/-! ### Finite laws of missed tests -/

/-- The atoms of the law of missed tests built from `T` are successive differences of `T`. -/
private theorem atom_nonneg [TopologicalSpace E] {T : Set E → ℝ}
    (halt : ∀ k (C₀ : Set E) (C : Fin k → Set E), IsCompact C₀ → (∀ i, IsCompact (C i)) →
      0 ≤ succDiff T k C₀ C) {α : Type*} [Fintype α] [DecidableEq α] {K : α → Set E}
    (hK : ∀ i, IsCompact (K i)) (B : Finset α) :
    0 ≤ allTrueAtom (fun A ↦ 1 - T (⋃ i ∈ A, K i)) B := by
  have h := sum_finset_nonneg_of_alternating halt (B.isCompact_biUnion fun i _ ↦ hK i)
    (C := fun i : {i // i ∉ B} ↦ K i) fun i ↦ hK i
  rw [allTrueAtom_def]
  refine h.trans_eq (Finset.sum_nbij' (fun J ↦ B ∪ J.map (.subtype _))
    (fun U ↦ (U \ B).subtype (· ∉ B)) (by simp) (by simp) (fun J _ ↦ ?_) (fun U hU ↦ ?_)
    fun J _ ↦ ?_)
  · ext i
    simp only [Finset.mem_subtype, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨.inr ⟨i, h, rfl⟩, i.property⟩⟩
    obtain ⟨j, hj, hji⟩ := h.1.resolve_left h.2
    rwa [← Subtype.ext hji]
  · have hBU : B ⊆ U := (Finset.mem_filter.1 hU).2
    rw [Finset.subtype_map, Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_sdiff.1 hi).2,
      Finset.union_sdiff_of_subset hBU]
  · have hd : Disjoint B (J.map (.subtype _)) :=
      Finset.disjoint_left.2 fun i hiB hiJ ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hiJ
        exact j.property hiB
    rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm, Finset.card_map]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.set_biUnion_union,
      Finset.map_eq_image, Finset.set_biUnion_finset_image, Function.Embedding.coe_subtype]

/-! ### The law on `ℕ → Bool` -/

/-- **Kolmogorov extension.** A completely alternating `T` vanishing at `∅` gives a probability
law on `ℕ → Bool` under which all tests `K i`, `i ∈ A`, are missed with probability
`1 - T(⋃_{i ∈ A} K i)`. -/
private theorem exists_law_allTrue [TopologicalSpace E] {T : Set E → ℝ} (hT0 : T ∅ = 0)
    (halt : ∀ k (C₀ : Set E) (C : Fin k → Set E), IsCompact C₀ → (∀ i, IsCompact (C i)) →
      0 ≤ succDiff T k C₀ C) {K : ℕ → Set E} (hK : ∀ i, IsCompact (K i)) :
    ∃ P : Measure (ℕ → Bool), IsProbabilityMeasure P ∧
      ∀ A : Finset ℕ, P (FullShift.cylinder A (fun _ ↦ true)) =
        ENNReal.ofReal (1 - T (⋃ i ∈ A, K i)) := by
  classical
  let p (I : Finset ℕ) := allTrueLaw fun A : Finset I ↦ 1 - T (⋃ i ∈ A, K i)
  have hp (I : Finset ℕ) (A : Finset I) :
      p I (FullShift.cylinder A (fun _ ↦ true)) = ENNReal.ofReal (1 - T (⋃ i ∈ A, K i)) :=
    allTrueLaw_cylinder_true (atom_nonneg halt (K := fun i : I ↦ K i) fun i ↦ hK i) A
  have (I : Finset ℕ) : IsProbabilityMeasure (p I) :=
    ⟨by simpa [FullShift.cylinder, hT0] using hp I ∅⟩
  have hproj : IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ Bool) p := by
    intro I J hJI
    let e : J ↪ I := ⟨fun i ↦ ⟨i, hJI i.property⟩, fun i j he ↦
      Subtype.ext (congrArg (fun x : I ↦ x.val) he)⟩
    refine (measure_ext_of_cylinder_true fun A ↦ ?_).symm
    have hpre : Finset.restrict₂ (π := fun _ : ℕ ↦ Bool) hJI ⁻¹'
        FullShift.cylinder A (fun _ ↦ true) =
        FullShift.cylinder (A.map e) (fun _ ↦ true) := by
      ext b
      simp only [mem_preimage, FullShift.mem_cylinder, Finset.mem_map]
      refine ⟨fun h i ⟨j, hj, hji⟩ ↦ hji ▸ h j hj, fun h j hj ↦ h (e j) ⟨j, hj, rfl⟩⟩
    rw [Measure.map_apply (μ := p I) (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ Bool) hJI)
      (FullShift.measurableSet_cylinder _ _), hpre,
      hp, hp, Finset.map_eq_image, Finset.set_biUnion_finset_image]
    -- The embedding `e` does not change the underlying indices.
    rfl
  refine ⟨projectiveLimit p hproj, inferInstance, fun A ↦ ?_⟩
  have hpre : A.restrict (π := fun _ : ℕ ↦ Bool) ⁻¹'
      FullShift.cylinder (Finset.univ : Finset A) (fun _ ↦ true) =
      FullShift.cylinder A (fun _ ↦ true) := by
    ext b
    simp [FullShift.mem_cylinder]
  rw [← hpre, ← Measure.map_apply A.measurable_restrict (FullShift.measurableSet_cylinder _ _),
    isProjectiveLimit_projectiveLimit hproj A, hp]
  congr 3
  ext x
  simp

/-- A law with the miss probabilities of `exists_law_allTrue` almost surely respects
inclusions between finite unions of tests: missing the tests in `J` forces missing every test
contained in their union. -/
private theorem ae_allTrue_imp {T : Set E → ℝ} {K : ℕ → Set E} {P : Measure (ℕ → Bool)}
    (hP : ∀ A : Finset ℕ, P (FullShift.cylinder A (fun _ ↦ true)) =
        ENNReal.ofReal (1 - T (⋃ i ∈ A, K i))) :
    ∀ᵐ b ∂P, ∀ (i : ℕ) (J : Finset ℕ), K i ⊆ ⋃ j ∈ J, K j →
      b ∈ FullShift.cylinder J (fun _ ↦ true) → b i = true := by
  classical
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun J ↦ ?_
  by_cases hsub : K i ⊆ ⋃ j ∈ J, K j
  · have heq :
        P (FullShift.cylinder J (fun _ ↦ true) ∩ FullShift.cylinder {i} (fun _ ↦ true)) =
          P (FullShift.cylinder J (fun _ ↦ true)) := by
      rw [← FullShift.cylinder_union, hP, hP, Finset.set_biUnion_union,
        Finset.set_biUnion_singleton, union_eq_left.2 hsub]
    have hnull :
        P (FullShift.cylinder J (fun _ ↦ true) \ FullShift.cylinder {i} (fun _ ↦ true)) = 0 := by
      rw [← sdiff_inter_self_eq_sdiff, inter_comm, measure_sdiff inter_subset_left
        ((FullShift.measurableSet_cylinder _ _).inter
          (FullShift.measurableSet_cylinder _ _)).nullMeasurableSet
        (ne_top_of_le_ne_top (hP J ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)),
        heq, tsub_self]
    rw [ae_iff]
    refine measure_mono_null (fun b hb ↦ ?_) hnull
    simp only [mem_ofPred_eq, Classical.not_imp] at hb
    exact ⟨hb.2.1, by simpa [FullShift.mem_cylinder] using hb.2.2⟩
  · exact ae_of_all _ fun _ h ↦ absurd h hsub

/-! ### Reconstruction of a closed set -/

variable [TopologicalSpace E]

/-- The closed set reconstructed from the missed tests: the complement of the union of the
interiors of the tests `K i` with `b i = true`. -/
private def closedOfMissed (K : ℕ → Set E) (b : ℕ → Bool) : Closeds E :=
  ⟨(⋃ i, ⋃ (_ : b i = true), interior (K i))ᶜ,
    (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_interior).isClosed_compl⟩

/-- The reconstructed closed set misses a compact set `C` exactly when finitely many of the
interiors of the missed tests cover `C`. -/
private theorem closedOfMissed_inter_eq_empty_iff (K : ℕ → Set E) (b : ℕ → Bool) {C : Set E}
    (hC : IsCompact C) : (closedOfMissed K b : Set E) ∩ C = ∅ ↔
      ∃ J : Finset ℕ, b ∈ FullShift.cylinder J (fun _ ↦ true) ∧ C ⊆ ⋃ j ∈ J, interior (K j) := by
  have he : (closedOfMissed K b : Set E) ∩ C = ∅ ↔ C ⊆ ⋃ j ∈ {j | b j = true}, interior (K j) := by
    simp only [closedOfMissed, Closeds.coe_mk, ← disjoint_iff_inter_eq_empty,
      disjoint_compl_left_iff_subset, mem_ofPred_eq]
  rw [he]
  constructor
  · intro h
    obtain ⟨J, hJI, hJ, hJC⟩ := hC.elim_finite_subcover_image (fun j _ ↦ isOpen_interior) h
    exact ⟨hJ.toFinset, fun j hj ↦ hJI (hJ.mem_toFinset.1 hj), by simpa using hJC⟩
  · rintro ⟨J, hJ, hCJ⟩
    exact hCJ.trans (iUnion₂_mono' fun j hj ↦ ⟨j, hJ j hj, subset_rfl⟩)

/-- The reconstruction of a closed set is measurable for the Fell σ-algebra. -/
private theorem measurable_closedOfMissed (K : ℕ → Set E) : Measurable (closedOfMissed K) := by
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  have he : {b | Disjoint (closedOfMissed K b : Set E) C} =
      ⋃ J : Finset ℕ, ⋃ (_ : C ⊆ ⋃ j ∈ J, interior (K j)), FullShift.cylinder J (fun _ ↦ true) := by
    ext b
    simp only [mem_ofPred_eq, disjoint_iff_inter_eq_empty, closedOfMissed_inter_eq_empty_iff K b hC,
      mem_iUnion, exists_prop, and_comm]
  rw [he]
  exact .iUnion fun J ↦ .iUnion fun _ ↦ FullShift.measurableSet_cylinder _ _

/-- Under a law with the miss probabilities of `exists_law_allTrue`, the reconstructed closed set
misses a compact set `C` with probability `1 - T(C)`. -/
private theorem measure_closedOfMissed_inter_eq_empty [T2Space E] {T : Set E → ℝ}
    (husc : ∀ C : ℕ → Set E, (∀ n, IsCompact (C n)) → Antitone C →
      Tendsto (fun n ↦ T (C n)) atTop (𝓝 (T (⋂ n, C n))))
    {K : ℕ → Set E} (hK : ∀ i, IsCompact (K i))
    (hB : ∀ C W, IsCompact C → IsOpen W → C ⊆ W → ∃ n, C ⊆ interior (K n) ∧ K n ⊆ W)
    {P : Measure (ℕ → Bool)}
    (hP : ∀ A : Finset ℕ, P (FullShift.cylinder A (fun _ ↦ true)) =
        ENNReal.ofReal (1 - T (⋃ i ∈ A, K i)))
    {C : Set E} (hC : IsCompact C) :
    P {b | (closedOfMissed K b : Set E) ∩ C = ∅} = ENNReal.ofReal (1 - T C) := by
  obtain ⟨D, hD, hCD, hDC⟩ := hC.exists_antitone_iInter_eq hB
  let A (n : ℕ) : Set (ℕ → Bool) := FullShift.cylinder {D n} (fun _ ↦ true)
  have himp := ae_allTrue_imp hP
  -- Up to a null set, missing `C` is missing one of the tests `K (D n)`.
  have hmiss : {b | (closedOfMissed K b : Set E) ∩ C = ∅} =ᵐ[P] ⋃ n, A n := by
    filter_upwards [himp] with b hb
    simp only [closedOfMissed_inter_eq_empty_iff K b hC, mem_iUnion,
      A, FullShift.mem_cylinder, Finset.mem_singleton, forall_eq]
    refine ⟨fun ⟨J, hJ, hCJ⟩ ↦ ?_, fun ⟨n, hn⟩ ↦
      ⟨{D n}, by simpa [FullShift.mem_cylinder] using hn, by simpa using hCD n⟩⟩
    have hnhds : (⋃ j ∈ J, interior (K j)) ∈ 𝓝ˢ (⋂ n, K (D n)) :=
      hDC ▸ (isOpen_biUnion fun _ _ ↦ isOpen_interior).mem_nhdsSet.2 hCJ
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hD.directed_ge (fun n ↦ hK (D n))
      (fun n ↦ (hK (D n)).isClosed) hnhds
    exact ⟨n, hb _ J (hn.trans (iUnion₂_mono fun _ _ ↦ interior_subset)) hJ⟩
  -- Up to null sets, the events `A n` increase.
  have hacc (n : ℕ) : P (accumulate A n) = P (A n) := by
    refine measure_congr ?_
    filter_upwards [himp] with b hb
    simp only [mem_accumulate, A, FullShift.mem_cylinder, Finset.mem_singleton, forall_eq]
    exact ⟨fun ⟨m, hmn, hm⟩ ↦ hb _ {D m} (by simpa using hD hmn)
      (by simpa [FullShift.mem_cylinder] using hm), fun h ↦ ⟨n, le_rfl, h⟩⟩
  have hlim := tendsto_measure_iUnion_accumulate (μ := P) (s := A)
  simp only [hacc, A, hP, Finset.set_biUnion_singleton] at hlim
  have hT := husc (K ∘ D) (fun n ↦ hK (D n)) hD
  simp only [Function.comp_apply, hDC] at hT
  rw [measure_congr hmiss]
  exact tendsto_nhds_unique hlim (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hT))

/-- **The Choquet–Matheron theorem.** In a locally compact, second-countable Hausdorff space, a
functional `T` on the subsets that vanishes at `∅`, is upper semicontinuous along decreasing
sequences of compact sets and is completely alternating on compact sets is, on the compact sets,
the capacity functional `C ↦ Q {F | F ∩ C ≠ ∅}` of a unique probability law `Q` on the closed sets
with the Fell σ-algebra. The bounds `0 ≤ T ≤ 1` on compact sets follow from these hypotheses. -/
theorem existsUnique_law_of_capacity [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] (T : Set E → ℝ) (hT0 : T ∅ = 0)
    (husc : ∀ C : ℕ → Set E, (∀ n, IsCompact (C n)) → Antitone C →
      Tendsto (fun n ↦ T (C n)) atTop (𝓝 (T (⋂ n, C n))))
    (halt : ∀ k (C₀ : Set E) (C : Fin k → Set E), IsCompact C₀ → (∀ i, IsCompact (C i)) →
      0 ≤ succDiff T k C₀ C) :
    ∃! Q : Measure (Closeds E), IsProbabilityMeasure Q ∧
      ∀ C, IsCompact C → (Q {F | ((F : Set E) ∩ C).Nonempty}).toReal = T C := by
  obtain ⟨𝒦, h𝒦c, h𝒦, hbetween⟩ := exists_countable_compact_between E
  obtain ⟨K, rfl⟩ := h𝒦c.exists_eq_range (by
    obtain ⟨K, hK, -⟩ := hbetween ∅ ∅ isCompact_empty isOpen_empty subset_rfl
    exact ⟨K, hK⟩)
  have hK (i : ℕ) : IsCompact (K i) := h𝒦 _ (mem_range_self i)
  have hB (C W : Set E) (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W) :
      ∃ n, C ⊆ interior (K n) ∧ K n ⊆ W := by
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := hbetween C W hC hW hCW
    exact ⟨n, h⟩
  obtain ⟨P, hP1, hP⟩ := exists_law_allTrue hT0 halt hK
  have hm := measurable_closedOfMissed K
  -- Complete alternation of order `0` gives `T ≤ 1` on compact sets.
  have hT1 (C : Set E) (hC : IsCompact C) : T C ≤ 1 := by
    simpa using halt 0 C Fin.elim0 hC fun i ↦ i.elim0
  have hQ (C : Set E) (hC : IsCompact C) :
      ((P.map (closedOfMissed K)) {F | ((F : Set E) ∩ C).Nonempty}).toReal = T C := by
    have hmeas : MeasurableSet {F : Closeds E | ((F : Set E) ∩ C).Nonempty} :=
      measurableSet_setOf_inter_nonempty_of_isCompact measurable_id hC
    rw [Measure.map_apply hm hmeas, preimage_ofPred_eq,
      ← capacity_def, ← sub_sub_cancel 1 (capacity _ _ _),
      ← measureReal_setOf_inter_eq_empty_eq_one_sub_capacity hm hC, measureReal_def,
      measure_closedOfMissed_inter_eq_empty husc hK hB hP hC,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hT1 C hC)), sub_sub_cancel]
  refine ⟨_, ⟨inferInstance, hQ⟩, fun Q ⟨_, hQ'⟩ ↦ ?_⟩
  simpa using map_eq_of_capacity_eq (P := Q) (P' := P.map (closedOfMissed K)) measurable_id
    measurable_id fun C hC ↦ by
      rw [capacity_def, capacity_def]
      exact (hQ' C hC).trans (hQ C hC).symm

end TauCeti.RandomClosedSet
