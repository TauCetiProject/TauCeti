/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
import TauCeti.MeasureTheory.Measure.Comap
import TauCeti.MeasureTheory.Measure.CountablySeparated
import TauCeti.Probability.RandomMeasure.Exhaustion

/-!
# Void probabilities determine the law of a simple point process

The void probabilities of a random measure `N` are the numbers `P(N(A) = 0)`. If the masses of `N`
are natural numbers and `N` has no multiple points, then its void probabilities determine its law:
two such random measures with the same void probabilities on the measurable subsets of the members
of an increasing exhaustion have the same law (Rényi, Mönch). For point processes on a σ-compact
R₁ space it suffices to test the measurable sets with compact closure.

The space has a countable family of measurable sets that separates the points. This family gives
a refining sequence of finite partitions, and for a simple `μ` the mass `μ A` is, from some
partition on, the number of its cells `C` with `μ (A ∩ C) ≠ 0`. So the masses are functions of the
void events `{μ | μ A = 0}`. These form a π-system, since `μ A = 0` and `μ B = 0` together say
that `μ (A ∪ B) = 0`, and therefore the void probabilities determine the joint laws of the masses.

Simplicity cannot be dropped: `N` and `2N` have the same void probabilities.

## Main results

* `MeasureTheory.Measure.map_eq_of_forall_measure_eval_eq_zero`: the theorem for random measures
  on a countably separated measurable space with a measurable exhaustion.
* `TauCeti.PointMeasure.map_eq_of_forall_measure_count_eq_zero`: the **Rényi–Mönch theorem** for
  point processes, with relatively compact windows.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Theorem 9.2.XII, p. 35.
* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Theorem 2.2, p. 52.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

variable {X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-! ### Counting the charged cells -/

/-- The number of cells of the partition `memPartition t n` in which `μ` charges `A`. -/
private noncomputable def chargedCells (t : ℕ → Set X) (A : Set X) (n : ℕ) (μ : Measure X) :
    ℝ≥0∞ :=
  ∑ C ∈ (finite_memPartition t n).toFinset, {μ : Measure X | μ (A ∩ C) = 0}ᶜ.indicator 1 μ

/-- If `μ` has natural-number masses in `A` and no multiple points, and `t` is a separating
sequence, then the number of charged cells is eventually the mass of `A`. -/
private theorem eventually_chargedCells_eq {t : ℕ → Set X} (ht : ∀ n, MeasurableSet (t n))
    (hsep : ∀ x y, (∀ n, x ∈ t n ↔ y ∈ t n) → x = y) {A : Set X}
    {μ : Measure X} (hint : ∀ n, ∀ C ∈ memPartition t n, ∃ k : ℕ, μ (A ∩ C) = k)
    (hs : ∀ x, μ {x} ≤ 1) : ∀ᶠ n in atTop, chargedCells t A n μ = μ A := by
  obtain ⟨k, hk⟩ := hint 0 univ (by simp)
  rw [inter_univ] at hk
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simp [hk]⟩
  have hev := eventually_forall_memPartition_measure_lt ht hsep (μ.restrict A)
    (c := 2) (by simp) fun x ↦ (Measure.restrict_apply_le A {x}).trans_lt
      ((hs x).trans_lt (by norm_num))
  filter_upwards [hev] with n hn
  have hC (C : Set X) (h : C ∈ memPartition t n) : MeasurableSet C :=
    MeasurableSpace.measurableSet_memPartition ht n h
  calc chargedCells t A n μ
      = ∑ C ∈ (finite_memPartition t n).toFinset, μ.restrict A C := by
        refine Finset.sum_congr rfl fun C h ↦ ?_
        rw [Set.Finite.mem_toFinset] at h
        obtain ⟨j, hj⟩ := hint n C h
        have hlt := hn C h
        rw [Measure.restrict_apply (hC C h), inter_comm, hj] at hlt
        rw [Measure.restrict_apply (hC C h), inter_comm C A, hj]
        have hj2 : j < 2 := by exact_mod_cast hlt
        interval_cases j <;> simp [hj]
    _ = μ.restrict A (⋃ C ∈ (finite_memPartition t n).toFinset, C) :=
        (measure_biUnion_finset (fun C h D h' hne ↦ disjoint_memPartition t n
          (by simpa using h) (by simpa using h') hne) fun C h ↦ hC C (by simpa using h)).symm
    _ = μ A := by
        simp only [Set.Finite.mem_toFinset, ← sUnion_eq_biUnion, sUnion_memPartition,
          Measure.restrict_apply_univ]

/-! ### The void events -/

/-- The events `{μ | μ A = 0}` for the measurable sets `A` contained in a member of `K`. -/
private def voidEvents (K : ℕ → Set X) : Set (Set (Measure X)) :=
  {V | ∃ A, MeasurableSet A ∧ (∃ m, A ⊆ K m) ∧ V = {μ | μ A = 0}}

private theorem isPiSystem_voidEvents {K : ℕ → Set X} (hmono : Monotone K) :
    IsPiSystem (voidEvents K) := by
  rintro _ ⟨A, hA, ⟨m, hAm⟩, rfl⟩ _ ⟨B, hB, ⟨n, hBn⟩, rfl⟩ -
  refine ⟨A ∪ B, hA.union hB, ⟨max m n, union_subset (hAm.trans (hmono (le_max_left m n)))
    (hBn.trans (hmono (le_max_right m n)))⟩, ?_⟩
  ext μ
  simp [measure_union_null_iff]

private theorem generateFrom_voidEvents_le (K : ℕ → Set X) :
    MeasurableSpace.generateFrom (voidEvents K) ≤ Measure.instMeasurableSpace := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨A, hA, -, rfl⟩
  exact Measure.measurable_coe hA (measurableSet_singleton 0)

private theorem measurable_chargedCells {K : ℕ → Set X} {t : ℕ → Set X}
    (ht : ∀ n, MeasurableSet (t n)) {A : Set X} (hA : MeasurableSet A) {m : ℕ} (hAm : A ⊆ K m)
    (n : ℕ) : Measurable[MeasurableSpace.generateFrom (voidEvents K)] (chargedCells t A n) := by
  let := MeasurableSpace.generateFrom (voidEvents K)
  refine Finset.measurable_fun_sum _ fun C hC ↦ measurable_one.indicator ?_
  have hV : {μ : Measure X | μ (A ∩ C) = 0} ∈ voidEvents K :=
    ⟨A ∩ C, hA.inter (MeasurableSpace.measurableSet_memPartition ht n (by simpa using hC)),
      ⟨m, inter_subset_left.trans hAm⟩, rfl⟩
  exact (MeasurableSpace.measurableSet_generateFrom hV).compl

/-- The mass of `A` is almost surely the upper limit of the numbers of charged cells. -/
private theorem ae_limsup_chargedCells_eq {t : ℕ → Set X} (ht : ∀ n, MeasurableSet (t n))
    (hsep : ∀ x y, (∀ n, x ∈ t n ↔ y ∈ t n) → x = y) {P : Measure Ω} {N : Ω → Measure X}
    {A : Set X} (hint : ∀ n, ∀ C ∈ memPartition t n, ∀ᵐ ω ∂P, ∃ k : ℕ, N ω (A ∩ C) = k)
    (hs : ∀ᵐ ω ∂P, ∀ x, N ω {x} ≤ 1) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ chargedCells t A n (N ω)) atTop = N ω A := by
  have hcells : ∀ᵐ ω ∂P, ∀ n, ∀ C ∈ memPartition t n, ∃ k : ℕ, N ω (A ∩ C) = k :=
    ae_all_iff.2 fun n ↦ (ae_ball_iff (finite_memPartition t n).countable).2 (hint n)
  filter_upwards [hcells, hs] with ω hω hsω
  exact ((tendsto_congr' (eventually_chargedCells_eq ht hsep hω hsω)).2
    tendsto_const_nhds).limsup_eq

/-! ### Uniqueness -/

namespace MeasureTheory.Measure

/-- **Void probabilities determine the law of a simple random measure.** Let `K` be an increasing
measurable exhaustion of a countably separated measurable space. Let `N` and `N'` be random measures
whose masses of the measurable sets `A ⊆ K m` are almost surely natural numbers, almost surely
without multiple points. If `P(N(A) = 0) = P'(N'(A) = 0)` for all these `A`, then `N` and `N'` have
the same law. The sample spaces may differ, and only the first sample measure needs to be
finite. -/
theorem map_eq_of_forall_measure_eval_eq_zero [MeasurableSpace.CountablySeparated X]
    {K : ℕ → Set X} (hK : ∀ m, MeasurableSet (K m)) (hmono : Monotone K)
    (hKU : ⋃ m, K m = univ) {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P]
    {N : Ω → Measure X} {N' : Ω' → Measure X} (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (hint : ∀ A m, MeasurableSet A → A ⊆ K m → ∀ᵐ ω ∂P, ∃ k : ℕ, N ω A = k)
    (hint' : ∀ A m, MeasurableSet A → A ⊆ K m → ∀ᵐ ω ∂P', ∃ k : ℕ, N' ω A = k)
    (hs : ∀ᵐ ω ∂P, ∀ x, N ω {x} ≤ 1) (hs' : ∀ᵐ ω ∂P', ∀ x, N' ω {x} ≤ 1)
    (h : ∀ A m, MeasurableSet A → A ⊆ K m → P {ω | N ω A = 0} = P' {ω | N' ω A = 0}) :
    P.map N = P'.map N' := by
  obtain ⟨t, ht, hsep⟩ := exists_seq_separating X MeasurableSet.empty univ
  replace hsep : ∀ x y, (∀ n, x ∈ t n ↔ y ∈ t n) → x = y := by simpa using hsep
  -- The two laws agree on the σ-algebra generated by the void events.
  have hvoid {E : Set (Measure X)}
      (hE : MeasurableSet[MeasurableSpace.generateFrom (voidEvents K)] E) :
      P.map N E = P'.map N' E := by
    have hV {A : Set X} {m : ℕ} (hA : MeasurableSet A) (hAm : A ⊆ K m) :
        P.map N {μ | μ A = 0} = P'.map N' {μ | μ A = 0} := by
      have hm : MeasurableSet {μ : Measure X | μ A = 0} :=
        measurable_coe hA (measurableSet_singleton 0)
      rw [map_apply_of_aemeasurable hN hm, map_apply_of_aemeasurable hN' hm]
      exact h A m hA hAm
    refine ext_on_measurableSpace_of_generate_finite _ (voidEvents K) ?_
      (generateFrom_voidEvents_le K) rfl (isPiSystem_voidEvents hmono) ?_ hE
    · rintro _ ⟨A, hA, ⟨m, hAm⟩, rfl⟩
      exact hV hA hAm
    · simpa using hV .empty (empty_subset (K 0))
  refine map_eq_of_forall_map_eval_eq_of_exhaustion hK hmono hKU hN hN' ?_
  rintro k A hA ⟨m, hAm⟩ -
  -- The masses of the sets `A i` are almost surely a function of the void events.
  let G (μ : Measure X) (i : Fin k) : ℝ≥0∞ := limsup (fun n ↦ chargedCells t (A i) n μ) atTop
  have hG : Measurable[MeasurableSpace.generateFrom (voidEvents K)] G := by
    let := MeasurableSpace.generateFrom (voidEvents K)
    exact measurable_pi_iff.2 fun i ↦ .limsup fun n ↦ measurable_chargedCells ht (hA i) (hAm i) n
  have hcell (i : Fin k) {n : ℕ} {C : Set X} (hC : C ∈ memPartition t n) :
      MeasurableSet (A i ∩ C) ∧ A i ∩ C ⊆ K m :=
    ⟨(hA i).inter (MeasurableSpace.measurableSet_memPartition ht n hC),
      inter_subset_left.trans (hAm i)⟩
  have hGN : (fun ω i ↦ N ω (A i)) =ᵐ[P] G ∘ N :=
    (ae_all_iff.2 fun i ↦ ae_limsup_chargedCells_eq ht hsep
      (fun _ _ hC ↦ hint _ m (hcell i hC).1 (hcell i hC).2) hs).mono
      fun ω hω ↦ funext fun i ↦ (hω i).symm
  have hGN' : (fun ω i ↦ N' ω (A i)) =ᵐ[P'] G ∘ N' :=
    (ae_all_iff.2 fun i ↦ ae_limsup_chargedCells_eq ht hsep
      (fun _ _ hC ↦ hint' _ m (hcell i hC).1 (hcell i hC).2) hs').mono
      fun ω hω ↦ funext fun i ↦ (hω i).symm
  have hG' : Measurable G := hG.mono (generateFrom_voidEvents_le K) le_rfl
  rw [map_congr hGN, map_congr hGN',
    ← AEMeasurable.map_map_of_aemeasurable hG'.aemeasurable hN,
    ← AEMeasurable.map_map_of_aemeasurable hG'.aemeasurable hN']
  ext E hE
  rw [map_apply hG' hE, map_apply hG' hE]
  exact hvoid (hG hE)

end MeasureTheory.Measure

namespace TauCeti.PointMeasure

variable {S : Type*} [MeasurableSpace S] [TopologicalSpace S]

/-- **The Rényi–Mönch theorem.** Let `S` be a σ-compact R₁ space whose open sets are measurable and
whose measurable sets include a countable family that separates the points, for instance a locally
compact Polish space with its Borel σ-algebra. Two almost surely simple point processes on `S` with
the same void probabilities `P(N(A) = 0)`, for all measurable `A` with compact closure, have the
same law. The sample spaces may differ, and only the first sample measure needs to be finite. -/
theorem map_eq_of_forall_measure_count_eq_zero [R1Space S] [SigmaCompactSpace S]
    [OpensMeasurableSpace S] [MeasurableSpace.CountablySeparated S] {P : Measure Ω}
    {P' : Measure Ω'} [IsFiniteMeasure P] {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (hs : ∀ᵐ ω ∂P, (N ω).IsSimple) (hs' : ∀ᵐ ω ∂P', (N' ω).IsSimple)
    (h : ∀ A : Set S, MeasurableSet A → IsCompact (closure A) →
      P {ω | (N ω).count A = 0} = P' {ω | (N' ω).count A = 0}) :
    P.map N = P'.map N' := by
  have hnat (ξ : PointMeasure S) {A : Set S} {m : ℕ} (hA : MeasurableSet A)
      (hAm : A ⊆ closure (compactCovering S m)) : ∃ k : ℕ, (ξ : Measure S) A = k :=
    ξ.isIntegerValued.exists_eq_natCast hA
      ((measure_mono hAm).trans_lt (isCompact_compactCovering S m).closure.measure_lt_top)
  -- The σ-algebra of point measures is induced by `toMeasure`.
  apply Measure.map_injective_of_comap measurableSpace_eq_comap
  simp only [AEMeasurable.map_map_of_aemeasurable measurable_toMeasure.aemeasurable hN,
    AEMeasurable.map_map_of_aemeasurable measurable_toMeasure.aemeasurable hN', comp_def]
  refine Measure.map_eq_of_forall_measure_eval_eq_zero (K := fun m ↦ closure (compactCovering S m))
    (fun _ ↦ isClosed_closure.measurableSet)
    (fun _ _ hab ↦ closure_mono (compactCovering_subset S hab))
    (iUnion_closure_compactCovering S) (measurable_toMeasure.comp_aemeasurable hN)
    (measurable_toMeasure.comp_aemeasurable hN')
    (fun A m hA hAm ↦ ae_of_all _ fun ω ↦ hnat (N ω) hA hAm)
    (fun A m hA hAm ↦ ae_of_all _ fun ω ↦ hnat (N' ω) hA hAm)
    (hs.mono fun _ ↦ isSimple_def.1) (hs'.mono fun _ ↦ isSimple_def.1) fun A m hA hAm ↦ ?_
  simpa only [count_eq_zero_iff] using
    h A hA ((isCompact_compactCovering S m).closure.closure_of_subset hAm)

end TauCeti.PointMeasure
