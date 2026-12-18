/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomClosedSet.Capacity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import TauCeti.Combinatorics.Enumerative.Inversion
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

* `TauCeti.RandomClosedSet.succDiff_eq_sum`: the successive differences are the
  alternating sums `S_k(C_0; C_1, …, C_k) = ∑_J (-1)^|J| (1 - T(C_0 ∪ ⋃_{i ∈ J} C_i))` over the
  subsets `J` of `{1, …, k}`.
* `TauCeti.RandomClosedSet.existsUnique_law_of_capacity`: the **Choquet–Matheron theorem**.

## Proof outline

Fix a countable family of compact sets `U n` such that every compact set `C` inside an open set
`W` has some `U n` with `C ⊆ interior (U n)` and `U n ⊆ W`. For every finite set `I` of indices,
inclusion–exclusion (subset inversion, `Finset.sum_superset_eq_iff`) gives a law on `I → Bool`
whose atoms are successive differences of `T`, hence nonnegative, and under which the probability
that the tests `U i`, `i ∈ A`, are all missed is `1 - T(⋃_{i ∈ A} U i)`. These laws are projective,
so the Kolmogorov extension theorem gives a law `P` on `ℕ → Bool`. The closed set reconstructed
from `b : ℕ → Bool` is the complement of the union of the interiors of the missed tests. Along a
decreasing sequence of tests shrinking to a compact set `C`, upper semicontinuity of `T` shows that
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

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {E : Type*}

/-- The **successive differences as alternating sums**: `S_k(C_0; C_1, …, C_k)` is the sum of
`(-1)^|J| (1 - T(C_0 ∪ ⋃_{i ∈ J} C_i))` over the subsets `J` of `{1, …, k}`. -/
theorem succDiff_eq_sum (T : Set E → ℝ) (k : ℕ) (C₀ : Set E) (C : Fin k → Set E) :
    succDiff T k C₀ C = ∑ J : Finset (Fin k), (-1 : ℝ) ^ J.card * (1 - T (C₀ ∪ ⋃ i ∈ J, C i)) := by
  rw [← Finset.powerset_univ]
  induction k generalizing C₀ with
  | zero => simp
  | succ k ih =>
    let u : Finset (Fin k) := Finset.univ
    let v : Finset (Fin (k + 1)) := u.image Fin.castSucc
    have hl : Fin.last k ∉ v := by simp [v, u]
    have hu : (Finset.univ : Finset (Fin (k + 1))) = insert (Fin.last k) v := by
      simp only [v, u, Fin.image_castSucc, Finset.insert_compl_self]
    have hI : Set.InjOn (Finset.image (Fin.castSucc : Fin k → Fin (k + 1))) ↑u.powerset :=
      Finset.image_injOn_powerset_of_injOn (Fin.castSucc_injective k).injOn
    have hcard (J : Finset (Fin k)) : (J.image Fin.castSucc).card = J.card :=
      Finset.card_image_of_injective J (Fin.castSucc_injective k)
    have hJ (J : Finset (Fin k)) : (⋃ i ∈ J.image Fin.castSucc, C i) = ⋃ i ∈ J, Fin.init C i := by
      rw [Finset.set_biUnion_finset_image, Fin.init_def]
    have hlast (J : Finset (Fin k)) : (⋃ i ∈ insert (Fin.last k) (J.image Fin.castSucc), C i) =
        C (Fin.last k) ∪ ⋃ i ∈ J, Fin.init C i := by
      rw [Finset.set_biUnion_insert, hJ]
    have hnot (J : Finset (Fin k)) : Fin.last k ∉ J.image Fin.castSucc := fun h ↦
      hl (Finset.image_mono _ (Finset.subset_univ J) h)
    rw [succDiff_succ, ih, ih, hu, Finset.sum_powerset_insert hl]
    dsimp only [v]
    rw [Finset.powerset_image, Finset.sum_image hI, Finset.sum_image hI]
    simp only [u, hcard, hJ, hlast, Finset.card_insert_of_notMem (hnot _), pow_succ, mul_neg_one,
      neg_mul, Finset.sum_neg_distrib, ← union_assoc, sub_eq_add_neg]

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

/-- The event that all tests indexed by `A` are missed. -/
private def missEvent {α : Type*} (A : Finset α) : Set (α → Bool) :=
  {b | ∀ i ∈ A, b i = true}

/-- Miss events are measurable. -/
private theorem measurableSet_missEvent {α : Type*} (A : Finset α) :
    MeasurableSet (missEvent A) := by
  have : missEvent A = ⋂ i ∈ A, (fun b : α → Bool ↦ b i) ⁻¹' {true} := by
    ext b
    simp [missEvent]
  rw [this]
  exact Finset.measurableSet_biInter A fun i _ ↦ measurable_pi_apply i (measurableSet_singleton _)

/-- Missing the tests of `A ∪ B` is missing those of `A` and those of `B`. -/
private theorem missEvent_union {α : Type*} [DecidableEq α] (A B : Finset α) :
    missEvent (A ∪ B) = missEvent A ∩ missEvent B := by
  ext b
  simp only [missEvent, mem_ofPred_eq, Finset.mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (.inl hi), fun i hi ↦ h i (.inr hi)⟩,
    fun ⟨hA, hB⟩ i hi ↦ hi.elim (hA i) (hB i)⟩

/-- Missing the single test `i` means `b i = true`. -/
private theorem missEvent_singleton {α : Type*} (i : α) (b : α → Bool) :
    b ∈ missEvent {i} ↔ b i = true := by
  simp [missEvent]

/-- The miss events generate the product σ-algebra on `α → Bool`. -/
private theorem generateFrom_missEvent (α : Type*) :
    (inferInstance : MeasurableSpace (α → Bool)) =
      MeasurableSpace.generateFrom (range (missEvent (α := α))) := by
  let m := MeasurableSpace.generateFrom (range (missEvent (α := α)))
  have heval (i : α) : Measurable[m] (fun b : α → Bool ↦ b i) := by
    refine measurable_to_bool ?_
    have he : (fun b : α → Bool ↦ b i) ⁻¹' {true} = missEvent {i} := by
      ext b
      simp [missEvent_singleton]
    rw [he]
    exact MeasurableSpace.measurableSet_generateFrom (mem_range_self {i})
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · exact iSup_le fun i ↦ measurable_iff_comap_le.mp (heval i)
  · rintro _ ⟨A, rfl⟩
    exact measurableSet_missEvent A

/-- Finite measures on `α → Bool` are determined by their values on the miss events. -/
private theorem measure_eq_of_missEvent_eq {α : Type*} {μ ν : Measure (α → Bool)}
    [IsFiniteMeasure μ] (h : ∀ A : Finset α, μ (missEvent A) = ν (missEvent A)) : μ = ν := by
  classical
  have hp : IsPiSystem (range (missEvent (α := α))) := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ _
    exact ⟨A ∪ B, missEvent_union A B⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ : ℕ ↦ univ) (generateFrom_missEvent α) hp
    (iUnion_const _) (fun _ ↦ ⟨∅, by simp [missEvent]⟩) (fun _ ↦ measure_ne_top _ _) ?_
  rintro _ ⟨A, rfl⟩
  exact h A

/-- The inclusion–exclusion mass of the event that exactly the tests in `B` are missed. -/
private def atom {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α → ℝ) (B : Finset α) : ℝ :=
  ∑ U with B ⊆ U, ((-1 : ℤ) ^ (U \ B).card) • a U

/-- The law on `α → Bool` with the masses `atom a B` at the indicators of the sets `B`. -/
private def finiteLaw {α : Type*} [Fintype α] [DecidableEq α] (a : Finset α → ℝ) :
    Measure (α → Bool) :=
  ∑ B : Finset α, ENNReal.ofReal (atom a B) • Measure.dirac (fun i ↦ decide (i ∈ B))

/-- **Inclusion–exclusion.** If all atoms are nonnegative, the finite law gives the event of
missing the tests in `A` the mass `a A`. -/
private theorem finiteLaw_missEvent {α : Type*} [Fintype α] [DecidableEq α] {a : Finset α → ℝ}
    (h : ∀ B, 0 ≤ atom a B) (A : Finset α) :
    finiteLaw a (missEvent A) = ENNReal.ofReal (a A) := by
  have hmem (B : Finset α) : (fun i ↦ decide (i ∈ B)) ∈ missEvent A ↔ A ⊆ B := by
    simp [missEvent, Finset.subset_iff]
  simp only [finiteLaw, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_missEvent A), smul_eq_mul]
  classical
  simp only [Set.indicator_apply, hmem, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun B _ ↦ h B,
    (Finset.sum_superset_eq_iff (atom a) a).2 (fun _ ↦ rfl) A]

/-- The atoms of the law of missed tests built from `T` are successive differences of `T`. -/
private theorem atom_nonneg [TopologicalSpace E] {T : Set E → ℝ}
    (halt : ∀ k (C₀ : Set E) (C : Fin k → Set E), IsCompact C₀ → (∀ i, IsCompact (C i)) →
      0 ≤ succDiff T k C₀ C) {α : Type*} [Fintype α] [DecidableEq α] {K : α → Set E}
    (hK : ∀ i, IsCompact (K i)) (B : Finset α) :
    0 ≤ atom (fun A ↦ 1 - T (⋃ i ∈ A, K i)) B := by
  have h := sum_finset_nonneg_of_alternating halt (B.isCompact_biUnion fun i _ ↦ hK i)
    (C := fun i : {i // i ∉ B} ↦ K i) fun i ↦ hK i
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
private theorem exists_law_missEvent [TopologicalSpace E] {T : Set E → ℝ} (hT0 : T ∅ = 0)
    (halt : ∀ k (C₀ : Set E) (C : Fin k → Set E), IsCompact C₀ → (∀ i, IsCompact (C i)) →
      0 ≤ succDiff T k C₀ C) {K : ℕ → Set E} (hK : ∀ i, IsCompact (K i)) :
    ∃ P : Measure (ℕ → Bool), IsProbabilityMeasure P ∧
      ∀ A : Finset ℕ, P (missEvent A) = ENNReal.ofReal (1 - T (⋃ i ∈ A, K i)) := by
  classical
  let p (I : Finset ℕ) := finiteLaw fun A : Finset I ↦ 1 - T (⋃ i ∈ A, K i)
  have hp (I : Finset ℕ) (A : Finset I) :
      p I (missEvent A) = ENNReal.ofReal (1 - T (⋃ i ∈ A, K i)) :=
    finiteLaw_missEvent (atom_nonneg halt (K := fun i : I ↦ K i) fun i ↦ hK i) A
  have (I : Finset ℕ) : IsProbabilityMeasure (p I) :=
    ⟨by simpa [missEvent, hT0] using hp I ∅⟩
  have hproj : IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ Bool) p := by
    intro I J hJI
    let e : J ↪ I := ⟨fun i ↦ ⟨i, hJI i.property⟩, fun i j he ↦
      Subtype.ext (congrArg (fun x : I ↦ x.val) he)⟩
    refine (measure_eq_of_missEvent_eq fun A ↦ ?_).symm
    have hpre : Finset.restrict₂ (π := fun _ : ℕ ↦ Bool) hJI ⁻¹' missEvent A =
        missEvent (A.map e) := by
      ext b
      simp only [preimage, missEvent, mem_ofPred_eq, Finset.mem_map]
      refine ⟨fun h i ⟨j, hj, hji⟩ ↦ hji ▸ h j hj, fun h j hj ↦ h (e j) ⟨j, hj, rfl⟩⟩
    rw [Measure.map_apply (μ := p I) (Finset.measurable_restrict₂ (X := fun _ : ℕ ↦ Bool) hJI)
      (measurableSet_missEvent A), hpre,
      hp, hp, Finset.map_eq_image, Finset.set_biUnion_finset_image]
    -- The embedding `e` does not change the underlying indices.
    rfl
  refine ⟨projectiveLimit p hproj, inferInstance, fun A ↦ ?_⟩
  have hpre : A.restrict (π := fun _ : ℕ ↦ Bool) ⁻¹' missEvent (Finset.univ : Finset A) =
      missEvent A := by
    ext b
    simp [missEvent]
  rw [← hpre, ← Measure.map_apply A.measurable_restrict (measurableSet_missEvent _),
    isProjectiveLimit_projectiveLimit hproj A, hp]
  congr 3
  ext x
  simp

/-- A law with the miss probabilities of `exists_law_missEvent` almost surely respects
inclusions between finite unions of tests: missing the tests in `J` forces missing every test
contained in their union. -/
private theorem ae_missEvent_imp {T : Set E → ℝ} {K : ℕ → Set E} {P : Measure (ℕ → Bool)}
    (hP : ∀ A : Finset ℕ, P (missEvent A) = ENNReal.ofReal (1 - T (⋃ i ∈ A, K i))) :
    ∀ᵐ b ∂P, ∀ (i : ℕ) (J : Finset ℕ), K i ⊆ ⋃ j ∈ J, K j → b ∈ missEvent J → b i = true := by
  classical
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun J ↦ ?_
  by_cases hsub : K i ⊆ ⋃ j ∈ J, K j
  · have heq : P (missEvent J ∩ missEvent {i}) = P (missEvent J) := by
      rw [← missEvent_union, hP, hP, Finset.set_biUnion_union, Finset.set_biUnion_singleton,
        union_eq_left.2 hsub]
    have hnull : P (missEvent J \ missEvent {i}) = 0 := by
      rw [← sdiff_inter_self_eq_sdiff, inter_comm, measure_sdiff inter_subset_left
        ((measurableSet_missEvent J).inter (measurableSet_missEvent _)).nullMeasurableSet
        (ne_top_of_le_ne_top (hP J ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)),
        heq, tsub_self]
    rw [ae_iff]
    refine measure_mono_null (fun b hb ↦ ?_) hnull
    simp only [mem_ofPred_eq, Classical.not_imp] at hb
    exact ⟨hb.2.1, by rw [missEvent_singleton]; exact hb.2.2⟩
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
      ∃ J : Finset ℕ, b ∈ missEvent J ∧ C ⊆ ⋃ j ∈ J, interior (K j) := by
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
      ⋃ J : Finset ℕ, ⋃ (_ : C ⊆ ⋃ j ∈ J, interior (K j)), missEvent J := by
    ext b
    simp only [mem_ofPred_eq, disjoint_iff_inter_eq_empty, closedOfMissed_inter_eq_empty_iff K b hC,
      mem_iUnion, exists_prop, and_comm]
  rw [he]
  exact .iUnion fun J ↦ .iUnion fun _ ↦ measurableSet_missEvent J

/-- In a Hausdorff space, a compact set `C` is the intersection of a decreasing sequence of tests
from a family with compact members between compact and open sets, each with `C` in its interior. -/
private theorem exists_antitone_tests [T2Space E] {K : ℕ → Set E}
    (hK : ∀ i, IsCompact (K i))
    (hB : ∀ C W, IsCompact C → IsOpen W → C ⊆ W → ∃ n, C ⊆ interior (K n) ∧ K n ⊆ W)
    {C : Set E} (hC : IsCompact C) :
    ∃ D : ℕ → ℕ, Antitone (K ∘ D) ∧ (∀ n, C ⊆ interior (K (D n))) ∧ ⋂ n, K (D n) = C := by
  classical
  -- The open sets `V m` containing `C` have intersection `C`.
  let V (m : ℕ) : Set E := if Disjoint (K m) C then (K m)ᶜ else univ
  have hVo (m : ℕ) : IsOpen (V m) := by
    by_cases h : Disjoint (K m) C <;> simp [V, h, (hK m).isClosed.isOpen_compl]
  have hVC (m : ℕ) : C ⊆ V m := by
    by_cases h : Disjoint (K m) C
    · simpa [V, h] using h.symm.subset_compl_right
    · simp [V, h]
  choose f hf₁ hf₂ using fun W (hW : IsOpen W) (hCW : C ⊆ W) ↦ hB C W hC hW hCW
  let S := {n : ℕ // C ⊆ interior (K n)}
  let next (m : ℕ) (n : S) : S :=
    ⟨f _ ((hVo m).inter isOpen_interior) (subset_inter (hVC m) n.property), hf₁ _ _ _⟩
  let D : ℕ → S := fun m ↦ Nat.rec ⟨f _ (hVo 0) (hVC 0), hf₁ _ _ _⟩ (fun m n ↦ next (m + 1) n) m
  have hDV (m : ℕ) : K (D m).val ⊆ V m := by
    cases m with
    | zero => exact hf₂ _ _ _
    | succ m => exact (hf₂ _ _ _).trans inter_subset_left
  refine ⟨fun m ↦ (D m).val, antitone_nat_of_succ_le fun m ↦
    (hf₂ _ _ _).trans (inter_subset_right.trans interior_subset), fun m ↦ (D m).property,
    Subset.antisymm (fun x hx ↦ ?_) (subset_iInter fun m ↦ (D m).property.trans interior_subset)⟩
  by_contra hxC
  obtain ⟨m, hxm, hmC⟩ := hB {x} Cᶜ isCompact_singleton hC.isClosed.isOpen_compl
    (singleton_subset_iff.2 hxC)
  have hV : V m = (K m)ᶜ := by simp [V, subset_compl_iff_disjoint_right.1 hmC]
  have hxV := hDV m (mem_iInter.1 hx m)
  rw [hV] at hxV
  exact hxV (interior_subset (hxm rfl))

/-- Under a law with the miss probabilities of `exists_law_missEvent`, the reconstructed closed set
misses a compact set `C` with probability `1 - T(C)`. -/
private theorem measure_closedOfMissed_inter_eq_empty [T2Space E] {T : Set E → ℝ}
    (husc : ∀ C : ℕ → Set E, (∀ n, IsCompact (C n)) → Antitone C →
      Tendsto (fun n ↦ T (C n)) atTop (𝓝 (T (⋂ n, C n))))
    {K : ℕ → Set E} (hK : ∀ i, IsCompact (K i))
    (hB : ∀ C W, IsCompact C → IsOpen W → C ⊆ W → ∃ n, C ⊆ interior (K n) ∧ K n ⊆ W)
    {P : Measure (ℕ → Bool)}
    (hP : ∀ A : Finset ℕ, P (missEvent A) = ENNReal.ofReal (1 - T (⋃ i ∈ A, K i)))
    {C : Set E} (hC : IsCompact C) :
    P {b | (closedOfMissed K b : Set E) ∩ C = ∅} = ENNReal.ofReal (1 - T C) := by
  obtain ⟨D, hD, hCD, hDC⟩ := exists_antitone_tests hK hB hC
  let A (n : ℕ) : Set (ℕ → Bool) := missEvent {D n}
  have himp := ae_missEvent_imp hP
  -- Up to a null set, missing `C` is missing one of the tests `K (D n)`.
  have hmiss : {b | (closedOfMissed K b : Set E) ∩ C = ∅} =ᵐ[P] ⋃ n, A n := by
    filter_upwards [himp] with b hb
    simp only [closedOfMissed_inter_eq_empty_iff K b hC, mem_iUnion,
      A, missEvent_singleton]
    refine ⟨fun ⟨J, hJ, hCJ⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨{D n}, (missEvent_singleton _ _).2 hn, by
      simpa using hCD n⟩⟩
    have hnhds : (⋃ j ∈ J, interior (K j)) ∈ 𝓝ˢ (⋂ n, K (D n)) :=
      hDC ▸ (isOpen_biUnion fun _ _ ↦ isOpen_interior).mem_nhdsSet.2 hCJ
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hD.directed_ge (fun n ↦ hK (D n))
      (fun n ↦ (hK (D n)).isClosed) hnhds
    exact ⟨n, hb _ J (hn.trans (iUnion₂_mono fun _ _ ↦ interior_subset)) hJ⟩
  -- Up to null sets, the events `A n` increase.
  have hacc (n : ℕ) : P (accumulate A n) = P (A n) := by
    refine measure_congr ?_
    filter_upwards [himp] with b hb
    simp only [mem_accumulate, A, missEvent_singleton]
    exact ⟨fun ⟨m, hmn, hm⟩ ↦ hb _ {D m} (by simpa using hD hmn)
      ((missEvent_singleton _ _).2 hm), fun h ↦ ⟨n, le_rfl, h⟩⟩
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
  obtain ⟨𝒦, h𝒦c, h𝒦, hbetween⟩ := exists_countable_compact_interior_between E
  obtain ⟨K, rfl⟩ := h𝒦c.exists_eq_range (by
    obtain ⟨K, hK, -⟩ := hbetween ∅ ∅ isCompact_empty isOpen_empty subset_rfl
    exact ⟨K, hK⟩)
  have hK (i : ℕ) : IsCompact (K i) := h𝒦 _ (mem_range_self i)
  have hB (C W : Set E) (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W) :
      ∃ n, C ⊆ interior (K n) ∧ K n ⊆ W := by
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := hbetween C W hC hW hCW
    exact ⟨n, h⟩
  obtain ⟨P, hP1, hP⟩ := exists_law_missEvent hT0 halt hK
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
