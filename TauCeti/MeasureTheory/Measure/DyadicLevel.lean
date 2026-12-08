/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Dyadic levels and their refinement on divisible spaces

A σ-algebra `a` is a *dyadic level* of a measure `μ` (`TauCeti.DyadicLevel μ a`) when, for some
`k`, the space is partitioned into `2 ^ k` sets of `a`, each of measure `2⁻ᵏ`, and every set of
`a` agrees `μ`-almost everywhere with a union of these cells. The levels of the dyadic filtration
of the unit interval at the times `2 ^ k` are the model example. A dyadic level forces `μ` to be
a probability measure.

On a *divisible* measure space, where every measurable set `A` contains measurable sets of every
measure between `0` and `μ A`, a dyadic level can be refined to a finer dyadic level that
approximates any given finite-valued measurable function in `Lᵖ`, `p < ∞`. The refinement
splits each cell of the given level into `2 ^ r` cells of equal mass, filling as many of them as
possible inside a prescribed set. This is the basic step in approximating finite martingales on
an atomless space by martingales on dyadic filtrations, and hence by Paley–Walsh martingales,
which reduces inequalities for general martingales to finite binary models.

The statements are relative to a sub-σ-algebra `b` of the ambient one: divisibility is assumed
for the sets of `b`, and the refined level lies inside `b`. Taking `b` to be a level of a
filtration keeps the refinement inside that level.

## Main definitions

* `TauCeti.DyadicLevel μ a`: `a` is generated, up to `μ`-null sets, by a partition into `2 ^ k`
  cells of measure `2⁻ᵏ`.

## Main results

* `TauCeti.DyadicLevel.of_fintype`: a dyadic level may be witnessed by cells indexed by any finite
  type with `2 ^ k` elements.
* `TauCeti.DyadicLevel.isProbabilityMeasure`: a dyadic level of `μ` contained in the ambient
  σ-algebra forces `μ` to be a probability measure.
* `TauCeti.dyadicLevel_bot`: the trivial σ-algebra is a dyadic level of a probability measure.
* `TauCeti.exists_fin_partition_measure_eq`: on a divisible measure, a set of measure `(N + 1) δ`
  splits into `N + 1` cells of measure `δ`, some of which fill a prescribed subset up to
  measure `δ`.
* `TauCeti.DyadicLevel.exists_refinement_measure_biUnion_diff_lt`: a dyadic level refines to a
  dyadic level in which finitely many given sets are approximated from inside.
* `TauCeti.DyadicLevel.exists_refinement_eLpNorm_sub_lt`: a dyadic level refines to a dyadic
  level that carries a finite-valued approximation of a given finite-valued function in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.6.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {a b : MeasurableSpace Ω}

/-- A σ-algebra `a` is a **dyadic level** of `μ` if, for some `k`, the space is partitioned into
`2 ^ k` sets of `a`, each of `μ`-measure `2⁻ᵏ`, and every set of `a` agrees `μ`-almost everywhere
with a union of these cells. -/
def DyadicLevel (μ : Measure Ω) (a : MeasurableSpace Ω) : Prop :=
  ∃ (k : ℕ) (D : Fin (2 ^ k) → Set Ω), (∀ i, MeasurableSet[a] (D i) ∧ μ (D i) = 2⁻¹ ^ k) ∧
    Pairwise (Disjoint on D) ∧ ⋃ i, D i = univ ∧
    ∀ A, MeasurableSet[a] A → ∃ I : Set (Fin (2 ^ k)), A =ᵐ[μ] ⋃ i ∈ I, D i

/-- Unfolding `TauCeti.DyadicLevel`: the cells, their measures, and the description of the sets of
`a` as unions of cells up to null sets. -/
theorem dyadicLevel_def : DyadicLevel μ a ↔
    ∃ (k : ℕ) (D : Fin (2 ^ k) → Set Ω), (∀ i, MeasurableSet[a] (D i) ∧ μ (D i) = 2⁻¹ ^ k) ∧
      Pairwise (Disjoint on D) ∧ ⋃ i, D i = univ ∧
      ∀ A, MeasurableSet[a] A → ∃ I : Set (Fin (2 ^ k)), A =ᵐ[μ] ⋃ i ∈ I, D i :=
  Iff.rfl

/-- A dyadic level may be witnessed by cells indexed by any finite type with `2 ^ k` elements. -/
theorem DyadicLevel.of_fintype {ι : Type*} [Fintype ι] {k : ℕ} (hcard : Fintype.card ι = 2 ^ k)
    {D : ι → Set Ω} (hD : ∀ i, MeasurableSet[a] (D i) ∧ μ (D i) = 2⁻¹ ^ k)
    (hdisj : Pairwise (Disjoint on D)) (hcover : ⋃ i, D i = univ)
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) :
    DyadicLevel μ a := by
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨k, D ∘ e, fun i => hD (e i), hdisj.comp_of_injective e.injective,
    by rw [← hcover]; exact e.surjective.iUnion_comp D, fun A hA => ?_⟩
  obtain ⟨I, hI⟩ := hae A hA
  have hIe : ⋃ i ∈ e ⁻¹' I, (D ∘ e) i = ⋃ i ∈ I, D i := by
    ext x
    simp only [mem_iUnion, mem_preimage, Function.comp_apply, exists_prop]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨e i, hi, hx⟩,
      fun ⟨j, hj, hx⟩ => ⟨e.symm j, by simpa using hj, by simpa using hx⟩⟩
  exact ⟨e ⁻¹' I, hIe ▸ hI⟩

/-- A dyadic level of `μ` inside the ambient σ-algebra forces `μ` to be a probability measure. -/
theorem DyadicLevel.isProbabilityMeasure (ha : a ≤ m) (h : DyadicLevel μ a) :
    IsProbabilityMeasure μ := by
  obtain ⟨k, D, hD, hdisj, hcover, -⟩ := h
  refine ⟨?_⟩
  rw [← hcover, measure_iUnion hdisj fun i => ha _ (hD i).1, tsum_fintype]
  simp only [fun i => (hD i).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

/-- The trivial σ-algebra is a dyadic level of a probability measure, with the single cell
`univ`. -/
theorem dyadicLevel_bot [IsProbabilityMeasure μ] : DyadicLevel μ ⊥ := by
  have hU : ⋃ _ : Fin (2 ^ 0), (univ : Set Ω) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨0, by norm_num⟩, trivial⟩
  refine ⟨0, fun _ => univ, fun _ => ⟨MeasurableSet.univ, by simp⟩,
    fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim, hU, fun A hA => ?_⟩
  rcases MeasurableSpace.measurableSet_bot_iff.1 hA with rfl | rfl
  · exact ⟨∅, by simp⟩
  · exact ⟨univ, by rw [biUnion_univ, hU]⟩

/-- Prepending a cell `B ⊆ D` to a partition of `D \ B` gives a partition of `D`. -/
private theorem fin_cons_partition {N : ℕ} {D B : Set Ω} (hBD : B ⊆ D)
    {Q : Fin (N + 1) → Set Ω} (hQ : Pairwise (Disjoint on Q)) (hQD : ⋃ j, Q j = D \ B) :
    Pairwise (Disjoint on (Fin.cons B Q : Fin (N + 2) → Set Ω)) ∧
      ⋃ j, (Fin.cons B Q : Fin (N + 2) → Set Ω) j = D := by
  have hQB : ∀ j, Disjoint B (Q j) := fun j =>
    disjoint_sdiff_right.mono_right (hQD ▸ subset_iUnion Q j)
  refine ⟨fun i j hij => ?_, ?_⟩
  · induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [onFun, Fin.cons_zero, Fin.cons_succ]
    · exact (hij rfl).elim
    · exact hQB _
    · exact (hQB _).symm
    · exact hQ fun h => hij (h ▸ rfl)
  · rw [iUnion_cons, hQD, union_sdiff_cancel hBD]

/-- **Equal-mass partitions on a divisible measure.** Suppose that every set of a sub-σ-algebra
`b` contains sets of `b` of every smaller measure. Then a set `D ∈ b` of measure `(N + 1) δ`, with
`δ < ∞`, is the disjoint union of `N + 1` sets of `b` of measure `δ`, some of which lie in a
prescribed subset `U ∈ b` of `D` and cover all of `U` except a set of measure at most `δ`. -/
theorem exists_fin_partition_measure_eq (hb : b ≤ m)
    (hdiv : ∀ A, MeasurableSet[b] A → ∀ t ≤ μ A, ∃ B ⊆ A, MeasurableSet[b] B ∧ μ B = t)
    {δ : ℝ≥0∞} (hδ : δ ≠ ∞) (N : ℕ) {D U : Set Ω} (hD : MeasurableSet[b] D)
    (hU : MeasurableSet[b] U) (hUD : U ⊆ D) (hDμ : μ D = (N + 1) * δ) :
    ∃ (Q : Fin (N + 1) → Set Ω) (J : Set (Fin (N + 1))),
      (∀ j, MeasurableSet[b] (Q j) ∧ μ (Q j) = δ) ∧ Pairwise (Disjoint on Q) ∧
        ⋃ j, Q j = D ∧ ⋃ j ∈ J, Q j ⊆ U ∧ μ (U \ ⋃ j ∈ J, Q j) ≤ δ := by
  induction N generalizing D U with
  | zero =>
    refine ⟨fun _ => D, ∅, fun _ => ⟨hD, by simpa using hDμ⟩,
      fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim, iUnion_const D, by simp, ?_⟩
    simpa [hDμ] using measure_mono (μ := μ) hUD
  | succ N ih =>
    -- Removing a cell of measure `δ` from `D` leaves a set of measure `(N + 1) δ`.
    have hsub : ∀ {B}, B ⊆ D → MeasurableSet[b] B → μ B = δ → μ (D \ B) = (N + 1) * δ :=
      fun hBD hB hBμ => by
        rw [measure_sdiff hBD (hb _ hB).nullMeasurableSet (hBμ ▸ hδ), hDμ, hBμ]
        exact ENNReal.sub_eq_of_eq_add hδ (by push_cast; ring)
    by_cases hδU : δ ≤ μ U
    · -- The first cell lies in `U`.
      obtain ⟨B, hBU, hB, hBμ⟩ := hdiv U hU δ hδU
      obtain ⟨Q, J, hQ, hQd, hQD, hJU, hJμ⟩ := ih (hD.diff hB) (hU.diff hB)
        (sdiff_subset_sdiff_left hUD) (hsub (hBU.trans hUD) hB hBμ)
      obtain ⟨hd, hu⟩ := fin_cons_partition (hBU.trans hUD) hQd hQD
      have hJ : ⋃ j ∈ insert 0 (Fin.succ '' J), (Fin.cons B Q : Fin (N + 2) → Set Ω) j =
          B ∪ ⋃ j ∈ J, Q j := by
        rw [biUnion_insert, biUnion_image]
        simp only [Fin.cons_zero, Fin.cons_succ]
      refine ⟨Fin.cons B Q, insert 0 (Fin.succ '' J), fun j => ?_, hd, hu, ?_, ?_⟩
      · induction j using Fin.cases
        · exact ⟨hB, hBμ⟩
        · exact hQ _
      · rw [hJ]
        exact union_subset hBU (hJU.trans sdiff_subset)
      · rwa [hJ, ← sdiff_sdiff]
    · -- The first cell lies in `D \ U`, which has measure at least `δ`.
      have hδDU : δ ≤ μ (D \ U) := by
        refine le_trans (ENNReal.le_sub_of_add_le_left (ne_top_of_lt (not_le.1 hδU)) ?_)
          (le_measure_sdiff (μ := μ))
        calc μ U + δ ≤ δ + δ := by gcongr; exact (not_le.1 hδU).le
          _ = 2 * δ := (two_mul δ).symm
          _ ≤ μ D := by
            rw [hDμ, ← one_add_one_eq_two]; gcongr; push_cast; exact le_add_self
      obtain ⟨B, hBDU, hB, hBμ⟩ := hdiv (D \ U) (hD.diff hU) δ hδDU
      have hBD : B ⊆ D := hBDU.trans sdiff_subset
      have hUB : U ⊆ D \ B := fun x hx => ⟨hUD hx, fun hxB => (hBDU hxB).2 hx⟩
      obtain ⟨Q, J, hQ, hQd, hQD, hJU, hJμ⟩ := ih (hD.diff hB) hU hUB (hsub hBD hB hBμ)
      obtain ⟨hd, hu⟩ := fin_cons_partition hBD hQd hQD
      have hJ : ⋃ j ∈ Fin.succ '' J, (Fin.cons B Q : Fin (N + 2) → Set Ω) j = ⋃ j ∈ J, Q j := by
        rw [biUnion_image]
        simp only [Fin.cons_succ]
      refine ⟨Fin.cons B Q, Fin.succ '' J, fun j => ?_, hd, hu, hJ ▸ hJU, hJ ▸ hJμ⟩
      induction j using Fin.cases
      · exact ⟨hB, hBμ⟩
      · exact hQ _

/-- For a partition `P` of the space, the complement of a union of cells is the union of the
remaining cells. -/
private theorem compl_biUnion_of_partition {ι : Type*} {P : ι → Set Ω}
    (hP : Pairwise (Disjoint on P)) (hcover : ⋃ i, P i = univ) (I : Set ι) :
    (⋃ i ∈ I, P i)ᶜ = ⋃ i ∈ Iᶜ, P i := by
  ext x
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, P i)
  simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
  refine ⟨fun h => ⟨j, fun hjI => h j hjI hj, hj⟩, ?_⟩
  rintro ⟨i, hiI, hi⟩ k hkI hk
  rcases eq_or_ne i k with rfl | hik
  · exact hiI hkI
  · exact disjoint_left.1 (hP hik) hi hk

/-- The sets of `b` that agree `μ`-almost everywhere with a union of cells of a partition `P`. -/
@[instance_reducible]
private def cellAlgebra (b : MeasurableSpace Ω) (μ : Measure[m] Ω) {ι : Type*} (P : ι → Set Ω)
    (hP : Pairwise (Disjoint on P)) (hcover : ⋃ i, P i = univ) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[b] s ∧ ∃ I : Set ι, s =ᵐ[μ] ⋃ i ∈ I, P i
  measurableSet_empty := ⟨MeasurableSet.empty, ∅, by simp⟩
  measurableSet_compl s hs := by
    obtain ⟨hs, I, hI⟩ := hs
    exact ⟨hs.compl, Iᶜ, compl_biUnion_of_partition hP hcover I ▸ hI.compl⟩
  measurableSet_iUnion f hf := by
    choose hf I hI using hf
    refine ⟨MeasurableSet.iUnion hf, ⋃ n, I n, ?_⟩
    rw [biUnion_iUnion]
    exact EventuallyEqSet.countable_iUnion hI

/-- Partitions `Q i` of the cells `D i` of a partition combine into a partition indexed by
pairs. -/
private theorem pairwise_disjoint_prod {κ ι : Type*} {D : κ → Set Ω} {Q : κ → ι → Set Ω}
    (hD : Pairwise (Disjoint on D)) (hQ : ∀ i, Pairwise (Disjoint on Q i))
    (hQD : ∀ i, ⋃ j, Q i j = D i) : Pairwise (Disjoint on fun x : κ × ι => Q x.1 x.2) := by
  have hsub : ∀ i j, Q i j ⊆ D i := fun i j => hQD i ▸ subset_iUnion (Q i) j
  rintro ⟨i, j⟩ ⟨i', j'⟩ hne
  rcases eq_or_ne i i' with rfl | hii'
  · exact hQ i fun hjj' => hne (Prod.ext rfl hjj')
  · exact (hD hii').mono (hsub i j) (hsub i' j')

/-- If the cells `D i` cover the space, the part of `L` outside the chosen sets `Q i j`, `j ∈ J i`,
is controlled cell by cell. -/
private theorem measure_diff_biUnion_le_sum {κ ι : Type*} [Fintype κ] {D : κ → Set Ω}
    (hD : ⋃ i, D i = univ) (Q : κ → ι → Set Ω) (J : κ → Set ι) (L : Set Ω) :
    μ (L \ ⋃ x ∈ {x : κ × ι | x.2 ∈ J x.1}, Q x.1 x.2) ≤
      ∑ i, μ ((L ∩ D i) \ ⋃ j ∈ J i, Q i j) := by
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
  obtain ⟨hωL, hωS⟩ := hω
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hD.symm ▸ mem_univ ω : ω ∈ ⋃ i, D i)
  refine mem_iUnion.2 ⟨i, ⟨hωL, hi⟩, fun hω => hωS ?_⟩
  obtain ⟨j, hj, hωj⟩ := mem_iUnion₂.1 hω
  exact mem_iUnion₂.2 ⟨(i, j), hj, hωj⟩

/-- **Refining a dyadic level towards a set.** Suppose that every set of a sub-σ-algebra `b`
contains sets of `b` of every smaller measure. Then a dyadic level `a ≤ b` of `μ` refines to a
dyadic level `H ≤ b` that contains, for a given set `L ∈ b`, a subset `G ⊆ L` with
`μ (L \ G) < η`. -/
theorem DyadicLevel.exists_refinement_measure_diff_lt (hb : b ≤ m)
    (hdiv : ∀ A, MeasurableSet[b] A → ∀ t ≤ μ A, ∃ B ⊆ A, MeasurableSet[b] B ∧ μ B = t)
    (hab : a ≤ b) (hdy : DyadicLevel μ a) {L : Set Ω} (hL : MeasurableSet[b] L) {η : ℝ≥0∞}
    (hη : η ≠ 0) :
    ∃ H : MeasurableSpace Ω, a ≤ H ∧ H ≤ b ∧ DyadicLevel μ H ∧
      ∃ G, MeasurableSet[H] G ∧ G ⊆ L ∧ μ (L \ G) < η := by
  obtain ⟨k, D, hD, hDdisj, hDcover, hDae⟩ := hdy
  obtain ⟨r, hr⟩ := ENNReal.exists_inv_two_pow_lt hη
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 ^ r = N + 1 :=
    ⟨2 ^ r - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have h2 : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := fun n => by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  -- Each cell of `a` splits into `2 ^ r = N + 1` cells of measure `2⁻¹ ^ (k + r)`.
  have hDμ : ∀ i, μ (D i) = (N + 1) * 2⁻¹ ^ (k + r) := fun i => by
    have hN' : ((N : ℝ≥0∞) + 1) = 2 ^ r := by exact_mod_cast hN.symm
    rw [(hD i).2, hN', pow_add, mul_left_comm, h2, mul_one]
  choose Q J hQ hQdisj hQcover hJL hJμ using fun i =>
    exists_fin_partition_measure_eq hb hdiv (ENNReal.pow_ne_top (by simp)) N
      (hab _ (hD i).1) (hL.inter (hab _ (hD i).1)) inter_subset_right (hDμ i)
  let P : Fin (2 ^ k) × Fin (N + 1) → Set Ω := fun x => Q x.1 x.2
  have hPdisj : Pairwise (Disjoint on P) := pairwise_disjoint_prod hDdisj hQdisj hQcover
  have hPcover : ⋃ x, P x = univ := by
    rw [← hDcover, iUnion_prod']
    exact iUnion_congr hQcover
  let H := cellAlgebra b μ P hPdisj hPcover
  -- The approximating set collects the cells chosen inside `L`.
  let S : Set (Fin (2 ^ k) × Fin (N + 1)) := {x | x.2 ∈ J x.1}
  refine ⟨H, fun A hA => ?_, fun A hA => hA.1, ?_, ⋃ x ∈ S, P x,
    ⟨MeasurableSet.biUnion (to_countable S) fun x _ => (hQ x.1 x.2).1, S,
      Eventually.of_forall fun _ => Iff.rfl⟩,
    iUnion₂_subset fun x hx => ((subset_biUnion_of_mem (u := Q x.1) hx).trans
      (hJL x.1)).trans inter_subset_left, ?_⟩
  · -- `a ≤ H`: each cell of `a` is the union of the cells of `H` it contains.
    obtain ⟨I, hI⟩ := hDae A hA
    have hIP : ⋃ i ∈ I, D i = ⋃ x ∈ Prod.fst ⁻¹' I, P x := by
      ext ω
      simp only [← hQcover, mem_iUnion, mem_preimage, exists_prop, Prod.exists, P]
      exact ⟨fun ⟨i, hi, j, hj⟩ => ⟨i, j, hi, hj⟩, fun ⟨i, j, hi, hj⟩ => ⟨i, hi, j, hj⟩⟩
    exact ⟨hab _ hA, Prod.fst ⁻¹' I, hIP ▸ hI⟩
  · refine DyadicLevel.of_fintype (k := k + r) (by simp [pow_add, hN])
      (fun x => ⟨⟨(hQ x.1 x.2).1, {x}, by simp [P]⟩, (hQ x.1 x.2).2⟩) hPdisj hPcover
      fun A hA => hA.2
  · -- The part of `L` that is missed lies in the leftovers of the cells of `a`.
    calc μ (L \ ⋃ x ∈ S, P x) ≤ ∑ i, μ ((L ∩ D i) \ ⋃ j ∈ J i, Q i j) :=
          measure_diff_biUnion_le_sum hDcover Q J L
      _ ≤ ∑ _i : Fin (2 ^ k), (2⁻¹ : ℝ≥0∞) ^ (k + r) := Finset.sum_le_sum fun i _ => hJμ i
      _ = 2⁻¹ ^ r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc, h2, one_mul]
      _ < η := hr

/-- **Refining a dyadic level towards finitely many sets.** Suppose that every set of a
sub-σ-algebra `b` contains sets of `b` of every smaller measure. Then a dyadic level `a ≤ b` of
`μ` refines to a dyadic level `H ≤ b` that contains, for each of finitely many sets `L i ∈ b`, a
subset `G i ⊆ L i`, such that the parts `L i \ G i` together have measure less than `η`. -/
theorem DyadicLevel.exists_refinement_measure_biUnion_diff_lt (hb : b ≤ m)
    (hdiv : ∀ A, MeasurableSet[b] A → ∀ t ≤ μ A, ∃ B ⊆ A, MeasurableSet[b] B ∧ μ B = t)
    (hab : a ≤ b) (hdy : DyadicLevel μ a) {ι : Type*} (s : Finset ι) {L : ι → Set Ω}
    (hL : ∀ i ∈ s, MeasurableSet[b] (L i)) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ H : MeasurableSpace Ω, a ≤ H ∧ H ≤ b ∧ DyadicLevel μ H ∧ ∃ G : ι → Set Ω,
      (∀ i ∈ s, MeasurableSet[H] (G i) ∧ G i ⊆ L i) ∧ μ (⋃ i ∈ s, L i \ G i) < η := by
  classical
  induction s using Finset.induction_on generalizing a η with
  | empty => exact ⟨a, le_rfl, hab, hdy, fun _ => ∅, by simp, by simpa using pos_iff_ne_zero.2 hη⟩
  | insert i s hi ih =>
    have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη).ne'
    obtain ⟨H₁, haH₁, hH₁b, hH₁, G, hG, hGμ⟩ :=
      ih hab hdy (fun j hj => hL j (Finset.mem_insert_of_mem hj)) hη2
    obtain ⟨H₂, hH₁H₂, hH₂b, hH₂, Gi, hGi, hGiL, hGiμ⟩ :=
      hH₁.exists_refinement_measure_diff_lt hb hdiv hH₁b (hL i (Finset.mem_insert_self i s)) hη2
    have hne : ∀ j ∈ s, j ≠ i := fun j hj hji => hi (hji ▸ hj)
    refine ⟨H₂, haH₁.trans hH₁H₂, hH₂b, hH₂, fun j => if j = i then Gi else G j, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simpa using ⟨hGi, hGiL⟩
      · simpa [hne j hj] using ⟨hH₁H₂ _ (hG j hj).1, (hG j hj).2⟩
    · rw [Finset.set_biUnion_insert]
      simp only [↓reduceIte]
      have hU : ⋃ j ∈ s, L j \ (if j = i then Gi else G j) = ⋃ j ∈ s, L j \ G j :=
        iUnion₂_congr fun j hj => by simp [hne j hj]
      rw [hU]
      calc μ ((L i \ Gi) ∪ ⋃ j ∈ s, L j \ G j)
            ≤ μ (L i \ Gi) + μ (⋃ j ∈ s, L j \ G j) := measure_union_le _ _
        _ < η / 2 + η / 2 := ENNReal.add_lt_add hGiμ hGμ
        _ = η := ENNReal.add_halves η

/-- Replacing the level sets `f ⁻¹' {v}` of a finite-valued function by subsets `G v` changes it
only on the union of the differences, and there by at most the sum of the norms of its values. -/
private theorem norm_sub_sum_indicator_le {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    {V : Finset E} (hV : ∀ ω, f ω ∈ V) {G : E → Set Ω} (hG : ∀ v ∈ V, G v ⊆ f ⁻¹' {v}) (ω : Ω) :
    ‖f ω - ∑ v ∈ V, (G v).indicator (fun _ => v) ω‖ ≤
      (⋃ v ∈ V, f ⁻¹' {v} \ G v).indicator (fun _ => ∑ v ∈ V, ‖v‖) ω := by
  classical
  have hf : ∑ v ∈ V, (f ⁻¹' {v}).indicator (fun _ => v) ω = f ω :=
    Finset.sum_indicator_apply_of_mem (pairwiseDisjoint_fiber f _) (hV ω) rfl _
  rw [← hf, ← Finset.sum_sub_distrib]
  by_cases hω : ω ∈ ⋃ v ∈ V, f ⁻¹' {v} \ G v
  · rw [indicator_of_mem hω]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    simp only [indicator_apply]
    split_ifs <;> simp
  · rw [indicator_of_notMem hω, Finset.sum_eq_zero fun v hv => ?_, norm_zero]
    have hGv : ω ∈ f ⁻¹' {v} ↔ ω ∈ G v := ⟨fun h => by_contra fun h' =>
      hω (mem_iUnion₂.2 ⟨v, hv, h, h'⟩), fun h => hG v hv h⟩
    simp only [indicator_apply, hGv, sub_self]

/-- **Simple approximation on a refined dyadic level.** Suppose that every set of a sub-σ-algebra
`b` contains sets of `b` of every smaller measure. Then a dyadic level `a ≤ b` of `μ` refines to
a dyadic level `H ≤ b` carrying, for a given finite-valued `b`-strongly measurable `f`, a
finite-valued `H`-strongly measurable `g` with `‖f - g‖_p < ε`, for any finite exponent `p`. -/
theorem DyadicLevel.exists_refinement_eLpNorm_sub_lt {E : Type*} [NormedAddCommGroup E]
    (hb : b ≤ m)
    (hdiv : ∀ A, MeasurableSet[b] A → ∀ t ≤ μ A, ∃ B ⊆ A, MeasurableSet[b] B ∧ μ B = t)
    (hab : a ≤ b) (hdy : DyadicLevel μ a) {f : Ω → E} (hf : StronglyMeasurable[b] f)
    (hfr : (range f).Finite) {p : ℝ≥0∞} (hp : p ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ H : MeasurableSpace Ω, a ≤ H ∧ H ≤ b ∧ DyadicLevel μ H ∧ ∃ g : Ω → E,
      StronglyMeasurable[H] g ∧ (range g).Finite ∧ eLpNorm (f - g) p μ < ε := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨a, le_rfl, hab, hdy, 0, stronglyMeasurable_zero,
      (finite_singleton 0).subset (range_const_subset), by
        rw [eLpNorm_exponent_zero (by simpa using (hf.mono hb).aestronglyMeasurable)]; exact hε⟩
  set V := hfr.toFinset
  have hV : ∀ ω, f ω ∈ V := fun ω => hfr.mem_toFinset.2 (mem_range_self ω)
  set C : ℝ := ∑ v ∈ V, ‖v‖
  -- Choose `η` so small that a set of measure `< η` costs less than `ε` at height `C`.
  have hpos : 0 < 1 / p.toReal := one_div_pos.2 (ENNReal.toReal_pos hp0 hp)
  have hT : Tendsto (fun x : ℝ≥0∞ => ‖C‖ₑ * x ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
    have h0 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos hpos] at h0
    have h := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) h0 (Or.inr eNorm_ne_top)
    rwa [mul_zero] at h
  obtain ⟨η, hη0, hη⟩ := ENNReal.nhds_zero_basis.eventually_iff.1 (hT.eventually (gt_mem_nhds hε))
  have hL : ∀ v ∈ V, MeasurableSet[b] (f ⁻¹' {v}) := fun v _ =>
    hf.measurableSet_eq_fun stronglyMeasurable_const
  obtain ⟨H, haH, hHb, hH, G, hG, hGμ⟩ :=
    hdy.exists_refinement_measure_biUnion_diff_lt hb hdiv hab V hL hη0.ne'
  set U := ⋃ v ∈ V, f ⁻¹' {v} \ G v
  have hU : MeasurableSet[m] U := MeasurableSet.biUnion V.countable_toSet fun v hv =>
    hb _ ((hL v hv).diff (hHb _ (hG v hv).1))
  have hg : StronglyMeasurable[H] fun ω => ∑ v ∈ V, (G v).indicator (fun _ => v) ω :=
    Finset.stronglyMeasurable_fun_sum V fun v hv => stronglyMeasurable_const.indicator (hG v hv).1
  refine ⟨H, haH, hHb, hH, fun ω => ∑ v ∈ V, (G v).indicator (fun _ => v) ω, hg,
    ((V.powerset.image fun T => ∑ v ∈ T, v).finite_toSet).subset ?_, ?_⟩
  · -- The value at `ω` is the sum of the `v` with `ω ∈ G v`.
    rintro _ ⟨ω, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨V.filter (ω ∈ G ·), Finset.mem_powerset.2
      (Finset.filter_subset _ _), ?_⟩)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by rw [indicator_apply]
  · -- Off `U` the approximant equals `f`; on `U` the error is at most `C`.
    calc eLpNorm (f - fun ω => ∑ v ∈ V, (G v).indicator (fun _ => v) ω) p μ
          ≤ eLpNorm (U.indicator fun _ => C) p μ := eLpNorm_mono_real
            ((hf.mono hb).aestronglyMeasurable.sub (hg.mono (hHb.trans hb)).aestronglyMeasurable)
            (norm_sub_sum_indicator_le hV fun v hv => (hG v hv).2)
      _ = ‖C‖ₑ * μ U ^ (1 / p.toReal) :=
          eLpNorm_indicator_const hU.nullMeasurableSet hp0 hp
      _ < ε := hη hGμ

end TauCeti
