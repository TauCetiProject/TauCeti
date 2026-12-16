/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Measure.Partition
import TauCeti.Order.Disjoint

/-!
# Dyadic levels and their refinement on divisible spaces

A σ-algebra `a` is a *dyadic level* of a measure `μ` (`TauCeti.DyadicLevel μ a`) when, for some
`k`, the space is partitioned into `2 ^ k` sets of `a`, each of measure `2⁻ᵏ`, and every set of
`a` agrees `μ`-almost everywhere with a union of these cells. The levels of the dyadic filtration
of the unit interval at the times `2 ^ k` are the model example. A dyadic level contained in the
ambient σ-algebra forces `μ` to be a probability measure.

On a *divisible* measure space, where every measurable set `A` contains measurable sets of every
measure between `0` and `μ A`, a dyadic level can be refined to a finer dyadic level that
approximates finitely many given sets from inside. The refinement splits each cell of the given
level into `2 ^ r` cells of equal mass and selects some of them inside each prescribed set, so
that in each original cell the uncovered part of that set has measure at most one new cell's
mass. This is the basic step in approximating finite martingales on an atomless space by
martingales on dyadic filtrations, and hence by Paley–Walsh martingales, which reduces
inequalities for general martingales to finite binary models; the `Lᵖ` approximation of
finite-valued functions built on it is in
`TauCeti.MeasureTheory.Function.LpSeminorm.DyadicApproximation`.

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
* `TauCeti.DyadicLevel.exists_finset_univ_ae_subset`: up to null sets, a countable cover by sets
  of a dyadic level has a finite subcover.
* `TauCeti.dyadicLevel_bot`: the trivial σ-algebra is a dyadic level of a probability measure.
* `TauCeti.DyadicLevel.exists_refinement_measure_biUnion_diff_lt`: a dyadic level refines to a
  dyadic level in which finitely many given sets are approximated from inside.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.6.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal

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
theorem dyadicLevel_iff : DyadicLevel μ a ↔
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

/-- `2 ^ n` cells of mass `2⁻¹ ^ n` have total mass `1`. -/
private theorem two_pow_mul_inv_two_pow (n : ℕ) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

/-- A constant summed over the `2 ^ k` cells of a dyadic level. -/
private theorem sum_fin_two_pow_const (k : ℕ) (c : ℝ≥0∞) : ∑ _i : Fin (2 ^ k), c = 2 ^ k * c := by
  simp [nsmul_eq_mul]

/-- A dyadic level of `μ` inside the ambient σ-algebra forces `μ` to be a probability measure. -/
theorem DyadicLevel.isProbabilityMeasure (ha : a ≤ m) (h : DyadicLevel μ a) :
    IsProbabilityMeasure μ := by
  obtain ⟨k, D, hD, hdisj, hcover, -⟩ := h
  refine ⟨?_⟩
  rw [← hcover, measure_iUnion hdisj fun i => ha _ (hD i).1, tsum_fintype]
  simp only [fun i => (hD i).2]
  rw [sum_fin_two_pow_const, two_pow_mul_inv_two_pow]

/-- Up to a null set, a countable almost-everywhere cover of the space by sets of a dyadic level
has a finite subcover: each cell has positive mass, so it lies almost everywhere in one set of the
cover. -/
theorem DyadicLevel.exists_finset_univ_ae_subset {ι : Type*} [Countable ι] (h : DyadicLevel μ a)
    {A : ι → Set Ω} (hA : ∀ l, MeasurableSet[a] (A l)) (hAU : univ ≤ᵐ[μ] ⋃ l, A l) :
    ∃ s : Finset ι, univ ≤ᵐ[μ] ⋃ l ∈ s, A l := by
  classical
  obtain ⟨k, D, hD, hdisj, hcover, hae⟩ := dyadicLevel_iff.1 h
  have hcell (i : Fin (2 ^ k)) : ∃ l, D i ≤ᵐ[μ] A l := by
    obtain ⟨l, hl⟩ : ∃ l, μ (A l ∩ D i) ≠ 0 := by
      by_contra! h
      have hDi : D i ≤ᵐ[μ] ⋃ l, A l ∩ D i := by
        filter_upwards [hAU] with ω hω hωD
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hω (mem_univ ω))
        exact mem_iUnion.2 ⟨l, hl, hωD⟩
      have h0 : μ (D i) = 0 := measure_mono_null_ae hDi (measure_iUnion_null h)
      simp [(hD i).2] at h0
    obtain ⟨I, hI⟩ := hae (A l) (hA l)
    have hiI : i ∈ I := by
      by_contra hiI
      refine hl (measure_congr (hI.inter .rfl) |>.trans ?_)
      rw [iUnion₂_inter, measure_biUnion_null_iff (to_countable I)]
      intro i' hi'
      rw [(hdisj (ne_of_mem_of_not_mem hi' hiI)).inter_eq, measure_empty]
    exact ⟨l, (subset_biUnion_of_mem (u := D) hiI).eventuallySubset.trans hI.superset⟩
  choose l hl using hcell
  refine ⟨Finset.univ.image l, ?_⟩
  filter_upwards [ae_all_iff.2 hl] with ω hω _
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ ω)
  exact mem_iUnion₂.2 ⟨l i, Finset.mem_image_of_mem l (Finset.mem_univ i), hω i hi⟩

/-- The trivial σ-algebra is a dyadic level of a probability measure, with the single cell
`univ`. -/
@[simp]
theorem dyadicLevel_bot [IsProbabilityMeasure μ] : DyadicLevel μ ⊥ := by
  refine DyadicLevel.of_fintype (ι := Unit) (k := 0) rfl (D := fun _ => univ)
    (fun _ => ⟨MeasurableSet.univ, by simp⟩) Subsingleton.pairwise (iUnion_const univ)
    fun A hA => ?_
  rcases MeasurableSpace.measurableSet_bot_iff.1 hA with rfl | rfl
  · exact ⟨∅, by simp⟩
  · exact ⟨univ, by rw [biUnion_univ, iUnion_const]⟩

/-- **Refining a dyadic level towards a set.** Suppose that every set of a sub-σ-algebra `b`
contains sets of `b` of every smaller measure. Then, for any `η > 0`, a dyadic level `a ≤ b` of
`μ` refines to a dyadic level `H ≤ b` that contains, for a given set `L ∈ b`, a subset `G ⊆ L`
with `μ (L \ G) < η`. -/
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
  -- Each cell of `a` splits into `2 ^ r = N + 1` cells of measure `2⁻¹ ^ (k + r)`.
  have hDμ : ∀ i, μ (D i) = (N + 1) * 2⁻¹ ^ (k + r) := fun i => by
    have hN' : ((N : ℝ≥0∞) + 1) = 2 ^ r := by exact_mod_cast hN.symm
    rw [(hD i).2, hN', pow_add, mul_left_comm, two_pow_mul_inv_two_pow, mul_one]
  choose Q J hQ hQdisj hQcover hJL hJμ using fun i =>
    exists_fin_partition_measure_eq hb hdiv (ENNReal.pow_ne_top (by simp)) N
      (hab _ (hD i).1) (hL.inter (hab _ (hD i).1)) inter_subset_right (hDμ i)
  let P : Fin (2 ^ k) × Fin (N + 1) → Set Ω := fun x => Q x.1 x.2
  have hPdisj : Pairwise (Disjoint on P) :=
    hDdisj.disjoint_uncurry hQdisj fun i j => hQcover i ▸ subset_iUnion (Q i) j
  have hPcover : ⋃ x, P x = univ := by
    rw [← hDcover, iUnion_prod']
    exact iUnion_congr hQcover
  let H := cellAlgebra b μ P hPdisj hPcover
  -- The approximating set collects the cells chosen inside `L`.
  let S : Set (Fin (2 ^ k) × Fin (N + 1)) := {x | x.2 ∈ J x.1}
  refine ⟨H, fun A hA => ?_, cellAlgebra_le, ?_, ⋃ x ∈ S, P x,
    measurableSet_cellAlgebra_iff.2
      ⟨MeasurableSet.biUnion (to_countable S) fun x _ => (hQ x.1 x.2).1, S, by rfl⟩,
    iUnion₂_subset fun x hx => ((subset_biUnion_of_mem (u := Q x.1) hx).trans
      (hJL x.1)).trans inter_subset_left, ?_⟩
  · -- `a ≤ H`: each cell of `a` is the union of the cells of `H` it contains.
    obtain ⟨I, hI⟩ := hDae A hA
    have hIP : ⋃ i ∈ I, D i = ⋃ x ∈ Prod.fst ⁻¹' I, P x := by
      ext ω
      simp only [← hQcover, mem_iUnion, mem_preimage, exists_prop, Prod.exists, P]
      exact ⟨fun ⟨i, hi, j, hj⟩ => ⟨i, j, hi, hj⟩, fun ⟨i, j, hi, hj⟩ => ⟨i, hi, j, hj⟩⟩
    exact measurableSet_cellAlgebra_iff.2 ⟨hab _ hA, Prod.fst ⁻¹' I, hIP ▸ hI⟩
  · refine DyadicLevel.of_fintype (k := k + r) (by simp [pow_add, hN])
      (fun x => ⟨measurableSet_cellAlgebra_iff.2 ⟨(hQ x.1 x.2).1, {x}, by simp [P]⟩,
        (hQ x.1 x.2).2⟩) hPdisj hPcover
      fun A hA => (measurableSet_cellAlgebra_iff.1 hA).2
  · -- The part of `L` that is missed lies in the leftovers of the cells of `a`.
    calc μ (L \ ⋃ x ∈ S, P x) ≤ ∑ i, μ ((L ∩ D i) \ ⋃ j ∈ J i, Q i j) :=
          measure_diff_biUnion_le_sum hDcover Q J L
      _ ≤ ∑ _i : Fin (2 ^ k), (2⁻¹ : ℝ≥0∞) ^ (k + r) := Finset.sum_le_sum fun i _ => hJμ i
      _ = 2⁻¹ ^ r := by
          rw [sum_fin_two_pow_const, pow_add, ← mul_assoc, two_pow_mul_inv_two_pow, one_mul]
      _ < η := hr

/-- **Refining a dyadic level towards finitely many sets.** Suppose that every set of a
sub-σ-algebra `b` contains sets of `b` of every smaller measure. Then a dyadic level `a ≤ b` of
`μ` refines to a dyadic level `H ≤ b` that contains, for each of finitely many sets `L i ∈ b`, a
subset `G i ⊆ L i`, such that the parts `L i \ G i` together have measure less than any given
`η > 0`. -/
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

end TauCeti
