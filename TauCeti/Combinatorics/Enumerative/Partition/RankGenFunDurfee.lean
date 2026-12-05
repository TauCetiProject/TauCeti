/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.RankCrank
public import TauCeti.Combinatorics.Enumerative.Partition.BoundedGenFun
import TauCeti.Combinatorics.Young.Durfee
import TauCeti.Combinatorics.Young.Partitions

/-!
# The Durfee-square formula for Dyson's rank generating series

After removing the Durfee square, transpose the piece to its right. Both resulting partitions have
parts bounded by the side length of the square. The difference between their numbers of parts is
the original rank. This gives
`∑_{d ≥ 0} X^(d²) / ((z X; X)_d (z⁻¹ X; X)_d)` for the rank generating series.

See [Garvan (1988), §7, equations (7.2)–(7.3)][Garvan1988] for the formula and
its Durfee-square proof, and [Zagier (2009), §7][Zagier2009] for the rank series.

The statement is the `m = 1` case of the Apache-2.0 AxiomMath HigherDyson3
[series definition](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Definitions.lean#L90-L94)
and [weighted counting theorem](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/CombinatorialGenSeries.lean#L33-L66).
The proof uses the native Young diagram dissection and weighted bounded partition series.

[Garvan1988]: https://doi.org/10.1090/S0002-9947-1988-0920146-8
[Zagier2009]: https://numdam.org/item/AST_2009__326__143_0/
-/

public section

open Finset LaurentPolynomial PowerSeries
open TauCeti (qPochhammer)
open YoungDiagram

namespace Nat.Partition

private abbrev DurfeeDiagramData :=
  Σ d : ℕ, {a : YoungDiagram // a.rowLen 0 ≤ d} × {b : YoungDiagram // b.rowLen 0 ≤ d}

private abbrev DurfeePartitionData :=
  Σ _ : ℕ, Σ k : ℕ × ℕ, k.1.Partition × k.2.Partition

private def eraseDurfeeDiagramData (z : DurfeeDiagramData) : ℕ × YoungDiagram × YoungDiagram :=
  (z.1, z.2.1.val, z.2.2.val)

private def eraseDurfeePartitionData (z : DurfeePartitionData) : ℕ × YoungDiagram × YoungDiagram :=
  (z.1, ofPartition z.2.2.1, ofPartition z.2.2.2)

private theorem eraseDurfeeDiagramData_injective : Function.Injective eraseDurfeeDiagramData := by
  rintro ⟨d, a, b⟩ ⟨e, c, f⟩ h
  rcases Prod.mk.inj h with ⟨rfl, h⟩
  have ha : a = c := Subtype.ext (Prod.mk.inj h).1
  have hb : b = f := Subtype.ext (Prod.mk.inj h).2
  rw [ha, hb]

private theorem eraseDurfeePartitionData_injective :
    Function.Injective eraseDurfeePartitionData := by
  rintro ⟨d, ⟨k, a, b⟩⟩ ⟨e, ⟨l, c, f⟩⟩ h
  rcases Prod.mk.inj h with ⟨rfl, h⟩
  rcases Prod.mk.inj h with ⟨hleft, hright⟩
  have hl : k = l := Prod.ext
    (by simpa only [card_ofPartition] using congrArg YoungDiagram.card hleft)
    (by simpa only [card_ofPartition] using congrArg YoungDiagram.card hright)
  subst l
  have hl' : ofPartition a = ofPartition c := hleft
  have hr' : ofPartition b = ofPartition f := hright
  rw [ofPartition_injective hl', ofPartition_injective hr']

private def durfeePartitionData (z : DurfeeDiagramData) : DurfeePartitionData :=
  ⟨z.1, ⟨(z.2.1.val.card, z.2.2.val.card),
    z.2.1.val.toPartition rfl, z.2.2.val.toPartition rfl⟩⟩

private theorem erase_durfeePartitionData (z : DurfeeDiagramData) :
    eraseDurfeePartitionData (durfeePartitionData z) = eraseDurfeeDiagramData z := by
  simp only [eraseDurfeePartitionData, durfeePartitionData, ofPartition_toPartition,
    eraseDurfeeDiagramData]

private theorem mem_restricted_durfee_iff {n d : ℕ} (a : n.Partition) :
    a ∈ restricted n (· ≤ d) ↔ (ofPartition a).rowLen 0 ≤ d := by
  rw [rowLen_zero_ofPartition]
  simp only [restricted, mem_filter, mem_univ, true_and, Multiset.sup_le]

private def durfeePartitionIndex (n : ℕ) : Finset DurfeePartitionData :=
  ((range (n + 1)).filter (fun d => d ^ 2 ≤ n)).sigma fun d =>
    (antidiagonal (n - d ^ 2)).sigma fun k =>
      (restricted k.1 (· ≤ d)) ×ˢ (restricted k.2 (· ≤ d))

private theorem mem_durfeePartitionIndex {n : ℕ} {z : DurfeePartitionData} :
    z ∈ durfeePartitionIndex n ↔
      z.1 ^ 2 + z.2.1.1 + z.2.1.2 = n ∧
        (ofPartition z.2.2.1).rowLen 0 ≤ z.1 ∧ (ofPartition z.2.2.2).rowLen 0 ≤ z.1 := by
  rcases z with ⟨d, ⟨⟨k, l⟩, a, b⟩⟩
  simp only [durfeePartitionIndex, mem_sigma, mem_filter, mem_range, mem_antidiagonal,
    mem_product, mem_restricted_durfee_iff]
  have hd : d ≤ d ^ 2 := Nat.le_self_pow (n := 2) (by decide) d
  omega

private noncomputable def durfeePartitionWeight {R : Type*} [Semiring R] (z : DurfeePartitionData) :
    R[T;T⁻¹] :=
  T ((z.2.2.1.parts.card : ℤ) - z.2.2.2.parts.card)

private theorem sum_durfeePartitionIndex {R : Type*} [Semiring R] (n : ℕ) :
    ∑ z ∈ durfeePartitionIndex n, (durfeePartitionWeight z : R[T;T⁻¹]) =
      ∑ d ∈ range (n + 1), if d ^ 2 ≤ n then
        ∑ k ∈ antidiagonal (n - d ^ 2),
          ∑ a ∈ restricted k.1 (· ≤ d), ∑ b ∈ restricted k.2 (· ≤ d),
            (T ((a.parts.card : ℤ) - b.parts.card) : R[T;T⁻¹])
        else 0 := by
  simp only [durfeePartitionIndex, Finset.sum_sigma, Finset.sum_product, Finset.sum_filter,
    durfeePartitionWeight]

private theorem coeff_rankGenFun_eq_durfeePartitionIndex {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (rankGenFun R) = ∑ z ∈ durfeePartitionIndex n,
      (durfeePartitionWeight z : R[T;T⁻¹]) := by
  classical
  let e := durfeeDissection
  have harea (μ : YoungDiagram) :
      (e μ).1 ^ 2 + (e μ).2.1.val.card + (e μ).2.2.val.card = μ.card :=
    (card_cells_eq_durfeeDissection μ).symm
  have hrank (μ : YoungDiagram) : (μ.rowLen 0 : ℤ) - μ.colLen 0 =
      ((e μ).2.1.val.colLen 0 : ℤ) - (e μ).2.2.val.colLen 0 :=
    rowLen_zero_sub_colLen_zero_eq_durfeeDissection μ
  rw [coeff_rankGenFun]
  refine Finset.sum_bij (fun p _ => durfeePartitionData (e (ofPartition p))) ?_ ?_ ?_ ?_
  · intro p _
    rw [mem_durfeePartitionIndex]
    simpa only [durfeePartitionData, ofPartition_toPartition, card_ofPartition] using
      And.intro (harea (ofPartition p)) ⟨(e (ofPartition p)).2.1.property,
        (e (ofPartition p)).2.2.property⟩
  · intro p _ q _ hpq
    apply ofPartition_injective
    apply e.injective
    apply eraseDurfeeDiagramData_injective
    simpa only [erase_durfeePartitionData] using congrArg eraseDurfeePartitionData hpq
  · rintro ⟨d, ⟨k, a, b⟩⟩ hz
    obtain ⟨hsize, ha, hb⟩ := mem_durfeePartitionIndex.mp hz
    let z : DurfeeDiagramData := ⟨d, ⟨ofPartition a, ha⟩, ⟨ofPartition b, hb⟩⟩
    let μ := e.symm z
    have hμ : e μ = z := e.apply_symm_apply z
    have hn : μ.card = n := by
      rw [← harea μ, hμ]
      simpa only [z, card_ofPartition] using hsize
    refine ⟨μ.toPartition hn, mem_univ _, ?_⟩
    apply eraseDurfeePartitionData_injective
    rw [erase_durfeePartitionData, ofPartition_toPartition, hμ]
    simp only [eraseDurfeeDiagramData, eraseDurfeePartitionData, z]
  · intro p _
    simp only [durfeePartitionWeight, durfeePartitionData, rank_def,
      ← rowLen_zero_ofPartition p, ← colLen_zero_ofPartition p, hrank,
      ← colLen_zero_ofPartition ((e (ofPartition p)).2.1.val.toPartition rfl),
      ← colLen_zero_ofPartition ((e (ofPartition p)).2.2.val.toPartition rfl),
      ofPartition_toPartition]

private theorem coeff_rankGenFun_eq_dissection {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (rankGenFun R) =
      ∑ d ∈ range (n + 1), if d ^ 2 ≤ n then
        ∑ k ∈ antidiagonal (n - d ^ 2),
          ∑ a ∈ restricted k.1 (· ≤ d), ∑ b ∈ restricted k.2 (· ≤ d),
            (T ((a.parts.card : ℤ) - b.parts.card) : R[T;T⁻¹])
        else 0 := by
  calc
    coeff n (rankGenFun R) = ∑ z ∈ durfeePartitionIndex n,
        (durfeePartitionWeight z : R[T;T⁻¹]) :=
      coeff_rankGenFun_eq_durfeePartitionIndex n
    _ = _ := sum_durfeePartitionIndex n

/-- The coefficient of the rank series splits over the Durfee-square size. The two bounded
partitions carry weights `z` and `z⁻¹` per part, respectively. -/
theorem coeff_rankGenFun_eq_sum_boundedPartGenFun {R : Type*} [Semiring R] (n : ℕ) :
    coeff n (rankGenFun R) =
      ∑ d ∈ range (n + 1),
        coeff n (X ^ (d ^ 2) * (boundedPartGenFun (T 1 : R[T;T⁻¹]) d *
          boundedPartGenFun (T (-1) : R[T;T⁻¹]) d)) := by
  rw [coeff_rankGenFun_eq_dissection]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [coeff_X_pow_mul']
  by_cases hd : d ^ 2 ≤ n
  · simp only [ite_eq_left hd, coeff_mul, coeff_boundedPartGenFun]
    refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [sum_mul, mul_sum, T_pow, mul_neg, mul_one, ← T_add, sub_eq_add_neg]
  · simp only [ite_eq_right hd]

/-- Dyson's rank generating series in degree `n` is the sum of the contributions from Durfee
squares of side `d`. Only `d² ≤ n` can contribute. -/
theorem coeff_rankGenFun_eq_durfee {R : Type*} [CommRing R] (n : ℕ) :
    coeff n (rankGenFun R) =
      ∑ d ∈ range (n + 1),
        coeff n (X ^ (d ^ 2) *
          ((qPochhammer (PowerSeries.C (T 1 : R[T;T⁻¹]) * X) X d).invOfUnit 1 *
            (qPochhammer (PowerSeries.C (T (-1) : R[T;T⁻¹]) * X) X d).invOfUnit 1)) := by
  simp only [coeff_rankGenFun_eq_sum_boundedPartGenFun,
    boundedPartGenFun_eq_invOfUnit_qPochhammer]

/-- Dyson's rank generating series is the formal Durfee-square sum. The finite prefix in
each coefficient gives its meaning over every commutative ring without a topology. -/
theorem rankGenFun_eq_durfee (R : Type*) [CommRing R] :
    rankGenFun R = PowerSeries.mk fun n ↦
      ∑ d ∈ range (n + 1),
        coeff n (X ^ (d ^ 2) *
          ((qPochhammer (PowerSeries.C (T 1 : R[T;T⁻¹]) * X) X d).invOfUnit 1 *
            (qPochhammer (PowerSeries.C (T (-1) : R[T;T⁻¹]) * X) X d).invOfUnit 1)) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, coeff_rankGenFun_eq_durfee]

end Nat.Partition
