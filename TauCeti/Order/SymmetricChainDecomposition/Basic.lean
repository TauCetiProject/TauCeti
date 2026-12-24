/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat

public import TauCeti.Order.Partition.Finpartition

import TauCeti.Order.Chain
import TauCeti.Order.Grade

/-!
# Symmetric chain decompositions of finite graded orders

Let `α` be a finite partial order graded by `ℕ`. A *symmetric chain decomposition of total rank
`R`* is a partition of `α` into chains that are

* *saturated*: two elements of a part with no element of that part strictly between them are
  related by the covering relation `⋖`;
* *symmetric*: the grades of the least and the greatest element of each part add up to `R`.

Such a decomposition is the standard tool for proving that a graded order is Sperner (no antichain
is larger than the middle level) and has symmetric and unimodal rank numbers; these consequences
are in `TauCeti.Order.SymmetricChainDecomposition.Sperner`. The classical examples are the
Boolean lattice and, more generally, finite products of chains, whose explicit decomposition is
due to de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk.

This file contains the definition and the structure of a single part: along a part the grade goes
up by exactly one at each step, so a part whose least element has grade `r` meets exactly the
levels `r, r + 1, …, R - r`, each in one element. In particular every element has grade at most
`R`, and every part meets the middle level `R / 2` in exactly one element. Conversely, a partition
into chains whose grades fill intervals `[r, R - r]` is a symmetric chain decomposition. Hence
symmetric chain decompositions pull back along grade-preserving order isomorphisms.

## Main definitions

* `Finpartition.IsSymmetricChainDecomposition`: a finite partition of `Finset.univ` is a
  symmetric chain decomposition of total rank `R`.

## Main results

* `Finpartition.IsSymmetricChainDecomposition.image_grade`: the grades of the elements of a part
  whose least element has grade `r` form the interval `[r, R - r]`.
* `Finpartition.IsSymmetricChainDecomposition.card_of_mem_parts`: such a part has `R + 1 - 2 * r`
  elements.
* `Finpartition.IsSymmetricChainDecomposition.grade_le`: every element has grade at most `R`.
* `Finpartition.IsSymmetricChainDecomposition.existsUnique_mem_grade_eq_half`: every part meets
  the middle level `R / 2` in exactly one element.
* `Finpartition.isSymmetricChainDecomposition_iff`: a partition is a symmetric chain decomposition
  of total rank `R` if and only if its parts are chains whose grades fill intervals `[r, R - r]`.
* `Finpartition.IsSymmetricChainDecomposition.comap_orderIso`: symmetric chain decompositions pull
  back along grade-preserving order isomorphisms.

## References

* N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk, *On the set of divisors of a
  number*, Nieuw Arch. Wiskunde (2) 23 (1951), 191–193.
* I. Anderson, *Combinatorics of Finite Sets*, Oxford University Press, 1987, Chapter 3.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [PartialOrder α] [GradeOrder ℕ α] [Fintype α] [DecidableEq α]

/-- A finite partition `P` of a finite `ℕ`-graded order is a *symmetric chain decomposition of
total rank `R`* if every part is a chain, is saturated (two of its elements with no element of the
part strictly between them are related by `⋖`), and is symmetric (the grades of its least and its
greatest element add up to `R`). -/
structure IsSymmetricChainDecomposition (P : Finpartition (univ : Finset α)) (R : ℕ) : Prop where
  /-- Every part is a chain. -/
  isChain : ∀ c ∈ P.parts, IsChain (· ≤ ·) (c : Set α)
  /-- Every part is saturated: consecutive elements of a part are related by `⋖`. -/
  covBy : ∀ c ∈ P.parts, ∀ x ∈ c, ∀ y ∈ c, x < y → (∀ z ∈ c, x < z → ¬z < y) → x ⋖ y
  /-- Every part is symmetric: the grades of its least and greatest elements add up to `R`. -/
  grade_add_grade : ∀ c ∈ P.parts, ∀ x y, IsLeast (c : Set α) x → IsGreatest (c : Set α) y →
    grade ℕ x + grade ℕ y = R

namespace IsSymmetricChainDecomposition

variable {P : Finpartition (univ : Finset α)} {R : ℕ} (hP : P.IsSymmetricChainDecomposition R)
  {c : Finset α} {x y : α} {k : ℕ}
include hP

/-- Every part has a least element. -/
theorem exists_isLeast (hc : c ∈ P.parts) : ∃ x, IsLeast (c : Set α) x :=
  (hP.isChain c hc).exists_isLeast c.finite_toSet
    (coe_nonempty.2 (P.nonempty_of_mem_parts hc))

/-- Every part has a greatest element. -/
theorem exists_isGreatest (hc : c ∈ P.parts) : ∃ y, IsGreatest (c : Set α) y :=
  (hP.isChain c hc).exists_isGreatest c.finite_toSet
    (coe_nonempty.2 (P.nonempty_of_mem_parts hc))

/-- Grades of distinct elements of a part are distinct: the grade is injective on each part. -/
theorem injOn_grade (hc : c ∈ P.parts) : Set.InjOn (grade ℕ) (c : Set α) :=
  (hP.isChain c hc).injOn_of_strictMonoOn (grade_strictMono.strictMonoOn _)

/-- Along a part, the grade takes every value between the grades of two comparable elements: the
grade goes up by exactly one at each step of a saturated chain. -/
theorem exists_mem_grade_eq (hc : c ∈ P.parts) (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≤ y)
    (hxk : grade ℕ x ≤ k) (hky : k ≤ grade ℕ y) : ∃ z ∈ c, grade ℕ z = k :=
  Set.exists_mem_grade_eq_of_covBy (c := (c : Set α)) (hP.covBy c hc) hx hy hxy hxk hky

/-- The least and greatest elements of a part have grades `r` and `R - r`. -/
theorem grade_eq_sub (hc : c ∈ P.parts) (hx : IsLeast (c : Set α) x)
    (hy : IsGreatest (c : Set α) y) : grade ℕ y = R - grade ℕ x := by
  have := hP.grade_add_grade c hc x y hx hy
  omega

/-- The least element of a part has grade at most `R / 2`. -/
theorem grade_le_half (hc : c ∈ P.parts) (hx : IsLeast (c : Set α) x) : grade ℕ x ≤ R / 2 := by
  obtain ⟨y, hy⟩ := hP.exists_isGreatest hc
  have := hP.grade_add_grade c hc x y hx hy
  have := grade_mono (𝕆 := ℕ) (hy.2 hx.1)
  omega

/-- A part whose least element has grade `r` meets exactly the levels `r, r + 1, …, R - r`. -/
theorem image_grade (hc : c ∈ P.parts) (hx : IsLeast (c : Set α) x) :
    c.image (grade ℕ) = Icc (grade ℕ x) (R - grade ℕ x) := by
  obtain ⟨y, hy⟩ := hP.exists_isGreatest hc
  rw [← hP.grade_eq_sub hc hx hy]
  ext k
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨grade_mono (hx.2 hz), grade_mono (hy.2 hz)⟩
  · rintro ⟨hxk, hky⟩
    exact hP.exists_mem_grade_eq hc hx.1 hy.1 (hy.2 hx.1) hxk hky

/-- A part whose least element has grade `r` meets level `k` if and only if `r ≤ k ≤ R - r`. -/
theorem exists_mem_grade_eq_iff (hc : c ∈ P.parts) (hx : IsLeast (c : Set α) x) :
    (∃ z ∈ c, grade ℕ z = k) ↔ grade ℕ x ≤ k ∧ k ≤ R - grade ℕ x := by
  rw [← mem_Icc, ← hP.image_grade hc hx, mem_image]

/-- The levels met by a part are symmetric about `R / 2` and form an interval: a part meeting
level `k` meets every level between `k` and `R - k`. -/
theorem exists_mem_grade_eq_of_mem_uIcc (hc : c ∈ P.parts) (h : ∃ z ∈ c, grade ℕ z = k) {l : ℕ}
    (hl : l ∈ uIcc k (R - k)) : ∃ z ∈ c, grade ℕ z = l := by
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  rw [hP.exists_mem_grade_eq_iff hc hx] at h ⊢
  rw [mem_uIcc] at hl
  omega

/-- A part whose least element has grade `r` has `R + 1 - 2 * r` elements. -/
theorem card_of_mem_parts (hc : c ∈ P.parts) (hx : IsLeast (c : Set α) x) :
    #c = R + 1 - 2 * grade ℕ x := by
  rw [← card_image_of_injOn (hP.injOn_grade hc), hP.image_grade hc hx, Nat.card_Icc]
  have := hP.grade_le_half hc hx
  omega

/-- The cardinality of a part is determined by its largest grade and the total rank. -/
theorem card_add_rank_eq_two_mul_sup_grade_add_one (hc : c ∈ P.parts) :
    #c + R = 2 * c.sup (grade ℕ) + 1 := by
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  obtain ⟨y, hy⟩ := hP.exists_isGreatest hc
  have hsup : c.sup (grade ℕ) = grade ℕ y :=
    le_antisymm (Finset.sup_le fun z hz ↦ grade_mono (hy.2 hz)) (le_sup hy.1)
  rw [hsup, hP.card_of_mem_parts hc hx]
  have := hP.grade_add_grade c hc x y hx hy
  have := grade_mono (𝕆 := ℕ) (hy.2 hx.1)
  omega

/-- Every element of a graded order with a symmetric chain decomposition of total rank `R` has
grade at most `R`. -/
theorem grade_le (x : α) : grade ℕ x ≤ R := by
  have hc := P.part_mem.2 (mem_univ x)
  obtain ⟨a, ha⟩ := hP.exists_isLeast hc
  have hxa : x ∈ P.part x := P.mem_part_self.2 (mem_univ x)
  have := (hP.exists_mem_grade_eq_iff (k := grade ℕ x) hc ha).1 ⟨x, hxa, rfl⟩
  omega

/-- Every part meets level `k` in at most one element. -/
theorem existsUnique_mem_grade_eq (hc : c ∈ P.parts) (h : ∃ z ∈ c, grade ℕ z = k) :
    ∃! z, z ∈ c ∧ grade ℕ z = k := by
  obtain ⟨z, hz, hzk⟩ := h
  exact ⟨z, ⟨hz, hzk⟩, fun w ⟨hw, hwk⟩ ↦ hP.injOn_grade hc hw hz (hwk.trans hzk.symm)⟩

/-- Every part meets the middle level `R / 2` in exactly one element. -/
theorem existsUnique_mem_grade_eq_half (hc : c ∈ P.parts) :
    ∃! z, z ∈ c ∧ grade ℕ z = R / 2 := by
  refine hP.existsUnique_mem_grade_eq hc ?_
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  have := hP.grade_le_half hc hx
  exact (hP.exists_mem_grade_eq_iff hc hx).2 ⟨this, by omega⟩

end IsSymmetricChainDecomposition

/-- A finite partition is a symmetric chain decomposition of total rank `R` exactly when every
part is a chain whose elements have as grades the integers of an interval `[r, R - r]`. -/
theorem isSymmetricChainDecomposition_iff {P : Finpartition (univ : Finset α)} {R : ℕ} :
    P.IsSymmetricChainDecomposition R ↔ ∀ c ∈ P.parts, IsChain (· ≤ ·) (c : Set α) ∧
      ∃ r, c.image (grade ℕ) = Icc r (R - r) := by
  refine ⟨fun hP c hc ↦ ⟨hP.isChain c hc, ?_⟩, fun h ↦ ⟨fun c hc ↦ (h c hc).1, ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hP.exists_isLeast hc
    exact ⟨grade ℕ x, hP.image_grade hc hx⟩
  · -- Saturation: the grade `grade ℕ x + 1` is taken by some `z ∈ c` with `x < z`, and `z < y`
    -- is excluded, so `y ≤ z` and `y` has grade `grade ℕ x + 1`.
    intro c hc x hx y hy hxy hxy'
    obtain ⟨hch, r, hr⟩ := h c hc
    obtain ⟨hsurj, hgrade⟩ := image_eq_iff_surjOn_mapsTo.1 hr
    have hgx := mem_Icc.1 (hgrade hx)
    have hgy := mem_Icc.1 (hgrade hy)
    have hlt := grade_strictMono (𝕆 := ℕ) hxy
    obtain ⟨z, hz, hzx⟩ := hsurj (mem_Icc.2 (by omega) :
      grade ℕ x + 1 ∈ Icc r (R - r))
    have hxz : x < z := lt_of_le_of_ne ((hch.le_iff_le_of_strictMonoOn
      ((grade_strictMono (𝕆 := ℕ)).strictMonoOn _) hx hz).2 (by omega)) (by rintro rfl; omega)
    have hyz : y ≤ z := by
      rcases hch.total hz hy with hzy | hyz
      · rcases hzy.lt_or_eq with hzy | rfl
        · exact absurd hzy (hxy' z hz hxz)
        · exact le_rfl
      · exact hyz
    have := grade_mono (𝕆 := ℕ) hyz
    exact covBy_iff_lt_covBy_grade.2 ⟨hxy, Nat.covBy_iff_add_one_eq.2 (by omega)⟩
  · -- Symmetry: the least and greatest elements have the extreme grades `r` and `R - r`.
    intro c hc x y hx hy
    obtain ⟨-, r, hr⟩ := h c hc
    obtain ⟨hsurj, hgrade⟩ := image_eq_iff_surjOn_mapsTo.1 hr
    have hx' := mem_Icc.1 (hgrade hx.1)
    have hy' := mem_Icc.1 (hgrade hy.1)
    obtain ⟨z, hz, hzr⟩ := hsurj (left_mem_Icc.2 (by omega))
    obtain ⟨w, hw, hwr⟩ := hsurj (right_mem_Icc.2 (by omega))
    have := grade_mono (𝕆 := ℕ) (hx.2 hz)
    have := grade_mono (𝕆 := ℕ) (hy.2 hw)
    omega

/-- **Transport along an order isomorphism.** A symmetric chain decomposition of `α` pulls back
along a grade-preserving order isomorphism `e : β ≃o α` to a symmetric chain decomposition of `β`
of the same total rank, whose parts are the images of the parts under `e.symm`. -/
theorem IsSymmetricChainDecomposition.comap_orderIso {β : Type*} [PartialOrder β]
    [GradeOrder ℕ β] [Fintype β] [DecidableEq β] {P : Finpartition (univ : Finset α)} {R : ℕ}
    (hP : P.IsSymmetricChainDecomposition R) (e : β ≃o α)
    (he : ∀ x, grade ℕ (e x) = grade ℕ x) :
    ((P.copy (image_univ_equiv e.toEquiv).symm).comap e.toEquiv).IsSymmetricChainDecomposition
      R := by
  rw [isSymmetricChainDecomposition_iff] at hP ⊢
  intro c hc
  rw [parts_comap_copy_equiv] at hc
  obtain ⟨B, hB, rfl⟩ := mem_image.1 hc
  obtain ⟨hch, r, hr⟩ := hP B hB
  refine ⟨?_, r, ?_⟩
  · rw [coe_map]
    exact (IsChain.image_iso_iff (φ := e.symm)).2 hch
  · rw [← hr, map_eq_image, image_image]
    refine image_congr fun x _ ↦ ?_
    simpa using (he (e.symm x)).symm

end Finpartition
