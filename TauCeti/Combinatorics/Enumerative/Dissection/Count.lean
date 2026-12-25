/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Dissection.Basic
public import Mathlib.Combinatorics.Enumerative.Schroder
import TauCeti.Combinatorics.Enumerative.Schroder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Dissections of a convex polygon are counted by the small Schröder numbers

The number of dissections of a convex `N`-gon, that is, of sets of pairwise noncrossing diagonals,
is the small Schröder number `s_{N-1}`: there are `1, 3, 11, 45, 197, …` for `N = 3, 4, 5, 6, 7, …`.

## Main results

* `TauCeti.card_dissections`: a convex `(n + 2)`-gon has `Nat.smallSchroder (n + 1)` dissections.

The proof cuts a dissection of the polygon `a, …, b` at the second vertex `k` of the region below
`(a, b)`. This leaves a dissection of the polygon `a, …, k` and a set of pairwise noncrossing
chords of `k, …, b`, which may contain `(k, b)`. Hence the number `v m` of dissections of a polygon
with `m` sides other than the root side satisfies `v m + v (m - 1) = 2 ∑_{i + j = m} v i * v j`
for `m ≥ 2`, the sum over positive `i` and `j`, which is the recursion of the small Schröder
numbers. The count of triangulations in `TauCeti.Combinatorics.Enumerative.Catalan.Triangulation`
is organized in the same way.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, § 6.2.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example I.15, pp. 69–70.
-/

public section

open Finset

namespace TauCeti

namespace Polygon

variable {N : ℕ} {a b k : Fin N} {D : Finset (Fin N × Fin N)}

/-- `D` is a set of pairwise noncrossing chords, none of them a side, of the polygon with vertices
`a, …, b`. The chord `(a, b)` is allowed. -/
private def IsChordSet (a b : Fin N) (D : Finset (Fin N × Fin N)) : Prop :=
  (∀ d ∈ D, a ≤ d.1 ∧ d.1.val + 2 ≤ d.2.val ∧ d.2 ≤ b) ∧ ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e

open scoped Classical in
/-- The sets of pairwise noncrossing chords of the polygon with vertices `a, …, b`. -/
private noncomputable def chordSets (a b : Fin N) : Finset (Finset (Fin N × Fin N)) :=
  univ.filter (IsChordSet a b)

/-- The dissections of the polygon with vertices `a, …, b`. -/
private noncomputable def dissectionsIcc (a b : Fin N) : Finset (Finset (Fin N × Fin N)) :=
  (chordSets a b).filter fun D ↦ (a, b) ∉ D

private theorem mem_chordSets : D ∈ chordSets a b ↔ IsChordSet a b D := by
  simp [chordSets]

private theorem mem_dissectionsIcc :
    D ∈ dissectionsIcc a b ↔ IsChordSet a b D ∧ (a, b) ∉ D := by
  simp [dissectionsIcc, mem_chordSets]

private theorem IsChordSet.mono {D' : Finset (Fin N × Fin N)} (hD : IsChordSet a b D)
    (h : D' ⊆ D) : IsChordSet a b D' :=
  ⟨fun d hd ↦ hD.1 d (h hd), fun d hd e he ↦ hD.2 d (h hd) e (h he)⟩

/-- The chord `(a, b)` crosses no chord of the polygon with vertices `a, …, b`. -/
private theorem IsChordSet.insert (hD : IsChordSet a b D) (hab : a.val + 2 ≤ b.val) :
    IsChordSet a b (insert (a, b) D) := by
  have h : ∀ e ∈ D, ¬Crosses (a, b) e := fun e he ↦ by
    have := hD.1 e he
    simp only [crosses_iff]
    grind
  refine ⟨by simpa [hab] using hD.1, ?_⟩
  simp only [forall_mem_insert]
  exact ⟨⟨by simp [crosses_iff], h⟩, fun d hd ↦ ⟨fun h' ↦ h d hd h'.symm, hD.2 d hd⟩⟩

/-- A set of noncrossing chords of a polygon with at least three vertices is a dissection, with or
without the chord `(a, b)`. -/
private theorem card_chordSets (hab : a.val + 2 ≤ b.val) :
    #(chordSets a b) = 2 * #(dissectionsIcc a b) := by
  rw [← card_filter_add_card_filter_not (s := chordSets a b) fun D ↦ (a, b) ∉ D, two_mul]
  congr 1
  symm
  refine card_nbij' (fun D ↦ insert (a, b) D) (fun D ↦ D.erase (a, b)) ?_ ?_ ?_ ?_
  · intro D hD
    have := mem_dissectionsIcc.mp hD
    simp only [mem_coe, mem_filter, mem_chordSets]
    exact ⟨this.1.insert hab, by simp⟩
  · intro D hD
    simp only [mem_coe, mem_filter, mem_chordSets] at hD
    exact mem_dissectionsIcc.mpr ⟨hD.1.mono (erase_subset _ _), notMem_erase _ _⟩
  · intro D hD
    exact erase_insert (mem_dissectionsIcc.mp hD).2
  · intro D hD
    simp only [mem_coe, mem_filter, not_not] at hD
    exact insert_erase hD.2

/-- A segment has only the empty set of chords. -/
private theorem chordSets_of_val_eq (hab : b.val = a.val + 1) : chordSets a b = {∅} := by
  ext D
  rw [mem_chordSets, mem_singleton]
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun d hd ↦ ?_, fun h ↦ by simp [h, IsChordSet]⟩
  have := h.1 d hd
  simp only [Fin.le_def] at this
  omega

/-- `k` is the second vertex of the region of `D` below `(a, b)`. -/
private def IsSecond (a b : Fin N) (D : Finset (Fin N × Fin N)) (k : Fin N) : Prop :=
  k ∈ regionVertices D (a, b) ∧ (k.val = a.val + 1 ∨ (a, k) ∈ D)

/-- Join a dissection of `a, …, k` and a set of chords of `k, …, b` by the chord `(a, k)`, unless
that is a side. -/
private def glue (a k : Fin N) (D₁ D₂ : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  D₁ ∪ D₂ ∪ ({(a, k)} : Finset (Fin N × Fin N)).filter fun _ ↦ a.val + 2 ≤ k.val

private theorem mem_glue {D₁ D₂ : Finset (Fin N × Fin N)} {d : Fin N × Fin N} :
    d ∈ glue a k D₁ D₂ ↔ d ∈ D₁ ∨ d ∈ D₂ ∨ d = (a, k) ∧ a.val + 2 ≤ k.val := by
  simp only [glue, mem_union, mem_filter, mem_singleton, or_assoc]

/-- Gluing gives a dissection in which `k` is the second vertex of the region below `(a, b)`. -/
private theorem glue_mem {D₁ D₂ : Finset (Fin N × Fin N)} (hak : a < k) (hkb : k < b)
    (h₁ : D₁ ∈ dissectionsIcc a k) (h₂ : D₂ ∈ chordSets k b) :
    glue a k D₁ D₂ ∈ dissectionsIcc a b ∧ IsSecond a b (glue a k D₁ D₂) k := by
  rw [mem_dissectionsIcc] at h₁
  rw [mem_chordSets] at h₂
  have hside : ∀ d ∈ glue a k D₁ D₂, a ≤ d.1 ∧ d.1.val + 2 ≤ d.2.val ∧
      ((d.2 ≤ k ∧ (d ∈ D₁ ∨ d = (a, k))) ∨ (k ≤ d.1 ∧ d.2 ≤ b ∧ d ∈ D₂)) := by
    intro d hd
    rcases mem_glue.mp hd with h | h | ⟨rfl, h⟩
    · have := h₁.1.1 d h
      exact ⟨this.1, this.2.1, Or.inl ⟨this.2.2, Or.inl h⟩⟩
    · have := h₂.1 d h
      exact ⟨hak.le.trans this.1, this.2.1, Or.inr ⟨this.1, this.2.2, h⟩⟩
    · exact ⟨le_rfl, h, Or.inl ⟨le_rfl, Or.inr rfl⟩⟩
  refine ⟨mem_dissectionsIcc.mpr ⟨⟨fun d hd ↦ ?_, fun d hd e he ↦ ?_⟩, fun h ↦ ?_⟩, ?_, ?_⟩
  · have := hside d hd
    grind
  · obtain ⟨hd₁, -, hd⟩ := hside d hd
    obtain ⟨he₁, -, he⟩ := hside e he
    have h₁₁ := h₁.1.2 d
    have h₂₂ := h₂.2 d
    simp only [crosses_iff] at h₁₁ h₂₂ ⊢
    have := h₁.1.1
    grind
  · have := hside _ h
    grind
  · refine mem_regionVertices.mpr ⟨⟨hak.le, hkb.le⟩, fun d hd _ _ _ ↦ ?_⟩
    have := hside d hd
    grind
  · by_cases h : a.val + 2 ≤ k.val
    · exact Or.inr (mem_glue.mpr (Or.inr (Or.inr ⟨rfl, h⟩)))
    · simp only [Fin.lt_def] at hak
      exact Or.inl (by omega)

/-- Every chord of a dissection lies on one side of the second vertex of the region below
`(a, b)`. -/
private theorem le_or_le_of_isSecond (hD : D ∈ dissectionsIcc a b) (hk : IsSecond a b D k)
    {d : Fin N × Fin N} (hd : d ∈ D) : d.2 ≤ k ∨ k ≤ d.1 := by
  rw [mem_dissectionsIcc] at hD
  have hdab := hD.1.1 d hd
  have := (mem_regionVertices.mp hk.1).2 d hd (fun h ↦ hD.2 (h ▸ hd)) hdab.1 hdab.2.2
  grind

open scoped Classical in
/-- The dissections in which `k` is the second vertex of the region below `(a, b)` are the pairs of
a dissection of `a, …, k` and a set of chords of `k, …, b`. -/
private theorem card_filter_isSecond (hak : a < k) (hkb : k < b) :
    #((dissectionsIcc a b).filter fun D ↦ IsSecond a b D k) =
      #(dissectionsIcc a k) * #(chordSets k b) := by
  rw [← card_product]
  symm
  refine card_nbij' (fun p ↦ glue a k p.1 p.2)
    (fun D ↦ (D.filter fun d ↦ d.2 ≤ k ∧ d ≠ (a, k), D.filter fun d ↦ k ≤ d.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_product] at hp
    simpa only [mem_coe, mem_filter] using glue_mem hak hkb hp.1 hp.2
  · intro D hD
    simp only [mem_coe, mem_filter] at hD
    have h := (mem_dissectionsIcc.mp hD.1).1
    simp only [mem_coe, mem_product, mem_dissectionsIcc, mem_chordSets]
    refine ⟨⟨⟨fun d hd ↦ ?_, (h.mono (filter_subset _ _)).2⟩, by simp⟩,
      fun d hd ↦ ?_, (h.mono (filter_subset _ _)).2⟩
    · have hd := mem_filter.mp hd
      exact ⟨(h.1 d hd.1).1, (h.1 d hd.1).2.1, hd.2.1⟩
    · have hd := mem_filter.mp hd
      exact ⟨hd.2, (h.1 d hd.1).2⟩
  · rintro ⟨D₁, D₂⟩ hp
    simp only [mem_coe, mem_product, mem_dissectionsIcc, mem_chordSets] at hp
    have h₁ := hp.1.1.1
    have h₂ := hp.2.1
    refine Prod.ext ?_ ?_ <;> ext d <;> simp only [mem_filter, mem_glue]
    · grind
    · grind
  · intro D hD
    simp only [mem_coe, mem_filter] at hD
    have hside := fun d ↦ le_or_le_of_isSecond hD.1 hD.2 (d := d)
    have h := (mem_dissectionsIcc.mp hD.1).1.1
    have hk := hD.2.2
    ext d
    simp only [mem_glue, mem_filter]
    grind

/-- Every dissection of a polygon with at least three vertices has exactly one second vertex of the
region below `(a, b)`. -/
private theorem card_dissectionsIcc_eq_sum (hab : a.val + 2 ≤ b.val) :
    #(dissectionsIcc a b) = ∑ k ∈ Ioo a b, #(dissectionsIcc a k) * #(chordSets k b) := by
  classical
  rw [← sum_congr rfl fun k hk ↦ card_filter_isSecond (mem_Ioo.mp hk).1 (mem_Ioo.mp hk).2,
    ← card_biUnion]
  · congr 1
    ext D
    simp only [mem_biUnion, mem_filter, mem_Ioo]
    refine ⟨fun hD ↦ ?_, fun ⟨_, _, hD, _⟩ ↦ hD⟩
    obtain ⟨k, hk, hak, hkb, hk'⟩ := exists_mem_regionVertices_left (c := (a, b))
      (mem_dissectionsIcc.mp hD).1.2 hab
    exact ⟨k, ⟨hak, hkb⟩, hD, hk, hk'⟩
  · intro k hk k' hk' hne
    simp only [coe_Ioo, Set.mem_Ioo] at hk hk'
    refine disjoint_left.mpr fun D hD hD' ↦ hne ?_
    have h := (mem_filter.mp hD).2
    have h' := (mem_filter.mp hD').2
    exact eq_of_mem_regionVertices_left h.1 hk.1 hk.2 h.2 h'.1 hk'.1 hk'.2 h'.2

/-- A convolution over the vertices strictly between `a` and `b` as a sum over an antidiagonal. -/
private theorem sum_Ioo_eq_sum_antidiagonal (F : ℕ → ℕ) {m : ℕ} (hab : b.val = a.val + m + 2) :
    ∑ k ∈ Ioo a b, F (k.val - a.val) * F (b.val - k.val) =
      ∑ p ∈ antidiagonal m, F (p.1 + 1) * F (p.2 + 1) := by
  have := b.isLt
  refine sum_bij' (fun k _ ↦ (k.val - a.val - 1, b.val - k.val - 1))
    (fun p hp ↦ ⟨a.val + p.1 + 1, by have := mem_antidiagonal.mp hp; omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Ioo, Fin.lt_def] at hk
    simp only [mem_antidiagonal]
    omega
  · intro p hp
    simp only [mem_antidiagonal] at hp
    simp only [mem_Ioo, Fin.lt_def]
    omega
  · intro k hk
    simp only [mem_Ioo, Fin.lt_def] at hk
    exact Fin.ext (by simp only; omega)
  · intro p hp
    simp only [mem_antidiagonal] at hp
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  · intro k hk
    simp only [mem_Ioo, Fin.lt_def] at hk
    simp only
    rw [show k.val - a.val - 1 + 1 = k.val - a.val by omega,
      show b.val - k.val - 1 + 1 = b.val - k.val by omega]

/-- The polygon with vertices `a, …, b` has `s_{b - a}` dissections. -/
private theorem card_dissectionsIcc (m : ℕ) :
    ∀ a b : Fin N, b.val = a.val + m + 1 → #(dissectionsIcc a b) = Nat.smallSchroder (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b hab
  rcases m with _ | m
  · simp [dissectionsIcc, chordSets_of_val_eq hab, filter_singleton]
  have hchord : ∀ k ∈ Ioo a b, #(chordSets k b) + (if k.val + 1 = b.val then 1 else 0) =
      2 * Nat.smallSchroder (b.val - k.val) := fun k hk ↦ by
    simp only [mem_Ioo, Fin.lt_def] at hk
    split_ifs with h
    · simp [chordSets_of_val_eq h.symm, ← h]
    · rw [card_chordSets (by omega), ih (b.val - k.val - 1) (by omega) k b (by omega),
        show b.val - k.val - 1 + 1 = b.val - k.val by omega, add_zero]
  have hleft : ∀ k ∈ Ioo a b, #(dissectionsIcc a k) = Nat.smallSchroder (k.val - a.val) :=
    fun k hk ↦ by
      simp only [mem_Ioo, Fin.lt_def] at hk
      rw [ih (k.val - a.val - 1) (by omega) a k (by omega),
        show k.val - a.val - 1 + 1 = k.val - a.val by omega]
  have hlast : ∑ k ∈ Ioo a b, #(dissectionsIcc a k) * (if k.val + 1 = b.val then 1 else 0) =
      Nat.smallSchroder (m + 1) := by
    have := b.isLt
    rw [sum_eq_single_of_mem ⟨a.val + m + 1, by omega⟩
      (by simp only [mem_Ioo, Fin.lt_def]; omega) fun k _ hk ↦ by
        rw [ite_eq_right fun h ↦ hk (Fin.ext (by simp only; omega)), mul_zero],
      ih m (by omega) a _ rfl, ite_eq_left (by simp only; omega), mul_one]
  have hrec : Nat.smallSchroder (m + 1 + 1) + Nat.smallSchroder (m + 1) = _ :=
    Nat.smallSchroder_add_two_add_smallSchroder_add_one m
  have key : #(dissectionsIcc a b) + Nat.smallSchroder (m + 1) =
      2 * ∑ p ∈ antidiagonal m, Nat.smallSchroder (p.1 + 1) * Nat.smallSchroder (p.2 + 1) := by
    rw [card_dissectionsIcc_eq_sum (by omega), ← hlast, ← sum_add_distrib,
      ← sum_Ioo_eq_sum_antidiagonal Nat.smallSchroder (a := a) (b := b) (by omega), mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← mul_add, hchord k hk, hleft k hk]
    ring
  omega

end Polygon

/-- **Dissections are counted by the small Schröder numbers** (Stanley, *Enumerative
Combinatorics* 2, § 6.2). A convex `(n + 2)`-gon has `Nat.smallSchroder (n + 1)` dissections, that
is, sets of pairwise noncrossing diagonals. For `n = 0` this counts the empty dissection of the
polygon with two vertices. -/
theorem card_dissections (n : ℕ) :
    Nat.card {D : Finset (Fin (n + 2) × Fin (n + 2)) // Polygon.IsDissection (n + 2) D} =
      Nat.smallSchroder (n + 1) := by
  rw [← Polygon.card_dissectionsIcc n 0 (Fin.last (n + 1)) (by simp), ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun D ↦ ?_)
  rw [Polygon.mem_dissectionsIcc, Polygon.IsChordSet, Polygon.isDissection_iff, and_right_comm]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ⟨fun d hd ↦ ?_, fun h0 ↦ ?_⟩, fun h d hd ↦ ?_⟩
  · have := (Polygon.isDiagonal_iff d).mp (h d hd)
    exact ⟨Fin.zero_le _, this.1, Fin.le_last _⟩
  · exact ((Polygon.isDiagonal_iff _).mp (h _ h0)).2 (by simp)
  · refine (Polygon.isDiagonal_iff d).mpr ⟨(h.1 d hd).2.1, fun h' ↦ h.2 ?_⟩
    have : d = (0, Fin.last (n + 1)) :=
      Prod.ext (Fin.ext (by simp [h'.1])) (Fin.ext (by simp; omega))
    exact this ▸ hd

end TauCeti
