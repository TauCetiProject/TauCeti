/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Max

/-!
# Triangulations of a convex polygon are counted by the Catalan numbers

The vertices of a convex polygon with `N` vertices are `0, 1, …, N - 1` in cyclic order. A
*diagonal* is a pair `(i, j)` with `i + 2 ≤ j` that is not the side `(0, N - 1)`; two diagonals
*cross* when their endpoints interlace; a *triangulation* is a set of pairwise noncrossing
diagonals to which no further diagonal can be added without a crossing.

## Main definitions

* `TauCeti.Polygon.IsDiagonal N d`, `TauCeti.Polygon.Crosses d e`,
  `TauCeti.Polygon.IsTriangulation N T`: diagonals, crossing, and triangulations as maximal sets
  of pairwise noncrossing diagonals.
* `TauCeti.Polygon.triangulations N`: the finite set of triangulations.

## Main results

* `TauCeti.card_triangulations`: a convex `(n + 2)`-gon has `Cₙ` triangulations, the `n`-th
  Catalan number; in `Finset` form `TauCeti.Polygon.card_triangulations_eq_catalan`.

The proof splits a triangulation of the polygon `a, …, b` at the apex `k` of the triangle on the
side `(a, b)` into triangulations of the polygons `a, …, k` and `k, …, b`, which gives the
Catalan recursion `C_{m+1} = ∑_{i + j = m} Cᵢ Cⱼ`.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, Theorem 1.5.1, p. 8, and
  Chapter 2, item 1, p. 15.

The definitions and the proof are adapted from B. Braams, `lean-COMB`,
`COMB/Catalan/Families.lean` (<https://github.com/bjbraams/lean-COMB>).
-/

public section

open Finset

namespace TauCeti

namespace Polygon

/-- A diagonal of a convex polygon with vertices `0, 1, …, N - 1` in cyclic order: a pair
`(i, j)` with `i + 2 ≤ j` that is not the side `(0, N - 1)`. -/
def IsDiagonal (N : ℕ) (d : Fin N × Fin N) : Prop :=
  d.1.val + 2 ≤ d.2.val ∧ ¬(d.1.val = 0 ∧ d.2.val + 1 = N)

/-- Unfolding lemma for `IsDiagonal`. -/
theorem isDiagonal_iff {N : ℕ} (d : Fin N × Fin N) :
    IsDiagonal N d ↔ d.1.val + 2 ≤ d.2.val ∧ ¬(d.1.val = 0 ∧ d.2.val + 1 = N) :=
  Iff.rfl

/-- Being a diagonal is decidable. -/
instance {N : ℕ} : DecidablePred (IsDiagonal N) := fun d ↦
  decidable_of_iff _ (isDiagonal_iff d).symm

/-- Two diagonals `(a, b)` and `(c, d)` cross when their endpoints interlace:
`a < c < b < d` or `c < a < d < b`. -/
def Crosses {N : ℕ} (d e : Fin N × Fin N) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

/-- Unfolding lemma for `Crosses`. -/
theorem crosses_iff {N : ℕ} (d e : Fin N × Fin N) :
    Crosses d e ↔ (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2) :=
  Iff.rfl

/-- Crossing is symmetric. -/
theorem Crosses.symm {N : ℕ} {d e : Fin N × Fin N} (h : Crosses d e) : Crosses e d := by
  simpa only [crosses_iff, or_comm] using h

/-- Swapping two diagonals preserves crossing. -/
theorem crosses_comm {N : ℕ} (d e : Fin N × Fin N) : Crosses d e ↔ Crosses e d :=
  ⟨Crosses.symm, Crosses.symm⟩

/-- Crossing of diagonals is decidable. -/
instance {N : ℕ} (d e : Fin N × Fin N) : Decidable (Crosses d e) :=
  decidable_of_iff _ (crosses_iff d e).symm

/-- A triangulation of a convex polygon with `N` vertices: a set of diagonals, no two of which
cross, to which no further diagonal can be added without a crossing. -/
def IsTriangulation (N : ℕ) (T : Finset (Fin N × Fin N)) : Prop :=
  (∀ d ∈ T, IsDiagonal N d) ∧ (∀ d ∈ T, ∀ e ∈ T, ¬Crosses d e) ∧
    ∀ d, IsDiagonal N d → d ∉ T → ∃ e ∈ T, Crosses d e

/-- Unfolding lemma for `IsTriangulation`. -/
theorem isTriangulation_iff {N : ℕ} (T : Finset (Fin N × Fin N)) :
    IsTriangulation N T ↔ (∀ d ∈ T, IsDiagonal N d) ∧ (∀ d ∈ T, ∀ e ∈ T, ¬Crosses d e) ∧
      ∀ d, IsDiagonal N d → d ∉ T → ∃ e ∈ T, Crosses d e :=
  Iff.rfl

/-- Being a triangulation is decidable. -/
instance {N : ℕ} : DecidablePred (IsTriangulation N) := fun T ↦
  decidable_of_iff _ (isTriangulation_iff T).symm

/-- The triangulations of a convex polygon with `N` vertices. -/
def triangulations (N : ℕ) : Finset (Finset (Fin N × Fin N)) :=
  univ.filter (IsTriangulation N)

/-- Unfolding `triangulations`. -/
theorem triangulations_def (N : ℕ) : triangulations N = univ.filter (IsTriangulation N) := by
  rw [triangulations]

/-- Membership in `triangulations N`. -/
@[simp] theorem mem_triangulations {N : ℕ} {T : Finset (Fin N × Fin N)} :
    T ∈ triangulations N ↔ IsTriangulation N T := by
  simp [triangulations]

/-- A diagonal `(i, j)` of the convex polygon with vertices `a, a + 1, …, b`. -/
private def IsDiag (a b : ℕ) (d : ℕ × ℕ) : Prop :=
  a ≤ d.1 ∧ d.1 + 2 ≤ d.2 ∧ d.2 ≤ b ∧ d ≠ (a, b)

/-- Crossing of two chords `(i, j)` and `(i', j')` with `i < j`, `i' < j'`. -/
private def Cr (d e : ℕ × ℕ) : Prop :=
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨ (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2)

/-- Coordinate characterization of an interval-polygon diagonal. -/
private theorem isDiag_iff {a b : ℕ} (d : ℕ × ℕ) :
    IsDiag a b d ↔ a ≤ d.1 ∧ d.1 + 2 ≤ d.2 ∧ d.2 ≤ b ∧ ¬(d.1 = a ∧ d.2 = b) := by
  simp only [IsDiag, ne_eq, Prod.ext_iff]

/-- Coordinate characterization of crossing interval-polygon chords. -/
private theorem cr_iff (d e : ℕ × ℕ) :
    Cr d e ↔ (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2) ∨
      (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2) :=
  Iff.rfl

/-- A triangulation of the polygon with vertices `a, …, b`: a maximal set of pairwise
noncrossing diagonals. -/
private def IsTri (a b : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  (∀ d ∈ T, IsDiag a b d) ∧ (∀ d ∈ T, ∀ e ∈ T, ¬Cr d e) ∧
    ∀ d, IsDiag a b d → d ∉ T → ∃ e ∈ T, Cr d e

/-- `k` is the apex of the triangle of `T` on the side `(a, b)`. -/
private def IsApex (a b : ℕ) (T : Finset (ℕ × ℕ)) (k : ℕ) : Prop :=
  a < k ∧ k < b ∧ (k = a + 1 ∨ (a, k) ∈ T) ∧ (b = k + 1 ∨ (k, b) ∈ T)

/-- A triangulation of a polygon with at least three vertices has an apex on the side
`(a, b)`. -/
private theorem exists_isApex {a b : ℕ} (hab : a + 2 ≤ b) {T : Finset (ℕ × ℕ)}
    (hT : IsTri a b T) :
    ∃ k, IsApex a b T k := by
  classical
  obtain ⟨hD, hN, hM⟩ := hT
  set K := (Ioo a b).filter fun j ↦ j = a + 1 ∨ (a, j) ∈ T
  have hK : K.Nonempty := ⟨a + 1, mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, Or.inl rfl⟩⟩
  obtain ⟨k, hkK, hkmax⟩ := K.exists_max_image id hK
  simp only [K, mem_filter, mem_Ioo] at hkK
  obtain ⟨⟨hak, hkb⟩, hk⟩ := hkK
  refine ⟨k, hak, hkb, hk, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hkb', hkbT⟩ := hcon
  obtain ⟨⟨c, d⟩, he, hcr⟩ := hM (k, b)
    ⟨by omega, by omega, le_rfl, fun h ↦ by simp only [Prod.mk.injEq] at h; omega⟩
    hkbT
  have hed := hD _ he
  simp only [cr_iff, isDiag_iff] at hcr hed
  have hcd : c < k ∧ k < d ∧ d < b := by omega
  by_cases hadT : (a, d) ∈ T
  · have : d ≤ k := hkmax d (mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, hcd.2.2⟩, Or.inr hadT⟩)
    omega
  obtain ⟨⟨g, h⟩, hf, hcr'⟩ := hM (a, d)
    ⟨le_rfl, by omega, by omega, fun h ↦ by simp only [Prod.mk.injEq] at h; omega⟩ hadT
  have hfd := hD _ hf
  simp only [cr_iff, isDiag_iff] at hcr' hfd
  have hgh : a < g ∧ g < d ∧ d < h := by omega
  rcases lt_trichotomy g k with hgk | rfl | hgk
  · rcases hk with hk | hk
    · omega
    · exact hN _ hk _ hf (by simp only [cr_iff]; omega)
  · rcases eq_or_lt_of_le hfd.2.2.1 with rfl | -
    · exact hkbT hf
    · exact hN _ he _ hf (by simp only [cr_iff]; omega)
  · exact hN _ he _ hf (by simp only [cr_iff]; omega)

/-- The apex is unique. -/
private theorem isApex_unique {a b : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTri a b T) {k k' : ℕ}
    (hk : IsApex a b T k) (hk' : IsApex a b T k') : k = k' := by
  wlog hlt : k < k' generalizing k k'
  · rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
    · exact (this hk' hk h).symm
    · exact h.symm
  obtain ⟨hak, -, -, hkb2⟩ := hk
  obtain ⟨-, hkb', hak2', -⟩ := hk'
  rcases hkb2 with h | h
  · omega
  rcases hak2' with h' | h'
  · omega
  exact absurd (by simp only [cr_iff]; omega) (hT.2.1 _ h _ h')

/-- Being a diagonal is decidable. -/
private instance (a b : ℕ) : DecidablePred (IsDiag a b) := fun d ↦
  inferInstanceAs (Decidable (a ≤ d.1 ∧ d.1 + 2 ≤ d.2 ∧ d.2 ≤ b ∧ d ≠ (a, b)))

/-- Glue triangulations of the polygons `a, …, k` and `k, …, b` along the triangle
`(a, k, b)`. -/
private def glue (a k b : ℕ) (T₁ T₂ : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T₁ ∪ T₂ ∪ ((({(a, k)} : Finset (ℕ × ℕ)).filter fun _ ↦ a + 2 ≤ k) ∪
    ({(k, b)} : Finset (ℕ × ℕ)).filter fun _ ↦ k + 2 ≤ b)

/-- Membership in a glued triangulation. -/
private theorem mem_glue {a k b : ℕ} {T₁ T₂ : Finset (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ glue a k b T₁ T₂ ↔
      x ∈ T₁ ∨ x ∈ T₂ ∨ (x = (a, k) ∧ a + 2 ≤ k) ∨ (x = (k, b) ∧ k + 2 ≤ b) := by
  simp only [glue, mem_union, mem_filter, mem_singleton, or_assoc]

/-- Diagonals of the two subpolygons do not cross. -/
private theorem not_cr_of_isDiag {a k b : ℕ} {d e : ℕ × ℕ} (hd : IsDiag a k d)
    (he : IsDiag k b e) :
    ¬Cr d e ∧ ¬Cr e d := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨e1, e2⟩ := e
  simp only [isDiag_iff, cr_iff] at hd he ⊢
  omega

/-- Each chord of a glued triangulation lies in one of the two subpolygons. -/
private theorem glue_side {a k b : ℕ} {T₁ T₂ : Finset (ℕ × ℕ)} (h₁ : ∀ d ∈ T₁, IsDiag a k d)
    (h₂ : ∀ d ∈ T₂, IsDiag k b d) {x : ℕ × ℕ} (hx : x ∈ glue a k b T₁ T₂) :
    x.1 + 2 ≤ x.2 ∧ ((a ≤ x.1 ∧ x.2 ≤ k ∧ (x ∈ T₁ ∨ x = (a, k))) ∨
      (k ≤ x.1 ∧ x.2 ≤ b ∧ (x ∈ T₂ ∨ x = (k, b)))) := by
  rcases mem_glue.mp hx with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨h1, h2, h3, -⟩ := h₁ x h
    exact ⟨h2, Or.inl ⟨h1, h3, Or.inl h⟩⟩
  · obtain ⟨h1, h2, h3, -⟩ := h₂ x h
    exact ⟨h2, Or.inr ⟨h1, h3, Or.inl h⟩⟩
  · exact ⟨h, Or.inl ⟨le_rfl, le_rfl, Or.inr rfl⟩⟩
  · exact ⟨h, Or.inr ⟨le_rfl, le_rfl, Or.inr rfl⟩⟩

/-- Every diagonal of the polygon `a, …, b` outside a glued triangulation crosses one of its
chords. -/
private theorem glue_maximal {a k b : ℕ} (hak : a < k) (hkb : k < b) {T₁ T₂ : Finset (ℕ × ℕ)}
    (hM₁ : ∀ d, IsDiag a k d → d ∉ T₁ → ∃ e ∈ T₁, Cr d e)
    (hM₂ : ∀ d, IsDiag k b d → d ∉ T₂ → ∃ e ∈ T₂, Cr d e) :
    ∀ d, IsDiag a b d → d ∉ glue a k b T₁ T₂ → ∃ e ∈ glue a k b T₁ T₂, Cr d e := by
  intro ⟨i, j⟩ hd hnot
  have hd' := hd
  simp only [isDiag_iff] at hd'
  have hn1 : (i, j) ∉ T₁ := fun h ↦ hnot (mem_glue.mpr (Or.inl h))
  have hn2 : (i, j) ∉ T₂ := fun h ↦ hnot (mem_glue.mpr (Or.inr (Or.inl h)))
  rcases Nat.lt_or_ge k j with hkj | hjk
  · rcases Nat.lt_or_ge i k with hik | hki
    · rcases Nat.lt_or_ge a i with hai | hai
      · refine ⟨(a, k), mem_glue.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))), ?_⟩
        simp only [cr_iff]
        omega
      · refine ⟨(k, b), mem_glue.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))), ?_⟩
        simp only [cr_iff]
        omega
    · by_cases hkb' : (i, j) = (k, b)
      · simp only [Prod.mk.injEq] at hkb'
        exact absurd (mem_glue.mpr (Or.inr (Or.inr (Or.inr ⟨by rw [hkb'.1, hkb'.2], by
          omega⟩)))) hnot
      obtain ⟨e, he, hce⟩ := hM₂ (i, j) ⟨hki, hd'.2.1, hd'.2.2.1, hkb'⟩ hn2
      exact ⟨e, mem_glue.mpr (Or.inr (Or.inl he)), hce⟩
  · by_cases hak' : (i, j) = (a, k)
    · simp only [Prod.mk.injEq] at hak'
      exact absurd (mem_glue.mpr (Or.inr (Or.inr (Or.inl ⟨by rw [hak'.1, hak'.2], by
        omega⟩)))) hnot
    obtain ⟨e, he, hce⟩ := hM₁ (i, j) ⟨hd'.1, hd'.2.1, hjk, hak'⟩ hn1
    exact ⟨e, mem_glue.mpr (Or.inl he), hce⟩

/-- Gluing gives a triangulation with apex `k`. -/
private theorem glue_isTri {a k b : ℕ} (hak : a < k) (hkb : k < b) {T₁ T₂ : Finset (ℕ × ℕ)}
    (h₁ : IsTri a k T₁) (h₂ : IsTri k b T₂) :
    IsTri a b (glue a k b T₁ T₂) ∧ IsApex a b (glue a k b T₁ T₂) k := by
  obtain ⟨hD₁, hN₁, hM₁⟩ := h₁
  obtain ⟨hD₂, hN₂, hM₂⟩ := h₂
  have hD : ∀ d ∈ glue a k b T₁ T₂, IsDiag a b d := by
    intro ⟨d1, d2⟩ hd
    rcases mem_glue.mp hd with h | h | h | h
    · have := hD₁ _ h
      simp only [isDiag_iff] at this ⊢
      omega
    · have := hD₂ _ h
      simp only [isDiag_iff] at this ⊢
      omega
    · simp only [isDiag_iff, Prod.mk.injEq] at h ⊢
      omega
    · simp only [isDiag_iff, Prod.mk.injEq] at h ⊢
      omega
  refine ⟨⟨hD, ?_, ?_⟩, hak, hkb, ?_, ?_⟩
  · intro d hd e he
    obtain ⟨hd2, ⟨hd3, hd4, hd5 | rfl⟩ | ⟨hd3, hd4, hd5 | rfl⟩⟩ := glue_side hD₁ hD₂ hd <;>
    obtain ⟨he2, ⟨he3, he4, he5 | rfl⟩ | ⟨he3, he4, he5 | rfl⟩⟩ := glue_side hD₁ hD₂ he
    all_goals first
      | exact hN₁ d hd5 e he5
      | exact hN₂ d hd5 e he5
      | (simp only [cr_iff]; omega)
  · exact glue_maximal hak hkb hM₁ hM₂
  · rcases Nat.lt_or_ge (a + 1) k with h | h
    · exact Or.inr (mem_glue.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
    · exact Or.inl (by omega)
  · rcases Nat.lt_or_ge (k + 1) b with h | h
    · exact Or.inr (mem_glue.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))
    · exact Or.inl (by omega)

/-- A triangulation with apex `k` restricts to triangulations of the two subpolygons. -/
private theorem restrict_isTri {a b k : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTri a b T)
    (hk : IsApex a b T k) :
    IsTri a k (T.filter (IsDiag a k)) ∧ IsTri k b (T.filter (IsDiag k b)) := by
  obtain ⟨hD, hN, hM⟩ := hT
  obtain ⟨hak, hkb, hak', hkb'⟩ := hk
  refine ⟨⟨fun d hd ↦ (mem_filter.mp hd).2, fun d hd e he ↦ hN d (mem_filter.mp hd).1 e
    (mem_filter.mp he).1, ?_⟩, ⟨fun d hd ↦ (mem_filter.mp hd).2, fun d hd e he ↦
    hN d (mem_filter.mp hd).1 e (mem_filter.mp he).1, ?_⟩⟩
  · intro ⟨i, j⟩ hd hnot
    have hnT : (i, j) ∉ T := fun h ↦ hnot (mem_filter.mpr ⟨h, hd⟩)
    simp only [isDiag_iff] at hd
    obtain ⟨⟨c, d'⟩, he, hce⟩ := hM (i, j)
      ⟨hd.1, hd.2.1, by omega, by simp only [ne_eq, Prod.mk.injEq]; omega⟩ hnT
    have hed := hD _ he
    simp only [isDiag_iff, cr_iff] at hed hce
    refine ⟨(c, d'), mem_filter.mpr ⟨he, ?_⟩, by simp only [cr_iff]; omega⟩
    by_cases hdk : d' ≤ k
    · simp only [isDiag_iff]
      omega
    · rcases hak' with h | h
      · omega
      · exact absurd (by simp only [cr_iff]; omega) (hN _ h _ he)
  · intro ⟨i, j⟩ hd hnot
    have hnT : (i, j) ∉ T := fun h ↦ hnot (mem_filter.mpr ⟨h, hd⟩)
    simp only [isDiag_iff] at hd
    obtain ⟨⟨c, d'⟩, he, hce⟩ := hM (i, j)
      ⟨by omega, hd.2.1, hd.2.2.1, by simp only [ne_eq, Prod.mk.injEq]; omega⟩ hnT
    have hed := hD _ he
    simp only [isDiag_iff, cr_iff] at hed hce
    refine ⟨(c, d'), mem_filter.mpr ⟨he, ?_⟩, by simp only [cr_iff]; omega⟩
    by_cases hck : k ≤ c
    · simp only [isDiag_iff]
      omega
    · rcases hkb' with h | h
      · omega
      · exact absurd (by simp only [cr_iff]; omega) (hN _ he _ h)

/-- Gluing the restrictions recovers the triangulation. -/
private theorem glue_restrict {a b k : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsTri a b T)
    (hk : IsApex a b T k) :
    glue a k b (T.filter (IsDiag a k)) (T.filter (IsDiag k b)) = T := by
  obtain ⟨hD, hN, -⟩ := hT
  obtain ⟨-, -, hak', hkb'⟩ := hk
  ext ⟨i, j⟩
  rw [mem_glue, mem_filter, mem_filter]
  constructor
  · rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact h.1
    · exact h.1
    · rcases hak' with h'' | h''
      · omega
      · rwa [h]
    · rcases hkb' with h'' | h''
      · omega
      · rwa [h]
  · intro h
    have hd := hD _ h
    simp only [isDiag_iff, Prod.mk.injEq] at hd ⊢
    by_cases hjk : j ≤ k
    · by_cases hak2 : i = a ∧ j = k
      · exact Or.inr (Or.inr (Or.inl ⟨hak2, by omega⟩))
      · exact Or.inl ⟨h, by omega, by omega, hjk, hak2⟩
    by_cases hki : k ≤ i
    · by_cases hkb2 : i = k ∧ j = b
      · exact Or.inr (Or.inr (Or.inr ⟨hkb2, by omega⟩))
      · exact Or.inr (Or.inl ⟨h, hki, by omega, by omega, hkb2⟩)
    exfalso
    rcases Nat.lt_or_ge a i with hai | hai
    · rcases hak' with h' | h'
      · omega
      · exact hN _ h _ h' (by simp only [cr_iff]; omega)
    · rcases hkb' with h' | h'
      · omega
      · exact hN _ h _ h' (by simp only [cr_iff]; omega)

/-- Restricting a glued triangulation recovers the pieces. -/
private theorem restrict_glue {a b k : ℕ} {T₁ T₂ : Finset (ℕ × ℕ)}
    (h₁ : IsTri a k T₁) (h₂ : IsTri k b T₂) :
    (glue a k b T₁ T₂).filter (IsDiag a k) = T₁ ∧ (glue a k b T₁ T₂).filter (IsDiag k b) = T₂ := by
  constructor
  · ext ⟨i, j⟩
    rw [mem_filter, mem_glue]
    constructor
    · rintro ⟨h | h | ⟨h, -⟩ | ⟨h, -⟩, hd⟩
      · exact h
      · have := h₂.1 _ h
        simp only [isDiag_iff] at this hd
        omega
      · simp only [isDiag_iff, Prod.mk.injEq] at h hd
        omega
      · simp only [isDiag_iff, Prod.mk.injEq] at h hd
        omega
    · exact fun h ↦ ⟨Or.inl h, h₁.1 _ h⟩
  · ext ⟨i, j⟩
    rw [mem_filter, mem_glue]
    constructor
    · rintro ⟨h | h | ⟨h, -⟩ | ⟨h, -⟩, hd⟩
      · have := h₁.1 _ h
        simp only [isDiag_iff] at this hd
        omega
      · exact h
      · simp only [isDiag_iff, Prod.mk.injEq] at h hd
        omega
      · simp only [isDiag_iff, Prod.mk.injEq] at h hd
        omega
    · exact fun h ↦ ⟨Or.inr (Or.inl h), h₂.1 _ h⟩

/-- The triangulations of the polygon with vertices `a, …, b`. -/
private noncomputable def tri (a b : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((Icc a b ×ˢ Icc a b).filter (IsDiag a b)).powerset.filter (IsTri a b)

/-- Membership in `tri a b`. -/
private theorem mem_tri {a b : ℕ} {T : Finset (ℕ × ℕ)} : T ∈ tri a b ↔ IsTri a b T := by
  classical
  simp only [tri, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h x hx
  have := h.1 x hx
  simp only [isDiag_iff] at this
  simp only [mem_filter, mem_product, mem_Icc]
  exact ⟨⟨⟨this.1, by omega⟩, ⟨by omega, this.2.2.1⟩⟩, h.1 x hx⟩

open scoped Classical in
/-- Triangulations with apex `k` are pairs of triangulations of the subpolygons. -/
private theorem card_filter_isApex {a b k : ℕ} (hak : a < k) (hkb : k < b) :
    #((tri a b).filter fun T ↦ IsApex a b T k) = #(tri a k) * #(tri k b) := by
  classical
  rw [← card_product]
  symm
  refine card_nbij' (fun p ↦ glue a k b p.1 p.2)
    (fun T ↦ (T.filter (IsDiag a k), T.filter (IsDiag k b))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_product, mem_tri] at hp
    simp only [mem_coe, mem_filter, mem_tri]
    exact glue_isTri hak hkb hp.1 hp.2
  · intro T hT
    simp only [mem_coe, mem_filter, mem_tri] at hT
    simp only [mem_coe, mem_product, mem_tri]
    exact restrict_isTri hT.1 hT.2
  · intro p hp
    simp only [mem_coe, mem_product, mem_tri] at hp
    obtain ⟨h1, h2⟩ := restrict_glue hp.1 hp.2
    exact Prod.ext h1 h2
  · intro T hT
    simp only [mem_coe, mem_filter, mem_tri] at hT
    exact glue_restrict hT.1 hT.2

open scoped Classical in
/-- Partition triangulations by the apex on the side `(a, b)`. -/
private theorem tri_eq_biUnion_isApex {a b : ℕ} (hab : a + 2 ≤ b) :
    tri a b = (Ioo a b).biUnion fun k ↦ (tri a b).filter fun T ↦ IsApex a b T k := by
  ext T
  simp only [mem_biUnion, mem_filter, mem_Ioo]
  constructor
  · intro hT
    obtain ⟨k, hk⟩ := exists_isApex hab (mem_tri.mp hT)
    exact ⟨k, ⟨hk.1, hk.2.1⟩, hT, hk⟩
  · rintro ⟨k, -, hT, -⟩
    exact hT

/-- The polygon with vertices `a, …, a + m + 1` has `Cₘ` triangulations. -/
private theorem card_tri : ∀ m a : ℕ, #(tri a (a + m + 1)) = catalan m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a
  rcases m with _ | m
  · rw [catalan_zero, card_eq_one]
    refine ⟨∅, eq_singleton_iff_unique_mem.mpr ⟨mem_tri.mpr ⟨by simp, by simp, ?_⟩, ?_⟩⟩
    · intro d hd
      simp only [isDiag_iff] at hd
      omega
    · intro T hT
      rw [mem_tri] at hT
      refine eq_empty_of_forall_notMem fun d hd ↦ ?_
      have := hT.1 d hd
      simp only [isDiag_iff] at this
      omega
  classical
  rw [tri_eq_biUnion_isApex (by omega), card_biUnion]
  · rw [catalan_succ']
    refine sum_nbij' (fun k ↦ (k - a - 1, a + m + 1 - k))
      (fun ij ↦ a + 1 + ij.1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ioo] at hk
      simp only [Finset.mem_antidiagonal]
      omega
    · intro ij hij
      simp only [Finset.mem_antidiagonal] at hij
      simp only [mem_Ioo]
      omega
    · intro k hk
      simp only [mem_Ioo] at hk
      omega
    · intro ij hij
      simp only [Finset.mem_antidiagonal] at hij
      apply Prod.ext <;> dsimp <;> omega
    · intro k hk
      simp only [mem_Ioo] at hk
      rw [card_filter_isApex hk.1 hk.2]
      have hleft : a + (k - a - 1) + 1 = k := by omega
      have hright : k + (a + m + 1 - k) + 1 = a + (m + 1) + 1 := by omega
      rw [← hleft, ih _ (by omega), hleft, ← hright, ih _ (by omega)]
  · intro k _ k' _ hkk'
    refine disjoint_left.mpr fun T hT hT' ↦ hkk' ?_
    rw [mem_filter] at hT hT'
    exact isApex_unique (mem_tri.mp hT.1) hT.2 hT'.2

/-- The embedding `Fin N × Fin N ↪ ℕ × ℕ`. -/
private def valEmb (N : ℕ) : Fin N × Fin N ↪ ℕ × ℕ := Fin.valEmbedding.prodMap Fin.valEmbedding

/-- Unfolding lemma for `valEmb`. -/
private theorem valEmb_apply {N : ℕ} (d : Fin N × Fin N) : valEmb N d = (d.1.val, d.2.val) :=
  rfl

/-- Triangulations of the `(n + 2)`-gon on `Fin (n + 2)` correspond to triangulations of
the polygon `0, …, n + 1`. -/
private theorem isTri_map_iff (n : ℕ) (T : Finset (Fin (n + 2) × Fin (n + 2))) :
    IsTri 0 (n + 1) (T.map (valEmb (n + 2))) ↔ IsTriangulation (n + 2) T := by
  have hdiag : ∀ d : Fin (n + 2) × Fin (n + 2),
      IsDiag 0 (n + 1) (valEmb _ d) ↔ IsDiagonal (n + 2) d := fun ⟨d1, d2⟩ ↦ by
    simp only [valEmb_apply, isDiag_iff, isDiagonal_iff]
    omega
  have hcr : ∀ d e : Fin (n + 2) × Fin (n + 2), Cr (valEmb _ d) (valEmb _ e) ↔ Crosses d e :=
    fun d e ↦ by simp only [cr_iff, crosses_iff, valEmb_apply, Fin.lt_def]
  have hrange : ∀ x, IsDiag 0 (n + 1) x → ∃ d, valEmb (n + 2) d = x := fun ⟨x1, x2⟩ hx ↦ by
    simp only [isDiag_iff] at hx
    exact ⟨(⟨x1, by omega⟩, ⟨x2, by omega⟩), rfl⟩
  rw [IsTri, isTriangulation_iff]
  simp only [forall_mem_map, hdiag, hcr]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h d hd hdT ↦ ?_, fun h x hx hxT ↦ ?_⟩)
  · obtain ⟨y, hy, hc⟩ := h _ ((hdiag d).mpr hd) (by rwa [mem_map' (valEmb _)])
    obtain ⟨d', hd', rfl⟩ := mem_map.mp hy
    exact ⟨d', hd', (hcr d d').mp hc⟩
  · obtain ⟨d, rfl⟩ := hrange x hx
    obtain ⟨d', hd', hc⟩ := h d ((hdiag d).mp hx) (by rwa [mem_map' (valEmb _)] at hxT)
    exact ⟨_, mem_map_of_mem _ hd', (hcr d d').mpr hc⟩

/-- A convex `(n + 2)`-gon has `Cₙ` triangulations, counted as a `Finset`. -/
theorem card_triangulations_eq_catalan (n : ℕ) : #(triangulations (n + 2)) = catalan n := by
  rw [← card_tri n 0, zero_add]
  refine card_bij (fun T _ ↦ T.map (valEmb (n + 2))) (fun T hT ↦ ?_) (fun T _ T' _ h ↦
    map_injective _ h) (fun T' hT' ↦ ?_)
  · rw [mem_tri, isTri_map_iff]
    exact mem_triangulations.mp hT
  · classical
    rw [mem_tri] at hT'
    set T := (univ : Finset (Fin (n + 2) × Fin (n + 2))).filter fun d ↦ valEmb _ d ∈ T'
    have hT : T.map (valEmb (n + 2)) = T' := by
      ext x
      simp only [T, mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact hd
      · intro hx
        obtain ⟨x1, x2⟩ := x
        have := hT'.1 _ hx
        simp only [isDiag_iff] at this
        exact ⟨(⟨x1, by omega⟩, ⟨x2, by omega⟩), hx, rfl⟩
    refine ⟨T, ?_, hT⟩
    rw [mem_triangulations, ← isTri_map_iff, hT]
    exact hT'

end Polygon

/-- **Triangulations are counted by the Catalan numbers** (Stanley, *Catalan Numbers*,
Theorem 1.5.1, p. 8, and item 1, p. 15). A convex `(n + 2)`-gon has `Cₙ` triangulations. -/
theorem card_triangulations (n : ℕ) :
    Nat.card {T : Finset (Fin (n + 2) × Fin (n + 2)) // Polygon.IsTriangulation (n + 2) T} =
      catalan n := by
  rw [← Polygon.card_triangulations_eq_catalan, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Polygon.mem_triangulations.symm)

end TauCeti
