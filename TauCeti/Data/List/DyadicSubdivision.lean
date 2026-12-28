/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.Consecutive
public import TauCeti.Data.Real.Dyadic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Ordered subdivisions into standard dyadic intervals

A subdivision records the two endpoints of each interval, in order. Adjacent intervals
meet at a common endpoint. The empty list subdivides a degenerate interval. In other words
(`List.isDyadicSubdivision_iff_isConsecutive`), the intervals are consecutive in the sense of
`List.IsConsecutive` and each of them is a standard dyadic interval.

The key to recovering a binary tree from a subdivision is
`List.IsDyadicSubdivision.exists_eq_append_add_div_two`. Unless the subdivision of a standard
interval is trivial, the midpoint is a boundary between cells. The two sublists determined by
this cut are unique by `List.IsDyadicSubdivision.append_inj`.
-/

public section

namespace List

open Real Set

/-- A subdivision of `[a, b]` into consecutive standard dyadic intervals, from left to right.
The empty subdivision is allowed exactly when `a = b`. -/
def IsDyadicSubdivision : List (ℝ × ℝ) → ℝ → ℝ → Prop
  | [], a, b => a = b
  | I :: L, a, b => a = I.1 ∧ IsDyadicInterval I.1 I.2 ∧ L.IsDyadicSubdivision I.2 b

variable {a b c x : ℝ} {L M : List (ℝ × ℝ)} {I : ℝ × ℝ}

@[simp]
theorem isDyadicSubdivision_nil : IsDyadicSubdivision [] a b ↔ a = b := by
  rw [IsDyadicSubdivision]

@[simp]
theorem isDyadicSubdivision_cons :
    (I :: L).IsDyadicSubdivision a b ↔
      a = I.1 ∧ IsDyadicInterval I.1 I.2 ∧ L.IsDyadicSubdivision I.2 b := by
  rw [IsDyadicSubdivision]

/-- Cutting a subdivision between two cells produces subdivisions with a shared endpoint. -/
theorem isDyadicSubdivision_append :
    (L ++ M).IsDyadicSubdivision a b ↔
      ∃ c, L.IsDyadicSubdivision a c ∧ M.IsDyadicSubdivision c b := by
  induction L generalizing a with
  | nil => simp
  | cons I L ih => simp only [cons_append, isDyadicSubdivision_cons, ih]; grind

/-- A dyadic subdivision of `[a, b]` is a list of standard dyadic intervals that are consecutive
from `a` to `b`. -/
theorem isDyadicSubdivision_iff_isConsecutive :
    L.IsDyadicSubdivision a b ↔ L.IsConsecutive a b ∧ ∀ I ∈ L, IsDyadicInterval I.1 I.2 := by
  induction L generalizing a with
  | nil => simp
  | cons I L ih =>
    simp only [isDyadicSubdivision_cons, isConsecutive_cons, ih, forall_mem_cons]
    grind

namespace IsDyadicSubdivision

/-- The intervals of a dyadic subdivision of `[a, b]` are consecutive from `a` to `b`. -/
theorem isConsecutive (h : L.IsDyadicSubdivision a b) : L.IsConsecutive a b :=
  (isDyadicSubdivision_iff_isConsecutive.mp h).1

theorem append (h : L.IsDyadicSubdivision a b) (h' : M.IsDyadicSubdivision b c) :
    (L ++ M).IsDyadicSubdivision a c :=
  isDyadicSubdivision_append.mpr ⟨b, h, h'⟩

theorem le (h : L.IsDyadicSubdivision a b) : a ≤ b := by
  induction L generalizing a with
  | nil => exact (isDyadicSubdivision_nil.mp h).le
  | cons I L ih =>
    obtain ⟨rfl, hI, hL⟩ := isDyadicSubdivision_cons.mp h
    exact hI.lt.le.trans (ih hL)

theorem lt_iff_ne_nil (h : L.IsDyadicSubdivision a b) : a < b ↔ L ≠ [] := by
  cases L with
  | nil => simp [isDyadicSubdivision_nil.mp h]
  | cons I L =>
    obtain ⟨rfl, hI, hL⟩ := isDyadicSubdivision_cons.mp h
    simp [hI.lt.trans_le hL.le]

theorem isDyadicInterval (h : L.IsDyadicSubdivision a b) (hI : I ∈ L) :
    IsDyadicInterval I.1 I.2 := by
  obtain ⟨P, Q, rfl⟩ := append_of_mem hI
  obtain ⟨_, -, hQ⟩ := isDyadicSubdivision_append.mp h
  exact (isDyadicSubdivision_cons.mp hQ).2.1

/-- Each cell lies between the endpoints of the subdivision. -/
theorem le_fst_and_snd_le (h : L.IsDyadicSubdivision a b) (hI : I ∈ L) :
    a ≤ I.1 ∧ I.2 ≤ b := by
  obtain ⟨P, Q, rfl⟩ := append_of_mem hI
  obtain ⟨c, hP, hQ⟩ := isDyadicSubdivision_append.mp h
  obtain ⟨rfl, -, hQ⟩ := isDyadicSubdivision_cons.mp hQ
  exact ⟨hP.le, hQ.le⟩

/-- The cells of a dyadic subdivision have positive length. -/
theorem fst_lt_snd (h : L.IsDyadicSubdivision a b) (hI : I ∈ L) : I.1 < I.2 :=
  (h.isDyadicInterval hI).lt

/-- The endpoints of each cell lie in the subdivided interval. -/
theorem mem_Icc (h : L.IsDyadicSubdivision a b) (hI : I ∈ L) :
    I.1 ∈ Icc a b ∧ I.2 ∈ Icc a b := by
  obtain ⟨hl, hr⟩ := h.le_fst_and_snd_le hI
  have hlt := (h.fst_lt_snd hI).le
  exact ⟨⟨hl, hlt.trans hr⟩, ⟨hl.trans hlt, hr⟩⟩

/-- The cells of a dyadic subdivision are listed from left to right: each one ends before every
later one starts. -/
theorem pairwise_snd_le_fst (h : L.IsDyadicSubdivision a b) : L.Pairwise fun I J ↦ I.2 ≤ J.1 :=
  h.isConsecutive.pairwise_snd_le_fst fun _ hI ↦ (h.fst_lt_snd hI).le

/-- The left endpoints of the cells of a dyadic subdivision are strictly increasing. -/
theorem pairwise_fst_lt (h : L.IsDyadicSubdivision a b) : (L.map Prod.fst).Pairwise (· < ·) :=
  h.isConsecutive.pairwise_fst_lt fun _ hI ↦ h.fst_lt_snd hI

/-- Every point of a nondegenerate subdivided interval belongs to a cell. -/
theorem exists_mem_Icc (h : L.IsDyadicSubdivision a b) (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ I ∈ L, x ∈ Icc I.1 I.2 := by
  induction L generalizing a with
  | nil => exact (hab.ne (isDyadicSubdivision_nil.mp h)).elim
  | cons I L ih =>
    obtain ⟨rfl, -, hL⟩ := isDyadicSubdivision_cons.mp h
    rcases le_or_gt x I.2 with hi | hi
    · exact ⟨I, mem_cons_self, hx.1, hi⟩
    · obtain ⟨J, hJ, hxJ⟩ := ih hL (hi.trans_le hx.2) ⟨hi.le, hx.2⟩
      exact ⟨J, mem_cons_of_mem _ hJ, hxJ⟩

/-- Two prefixes of a list that subdivide the same interval must coincide. -/
theorem append_inj {P Q : List (ℝ × ℝ)} (h : L.IsDyadicSubdivision a b)
    (h' : M.IsDyadicSubdivision a b) (heq : L ++ P = M ++ Q) : L = M ∧ P = Q := by
  induction L generalizing a M with
  | nil =>
    have hM : M = [] := by
      by_contra hn
      exact (h'.lt_iff_ne_nil.mpr hn).ne (isDyadicSubdivision_nil.mp h)
    subst M
    exact ⟨rfl, heq⟩
  | cons I L ih =>
    cases M with
    | nil =>
      exact ((h.lt_iff_ne_nil.mpr (cons_ne_nil _ _)).ne (isDyadicSubdivision_nil.mp h')).elim
    | cons J M =>
      simp only [cons_append, cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨rfl, rfl⟩ := ih (isDyadicSubdivision_cons.mp h).2.2
        (isDyadicSubdivision_cons.mp h').2.2 htail
      exact ⟨rfl, rfl⟩

/-- A point outside all cell interiors cuts the subdivision into a prefix and a suffix. -/
theorem exists_eq_append_of_forall_le_or_le (h : L.IsDyadicSubdivision a b) (hx : x ∈ Icc a b)
    (hcut : ∀ I ∈ L, I.2 ≤ x ∨ x ≤ I.1) :
    ∃ P Q, L = P ++ Q ∧ IsDyadicSubdivision P a x ∧ IsDyadicSubdivision Q x b := by
  induction L generalizing a with
  | nil =>
    have hax := le_antisymm hx.1 (hx.2.trans_eq (isDyadicSubdivision_nil.mp h).symm)
    exact ⟨[], [], rfl, isDyadicSubdivision_nil.mpr hax, hax ▸ h⟩
  | cons I L ih =>
    obtain ⟨rfl, hI, hL⟩ := isDyadicSubdivision_cons.mp h
    rcases hcut I mem_cons_self with hi | hi
    · obtain ⟨P, Q, rfl, hP, hQ⟩ :=
        ih hL ⟨hi, hx.2⟩ fun J hJ => hcut J (mem_cons_of_mem _ hJ)
      exact ⟨I :: P, Q, rfl, isDyadicSubdivision_cons.mpr ⟨rfl, hI, hP⟩, hQ⟩
    · obtain rfl := le_antisymm hi hx.1
      exact ⟨[], _, rfl, isDyadicSubdivision_nil.mpr rfl, h⟩

/-- In a subdivision with at least two cells, each is shorter than the whole interval. -/
theorem sub_lt_sub_of_one_lt_length_of_mem (h : L.IsDyadicSubdivision a b)
    (hlen : 1 < L.length) (hI : I ∈ L) : I.2 - I.1 < b - a := by
  cases L with
  | nil => simp at hI
  | cons J L =>
    obtain ⟨rfl, hJ, hL⟩ := isDyadicSubdivision_cons.mp h
    rcases mem_cons.mp hI with rfl | hI
    · have hne : L ≠ [] := by rintro rfl; simp at hlen
      linarith [hL.lt_iff_ne_nil.mpr hne]
    · obtain ⟨hl, hr⟩ := hL.le_fst_and_snd_le hI
      linarith [hJ.lt]

/-- Every nontrivial subdivision of a standard dyadic interval splits at its midpoint. -/
theorem exists_eq_append_add_div_two (h : L.IsDyadicSubdivision a b)
    (hab : IsDyadicInterval a b) (hlen : 1 < L.length) :
    ∃ P Q, L = P ++ Q ∧ IsDyadicSubdivision P a ((a + b) / 2) ∧
      IsDyadicSubdivision Q ((a + b) / 2) b :=
  h.exists_eq_append_of_forall_le_or_le ⟨hab.halves.1.lt.le, hab.halves.2.lt.le⟩ fun _ hI =>
    hab.le_add_div_two_or_add_div_two_le (h.isDyadicInterval hI)
      (h.sub_lt_sub_of_one_lt_length_of_mem hlen hI)

end IsDyadicSubdivision

end List
