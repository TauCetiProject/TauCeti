/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.Order.Cover
import Mathlib.Order.Minimal

/-!
# Interval covers of a nerve

A simplex belongs to the union of the nerves of a family of intervals exactly when
some interval contains both endpoints. For an edge outside this union, a finite chain
of overlapping intervals covering every vertex gives a pivot by taking the meet with
the upper endpoint of the last interval containing the source.
-/

@[expose] public section

open Simplicial Opposite

universe u v

namespace CategoryTheory.nerve

variable {P : Type u} {I : Type v}

section

variable [Preorder P]

/-- The subcomplex consisting of simplices lying entirely inside one interval. -/
def intervalCover (l r : I → P) : (nerve P).Subcomplex where
  obj n := {s | ∃ i, ∀ j : Fin (n.unop.len + 1), l i ≤ s.obj j ∧ s.obj j ≤ r i}
  map θ := by
    rintro s ⟨i, hi⟩
    exact ⟨i, fun j ↦ hi (θ.unop.toOrderHom j)⟩

/-- Membership can be tested at the two endpoints. -/
lemma mem_intervalCover_iff {l r : I → P} {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∈ (intervalCover l r).obj (op ⦋n⦌) ↔ ∃ i, l i ≤ s.obj 0 ∧ s.obj (Fin.last n) ≤ r i := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (hi 0).1, (hi (Fin.last n)).2⟩
  · rintro ⟨i, h₀, h₁⟩
    exact ⟨i, fun j ↦ ⟨h₀.trans (s.map (homOfLE (Fin.zero_le j))).le,
      (s.map (homOfLE (Fin.le_last j))).le.trans h₁⟩⟩

end

variable [SemilatticeInf P] [LinearOrder I] [Finite I] {l r : I → P}

/-- A missing edge admits a pivot if consecutive intervals overlap and their union covers
the vertices. Meeting with the pivot preserves strict inequality above the source. -/
theorem exists_inf_pivot_of_intervalCover_of_covBy (hl : Monotone l) (hr : Monotone r)
    (hcross : ∀ i j, i ⋖ j → l j ≤ r i) (hcover : ∀ x, ∃ i, l i ≤ x ∧ x ≤ r i)
    {x y : P} (hxy : x ≤ y) (h : ¬ ∃ i, l i ≤ x ∧ y ≤ r i) :
    ∃ p : P, p < y ∧ ∀ z : P, x < z → z ≤ y → x < z ⊓ p := by
  obtain ⟨i, ⟨hi, hxi⟩, hmax⟩ :=
    exists_maximal_of_wellFoundedGT (fun i ↦ l i ≤ x ∧ x ≤ r i) (hcover x)
  have hy : ¬ y ≤ r i := fun he ↦ h ⟨i, hi, he⟩
  obtain ⟨a, -, hya⟩ := hcover y
  have hia : i < a := lt_of_not_ge fun h' ↦ hy (hya.trans (hr h'))
  obtain ⟨j, hij⟩ := exists_covBy_of_wellFoundedLT (not_isMax_iff.mpr ⟨a, hia⟩)
  have hj : ¬ l j ≤ x := fun h' ↦ hij.lt.not_ge (hmax ⟨h', hxi.trans (hr hij.le)⟩ hij.le)
  refine ⟨y ⊓ r i, inf_lt_left.mpr hy, fun z hxz hzy ↦ ?_⟩
  refine lt_of_le_not_ge (le_inf hxz.le (le_inf hxy hxi)) fun he ↦ ?_
  obtain ⟨k, hk, hzk⟩ := hcover z
  rcases le_or_gt k i with hki | hik
  · exact hxz.not_ge ((le_inf le_rfl (le_inf hzy (hzk.trans (hr hki)))).trans he)
  · have hjz := (hl (hij.ge_of_gt hik)).trans hk
    exact hj ((le_inf hjz (le_inf (hjz.trans hzy) (hcross i j hij))).trans he)

/-- A missing edge admits a pivot for a finite monotone family of pairwise overlapping
intervals covering every vertex. -/
theorem exists_inf_pivot_of_intervalCover (hl : Monotone l) (hr : Monotone r)
    (hcross : ∀ i j, i < j → l j ≤ r i) (hcover : ∀ x, ∃ i, l i ≤ x ∧ x ≤ r i)
    {x y : P} (hxy : x ≤ y) (h : ¬ ∃ i, l i ≤ x ∧ y ≤ r i) :
    ∃ p : P, p < y ∧ ∀ z : P, x < z → z ≤ y → x < z ⊓ p :=
  exists_inf_pivot_of_intervalCover_of_covBy hl hr (fun i j hij ↦ hcross i j hij.lt) hcover hxy h

end CategoryTheory.nerve
