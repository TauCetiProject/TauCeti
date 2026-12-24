/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LatticeIntervals
import Mathlib.Order.Zorn
import TauCeti.Order.Chain

/-!
# Grades along a flag

In an order graded by `ℕ`, a flag has exactly one element of each grade between the grades of two of
its elements. In particular a flag of a closed interval `[a, b]` with `a ≤ b` has exactly one
element of each grade between those of `a` and `b`, and the interval has elements of all these
grades.

## Main results

* `Flag.exists_mem_grade_eq`, `Flag.injOn_grade`: a flag has an element of each intermediate grade,
  and distinct elements of a flag have distinct grades.
* `Flag.existsUnique_mem_Icc_grade_eq`: the form for flags of a closed interval.
* `TauCeti.exists_mem_Icc_grade_eq`: a closed interval has an element of each intermediate grade.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18.
* `Flag.existsUnique_mem_Icc_grade_eq` corresponds to
  `IsBinomialPoset.existsUnique_intervalLength_eq` in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of
  `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Set

variable {α : Type*} [PartialOrder α]

namespace Flag

/-- Distinct elements of a flag have distinct grades. -/
theorem injOn_grade {𝕆 : Type*} [Preorder 𝕆] [GradeOrder 𝕆 α] (F : Flag α) :
    (F : Set α).InjOn (grade 𝕆) :=
  F.chain_le.injOn_of_strictMonoOn (grade_strictMono.strictMonoOn _)

variable [GradeOrder ℕ α]

/-- A flag of an order graded by `ℕ` has an element of every grade between the grades of two of its
elements. -/
theorem exists_mem_grade_eq (F : Flag α) {a b : α} (ha : a ∈ F) (hb : b ∈ F) {k : ℕ}
    (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) : ∃ c ∈ F, grade ℕ c = k := by
  rcases F.le_or_le ha hb with hab | hba
  · have hmaps : MapsTo (grade ℕ) (↑F ∩ Icc a b) (Icc (grade ℕ a) (grade ℕ b)) :=
      fun c hc ↦ ⟨grade_mono hc.2.1, grade_mono hc.2.2⟩
    have hfin := (finite_Icc _ _).of_injOn hmaps (F.injOn_grade.mono inter_subset_left)
    -- An element of `F` strictly between two elements of `F ∩ [a, b]` also lies in `[a, b]`.
    have hsat : ∀ x ∈ hfin.toFinset, ∀ y ∈ hfin.toFinset, x < y →
        (∀ z ∈ hfin.toFinset, x < z → ¬z < y) → x ⋖ y := by
      simp only [hfin.mem_toFinset]
      intro x hx y hy hxy hbtw
      refine (Flag.coe_covBy_coe (s := F) (a := ⟨x, hx.1⟩) (b := ⟨y, hy.1⟩)).2
        ⟨hxy, fun z hxz hzy ↦ ?_⟩
      rw [← Subtype.coe_lt_coe] at hxz hzy
      exact hbtw z ⟨z.property, hx.2.1.trans hxz.le, hzy.le.trans hy.2.2⟩ hxz hzy
    obtain ⟨c, hc, hck⟩ := Finset.exists_mem_grade_eq_of_covBy hsat
      (hfin.mem_toFinset.2 ⟨ha, left_mem_Icc.2 hab⟩) (hfin.mem_toFinset.2 ⟨hb, right_mem_Icc.2 hab⟩)
      hab hak hkb
    exact ⟨c, (hfin.mem_toFinset.1 hc).1, hck⟩
  · exact ⟨a, ha, hak.antisymm (hkb.trans (grade_mono hba))⟩

/-- For `a ≤ b` in an order graded by `ℕ`, a flag of `[a, b]` has exactly one element of each grade
between the grades of `a` and `b`. -/
theorem existsUnique_mem_Icc_grade_eq {a b : α} (hab : a ≤ b) (F : Flag (Icc a b)) {k : ℕ}
    (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) : ∃! u, u ∈ F ∧ grade ℕ (u : α) = k := by
  let : GradeOrder ℕ (Icc a b) := .liftRight Subtype.val (Subtype.val_strictMono _) fun x y h ↦
    (OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Icc a b))
      (by simpa [← mem_Icc] using ordConnected_Icc)).2 h
  -- The interval is graded by the restriction of the grade of `α`.
  have hgrade (x : Icc a b) : grade ℕ (x : α) = grade ℕ x := rfl
  have : Fact (a ≤ b) := ⟨hab⟩
  obtain ⟨u, hu, huk⟩ := F.exists_mem_grade_eq (k := k) F.bot_mem F.top_mem
    (by rwa [← hgrade, Icc.coe_bot]) (by rwa [← hgrade, Icc.coe_top])
  simp only [hgrade]
  exact ⟨u, ⟨hu, huk⟩, fun v hv ↦ F.injOn_grade hv.1 hu (hv.2.trans huk.symm)⟩

end Flag

/-- For `a ≤ b` in an order graded by `ℕ`, the interval `[a, b]` has an element of each grade
between the grades of `a` and `b`. -/
theorem TauCeti.exists_mem_Icc_grade_eq [GradeOrder ℕ α] {a b : α} (hab : a ≤ b) {k : ℕ}
    (hak : grade ℕ a ≤ k) (hkb : k ≤ grade ℕ b) : ∃ u ∈ Icc a b, grade ℕ u = k := by
  obtain ⟨F⟩ : Nonempty (Flag (Icc a b)) := inferInstance
  obtain ⟨u, ⟨-, hu⟩, -⟩ := F.existsUnique_mem_Icc_grade_eq hab hak hkb
  exact ⟨u, u.property, hu⟩
