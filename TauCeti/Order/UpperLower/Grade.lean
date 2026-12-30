/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Grade
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal
import TauCeti.Order.Grade.MaxChain

/-!
# The lattice of lower sets of a finite poset is graded by cardinality

In a partial order `α`, a lower set `J` covers a lower set `I` exactly when `J` is `I` with one
element added (`LowerSet.covBy_iff_exists_insert`), and the added element is then a minimal element
of the complement of `I` (`LowerSet.covBy_iff_exists_minimal`). Equivalently, `I ⋖ J` in
`LowerSet α` exactly when `I ⋖ J` as sets (`LowerSet.coe_covBy_coe`), although the lower sets are
not order-convex among all sets. For a finite `α` the number of elements of a lower set is therefore
a grading of `LowerSet α`: `LowerSet.instGradeMinOrderNat` makes it a `GradeMinOrder ℕ`, with
`grade ℕ I = (I : Set α).ncard` (`LowerSet.grade_eq`). It is the only grading by `ℕ` with `⊥` in
grade zero, by `GradeMinOrder.subsingleton_nat`.

Under this grading a maximal chain `∅ = I₀ ⋖ I₁ ⋖ ⋯ ⋖ Iₙ = α` of lower sets adds the elements of
`α` one at a time, in the order of a linear extension of `α`, so chains of lower sets with
prescribed grades encode linear extensions with prescribed descents.

## Main results

* `LowerSet.coe_covBy_coe`: covering pairs of lower sets are covering pairs of sets.
* `LowerSet.covBy_iff_exists_insert`: `I ⋖ J` exactly when `J = I ∪ {a}` for some `a ∉ I`.
* `LowerSet.covBy_iff_exists_minimal`: `I ⋖ J` exactly when `J = I ∪ {a}` for a minimal element `a`
  of the complement of `I`.
* `LowerSet.covBy_sup_Iic_iff`: `I ⋖ I ⊔ Iic a` exactly when `a` is minimal outside `I`.
* `LowerSet.instGradeMinOrderNat`: the lower sets of a finite poset are graded by cardinality.
* `IsMaxChain.ncard_eq_of_lowerSet`: every maximal chain of lower sets of a poset with `n` elements
  has `n + 1` elements.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.4 (the covers of a lower
  set, and Proposition 3.4.5) and §3.13.
* `LowerSet.covBy_iff_exists_minimal` and `IsMaxChain.ncard_eq_of_lowerSet` are adapted from
  `covBy_iff_exists_minimal_insert` and `isGradedOfRank_lowerSet` in
  `EnumerativeCombinatorics/Poset/Lattice/Distributive.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

namespace LowerSet

variable {α : Type*} [PartialOrder α] {I J : LowerSet α}

/-- A lower set `J` covers a lower set `I` in `LowerSet α` exactly when it does as a set of
elements. -/
@[simp]
theorem coe_covBy_coe : (I : Set α) ⋖ J ↔ I ⋖ J := by
  refine ⟨fun h => ⟨coe_ssubset_coe.1 h.lt, fun K hIK hKJ =>
    h.2 (coe_ssubset_coe.2 hIK) (coe_ssubset_coe.2 hKJ)⟩, fun h => ?_⟩
  -- for `y ∈ J \ I`, the lower set `I ∪ Iic y` lies strictly above `I`, so it is `J`
  have hsup {y : α} (hyJ : y ∈ J) (hyI : y ∉ I) : I ⊔ Iic y = J :=
    (h.eq_or_eq le_sup_left (sup_le h.le (Iic_le.2 hyJ))).resolve_left
      fun he => hyI (he ▸ mem_sup_iff.2 (Or.inr (mem_Iic_iff.2 le_rfl)))
  -- hence any two elements of `J \ I` lie below each other, and are equal
  have hle {x y : α} (hxJ : x ∈ J) (hxI : x ∉ I) (hyJ : y ∈ J) (hyI : y ∉ I) : x ≤ y := by
    rw [← hsup hyJ hyI, mem_sup_iff, mem_Iic_iff] at hxJ
    exact hxJ.resolve_left hxI
  refine ⟨coe_ssubset_coe.2 h.lt, fun K hIK hKJ => ?_⟩
  obtain ⟨y, hyK, hyI⟩ := Set.exists_of_ssubset hIK
  obtain ⟨z, hzJ, hzK⟩ := Set.exists_of_ssubset hKJ
  have hyJ : y ∈ J := hKJ.le hyK
  have hzI : z ∉ I := fun hz => hzK (hIK.le hz)
  exact hzK (le_antisymm (hle hzJ hzI hyJ hyI) (hle hyJ hyI hzJ hzI) ▸ hyK)

/-- A lower set `J` covers a lower set `I` exactly when `J` is obtained from `I` by adding one
element `a ∉ I`. -/
theorem covBy_iff_exists_insert : I ⋖ J ↔ ∃ a ∉ I, insert a (I : Set α) = J := by
  rw [← coe_covBy_coe, Set.covBy_iff_exists_insert]
  simp only [SetLike.mem_coe]

/-- A lower set `J` covers a lower set `I` exactly when `J` is obtained from `I` by adding a minimal
element of the complement of `I`. -/
theorem covBy_iff_exists_minimal :
    I ⋖ J ↔ ∃ a, Minimal (· ∉ I) a ∧ (J : Set α) = insert a (I : Set α) := by
  rw [covBy_iff_exists_insert]
  refine ⟨fun ⟨a, ha, hJ⟩ => ⟨a, ⟨ha, fun b hb hba => ?_⟩, hJ.symm⟩,
    fun ⟨a, ha, hJ⟩ => ⟨a, ha.prop, hJ.symm⟩⟩
  -- `b ≤ a` lies in the lower set `J = I ∪ {a}` but not in `I`, so `b = a`
  have haJ : a ∈ J := SetLike.mem_coe.1 (hJ ▸ Set.mem_insert a _)
  have hbJ : b ∈ insert a (I : Set α) := hJ ▸ SetLike.mem_coe.2 (J.lower hba haJ)
  exact (hbJ.resolve_right hb).ge

/-- Adjoining to a lower set `I` the principal lower set of `a` gives a lower set covering `I`
exactly when `a ∉ I` and every element strictly below `a` lies in `I`, that is, when `a` is a
minimal element of the complement of `I`. -/
theorem covBy_sup_Iic_iff {a : α} : I ⋖ I ⊔ Iic a ↔ a ∉ I ∧ ∀ b < a, b ∈ I := by
  have hmem (b : α) : b ∈ I ⊔ Iic b := Iic_le.1 le_sup_right
  constructor
  · intro h
    have ha : a ∉ I := fun ha => h.lt.not_ge (sup_le le_rfl (Iic_le.2 ha))
    refine ⟨ha, fun b hba => by_contra fun hb => h.2 (c := I ⊔ Iic b) ?_ ?_⟩
    · exact lt_of_le_of_ne le_sup_left fun he => hb (he ▸ hmem b)
    · -- `a` lies in `I ⊔ Iic a` but not in `I ⊔ Iic b`
      refine lt_of_le_of_ne (sup_le_sup_left (Iic_le.2 (mem_Iic_iff.2 hba.le)) I) fun he => ?_
      rcases mem_sup_iff.1 (he ▸ hmem a) with haI | hab
      exacts [ha haI, hba.not_ge (mem_Iic_iff.1 hab)]
  · rintro ⟨ha, hlt⟩
    refine covBy_iff_exists_insert.2 ⟨a, ha, Set.ext fun x => ?_⟩
    simp only [Set.mem_insert_iff, SetLike.mem_coe, mem_sup_iff, mem_Iic_iff]
    exact ⟨fun hx => hx.elim (fun hxa => Or.inr hxa.le) Or.inl,
      fun hx => hx.elim (fun hxI => Or.inr hxI) fun hxa =>
        (eq_or_lt_of_le hxa).imp id (hlt x)⟩

variable [Finite α]

/-- The lower sets of a finite poset are graded by their number of elements. -/
noncomputable instance instGradeMinOrderNat : GradeMinOrder ℕ (LowerSet α) where
  grade I := (I : Set α).ncard
  grade_strictMono _ _ h := Set.ncard_lt_ncard (coe_ssubset_coe.2 h)
  covBy_grade {_ _} h := by
    obtain ⟨a, ha, hJ⟩ := covBy_iff_exists_insert.1 h
    rw [← hJ, Set.ncard_insert_of_notMem ha]
    exact Order.covBy_add_one _
  isMin_grade I hI := by
    rw [hI.eq_bot, coe_bot, Set.ncard_empty]
    exact isMin_bot

/-- The grade of a lower set of a finite poset is its number of elements. -/
@[simp]
theorem grade_eq (I : LowerSet α) : grade ℕ I = (I : Set α).ncard := (rfl)

end LowerSet

/-- The lattice of lower sets of a poset with `n` elements is graded of rank `n`: each of its
maximal chains has `n + 1` elements. -/
theorem IsMaxChain.ncard_eq_of_lowerSet {α : Type*} [PartialOrder α] [Finite α]
    {C : Set (LowerSet α)} (hC : IsMaxChain (· ≤ ·) C) : C.ncard = Nat.card α + 1 := by
  simpa using hC.ncard_eq_grade_add_one (isGreatest_top_iff.2 hC.top_mem)
