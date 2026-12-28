/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import TauCeti.Order.Grade
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Data.Nat.Cast.Order.Basic
import TauCeti.Order.Grade.Covers
import TauCeti.Order.ModularLattice.Cover

/-!
# Rank criteria for semimodular and modular lattices

Let `L` be a lattice graded by `ℕ`, with grade `ρ`. Then `L` is upper modular exactly when `ρ` is
submodular, `ρ (a ⊔ b) + ρ (a ⊓ b) ≤ ρ a + ρ b`; it is lower modular exactly when the reverse
inequality holds, and modular exactly when equality holds. No finiteness of `L` is needed for
these criteria. The two inequalities need only weak upper, respectively weak lower, modularity,
which is equivalent to the strong form in an `ℕ`-graded lattice.

Finite semimodular lattices have such a grading, and weak semimodularity suffices for this. For a
weakly lower modular lattice it is constructed from the height, and for a weakly upper modular
lattice as the coheight of the least element minus the coheight. Both constructions work more
generally under chain conditions.

## Main results

* `TauCeti.isUpperModularLattice_iff_isSubmodular_grade`,
  `TauCeti.isLowerModularLattice_iff_grade_add_grade_le`,
  `TauCeti.isModularLattice_iff_grade_sup_add_grade_inf_eq`: the rank criteria.
* `TauCeti.isUpperModularLattice_of_gradeOrder`, `TauCeti.isLowerModularLattice_of_gradeOrder`: an
  `ℕ`-graded weakly upper (lower) modular lattice is upper (lower) modular.
* `StrictMono.isModularLattice`: a lattice with a strictly monotone function `f` satisfying
  `f (a ⊔ b) + f (a ⊓ b) = f a + f b` is modular.
* `TauCeti.nonempty_gradeMinOrder_of_isWeakUpperModularLattice`,
  `TauCeti.nonempty_gradeMinOrder_of_isWeakLowerModularLattice`: weakly upper and weakly lower
  modular lattices with chain conditions are graded.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, §3.3: Proposition 3.3.2 (upper semimodular lattices) and equation (3.6) (modular lattices).
* Colin Defant's Lean formalization in AxiomMath/EnumerativeCombinatorics (Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/Lattice/Basic.lean`. The grading of an upper modular lattice
  follows its `IsWeakUpperModularLattice.exists_isGradedOfRank_of_finite`, and the rank criteria
  follow its `posetRank_inf_add_posetRank_sup_le_of_isWeakUpperModularLattice`,
  `covBy_sup_of_posetRank_inf_add_posetRank_sup_le`, `sup_inf_eq_of_isWeakModular` and
  `isWeakModular_iff_exists_isGradedOfRank_and_posetRank_add_eq`.
-/

public section

variable {L : Type*} [Lattice L]

/-- A lattice is modular if it has a strictly monotone function `f`, with values in a type with a
right cancellative addition, such that `f (a ⊔ b) + f (a ⊓ b) = f a + f b` for all `a` and `b`. -/
theorem StrictMono.isModularLattice {M : Type*} [Add M] [IsRightCancelAdd M]
    [Preorder M] {f : L → M} (hf : StrictMono f)
    (h : ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b) : IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  have hle : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  refine (hle.eq_of_not_lt fun hlt ↦ (hf hlt).ne (add_right_cancel (b := f y) ?_)).ge
  -- The two sides have the same join and the same meet with `y`.
  have hsup : x ⊔ y ⊓ z ⊔ y = (x ⊔ y) ⊓ z ⊔ y :=
    le_antisymm (sup_le_sup_right hle y)
      (sup_le (inf_le_left.trans (sup_le_sup_right le_sup_left y)) le_sup_right)
  have hinf : (x ⊔ y ⊓ z) ⊓ y = (x ⊔ y) ⊓ z ⊓ y :=
    le_antisymm (inf_le_inf_right y hle)
      (le_inf ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans le_sup_right)
        inf_le_right)
  rw [← h, hsup, hinf, h]

namespace TauCeti

section Criteria

variable [GradeOrder ℕ L]

/-- An `ℕ`-graded weakly upper modular lattice is upper modular. -/
theorem isUpperModularLattice_of_gradeOrder [IsWeakUpperModularLattice L] :
    IsUpperModularLattice L :=
  isUpperModularLattice_of_reflTransGen_covBy fun _ _ ↦ reflTransGen_covBy_of_le

/-- An `ℕ`-graded weakly lower modular lattice is lower modular. -/
theorem isLowerModularLattice_of_gradeOrder [IsWeakLowerModularLattice L] :
    IsLowerModularLattice L :=
  isLowerModularLattice_of_reflTransGen_covBy fun _ _ ↦ reflTransGen_covBy_of_le

/-- The grade of an `ℕ`-graded weakly upper modular lattice is submodular. -/
theorem isSubmodular_grade [IsWeakUpperModularLattice L] : IsSubmodular (grade ℕ : L → ℕ) := by
  have : IsUpperModularLattice L := isUpperModularLattice_of_gradeOrder
  refine (isSubmodular_def _).2 fun a b ↦ ?_
  have h := apply_add_grade_le_of_forall_covBy (f := fun x : L ↦ grade ℕ (x ⊔ b))
    (fun _ _ hxy ↦ (hxy.wcovBy.sup_right b).grade_le_add_one) (inf_le_left : a ⊓ b ≤ a)
  rwa [sup_eq_right.2 (inf_le_right : a ⊓ b ≤ b), add_comm (grade ℕ b)] at h

/-- The grade of an `ℕ`-graded weakly lower modular lattice is supermodular. -/
theorem grade_add_grade_le_grade_sup_add_grade_inf [IsWeakLowerModularLattice L] (a b : L) :
    grade ℕ a + grade ℕ b ≤ grade ℕ (a ⊔ b) + grade ℕ (a ⊓ b) := by
  have : IsLowerModularLattice L := isLowerModularLattice_of_gradeOrder
  have h := apply_add_grade_le_of_forall_covBy (f := fun x : L ↦ grade ℕ (x ⊓ a))
    (fun _ _ hxy ↦ (hxy.wcovBy.inf_right a).grade_le_add_one) (le_sup_right : b ≤ a ⊔ b)
  rwa [inf_eq_right.2 (le_sup_left : a ≤ a ⊔ b), inf_comm b, add_comm (grade ℕ (a ⊓ b))] at h

/-- The grades of the join and the meet of two elements of an `ℕ`-graded modular lattice add up to
the sum of their grades. -/
theorem grade_sup_add_grade_inf_eq [IsModularLattice L] (a b : L) :
    grade ℕ (a ⊔ b) + grade ℕ (a ⊓ b) = grade ℕ a + grade ℕ b :=
  (isSubmodular_grade.apply a b).antisymm (grade_add_grade_le_grade_sup_add_grade_inf a b)

/-- **Rank criterion for upper modular lattices**: an `ℕ`-graded lattice is upper modular exactly
when its grade is submodular. -/
theorem isUpperModularLattice_iff_isSubmodular_grade :
    IsUpperModularLattice L ↔ IsSubmodular (grade ℕ : L → ℕ) := by
  refine ⟨fun _ ↦ isSubmodular_grade, fun h ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  have hlt : b < a ⊔ b := right_lt_sup.2 (inf_lt_left.1 hab.lt)
  have hgrade := hab.grade_eq_add_one
  have hsub := h.apply a b
  have := grade_strictMono (𝕆 := ℕ) hlt
  exact covBy_iff_lt_covBy_grade.2 ⟨hlt, Nat.covBy_iff_add_one_eq.2 (by omega)⟩

/-- **Rank criterion for lower modular lattices**: an `ℕ`-graded lattice is lower modular exactly
when its grade is supermodular. -/
theorem isLowerModularLattice_iff_grade_add_grade_le :
    IsLowerModularLattice L ↔
      ∀ a b : L, grade ℕ a + grade ℕ b ≤ grade ℕ (a ⊔ b) + grade ℕ (a ⊓ b) := by
  refine ⟨fun _ ↦ grade_add_grade_le_grade_sup_add_grade_inf, fun h ↦ ⟨fun {a b} hab ↦ ?_⟩⟩
  have hlt : a ⊓ b < b := inf_lt_right.2 (left_lt_sup.1 hab.lt)
  have hgrade := hab.grade_eq_add_one
  have hsup := h a b
  have := grade_strictMono (𝕆 := ℕ) hlt
  exact covBy_iff_lt_covBy_grade.2 ⟨hlt, Nat.covBy_iff_add_one_eq.2 (by omega)⟩

/-- **Rank criterion for modular lattices**: an `ℕ`-graded lattice is modular exactly when the
grades of the join and the meet of any two elements add up to the sum of their grades. -/
theorem isModularLattice_iff_grade_sup_add_grade_inf_eq :
    IsModularLattice L ↔
      ∀ a b : L, grade ℕ (a ⊔ b) + grade ℕ (a ⊓ b) = grade ℕ a + grade ℕ b :=
  ⟨fun _ ↦ grade_sup_add_grade_inf_eq, grade_strictMono.isModularLattice⟩

end Criteria

/-- A strongly coatomic weakly lower modular lattice with the descending chain condition, for
instance a finite one, has a grading by `ℕ` in which minimal elements have grade zero. -/
theorem nonempty_gradeMinOrder_of_isWeakLowerModularLattice [IsWeakLowerModularLattice L]
    [WellFoundedLT L] [IsStronglyCoatomic L] : Nonempty (GradeMinOrder ℕ L) := by
  -- The grade is the height, which is finite because every nonminimal element covers another one.
  have hfin (a : L) : Order.height a < ⊤ := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      by_cases ha : IsMin a
      · simp [Order.height_eq_zero.2 ha]
      · obtain ⟨b, hb⟩ := not_isMin_iff.1 ha
        obtain ⟨c, -, hca⟩ := exists_le_covBy_of_lt hb
        rw [hca.height_eq_add_one]
        exact ENat.add_lt_top.2 ⟨ih c hca.lt, ENat.one_lt_top⟩
  choose ρ hρ using fun a : L ↦ ENat.ne_top_iff_exists.1 (hfin a).ne
  refine ⟨{ grade := ρ, grade_strictMono := fun a b hab ↦ ?_, covBy_grade := fun a b hab ↦ ?_,
            isMin_grade := fun a ha ↦ ?_ }⟩
  · have := Order.height_strictMono hab (hfin a)
    rwa [← hρ, ← hρ, Nat.cast_lt] at this
  · have := hab.height_eq_add_one
    rw [← hρ, ← hρ] at this
    exact Nat.covBy_iff_add_one_eq.2 (mod_cast this.symm)
  · have := Order.height_eq_zero.2 ha
    rw [← hρ, Nat.cast_eq_zero] at this
    exact isMin_iff_eq_bot.2 this

/-- A weakly upper modular lattice with both chain conditions, for instance a finite one, has a
grading by `ℕ` in which minimal elements have grade zero. -/
theorem nonempty_gradeMinOrder_of_isWeakUpperModularLattice [IsWeakUpperModularLattice L]
    [WellFoundedLT L] [WellFoundedGT L] : Nonempty (GradeMinOrder ℕ L) := by
  cases isEmpty_or_nonempty L
  · exact ⟨{ grade := isEmptyElim, grade_strictMono := isEmptyElim, covBy_grade := isEmptyElim,
             isMin_grade := isEmptyElim }⟩
  -- The grade of `a` is `c m - c a`, for `m` the least element and `c` a grading of the dual.
  obtain ⟨m, hm⟩ := WellFoundedLT.exists_minimal ‹_› (Set.univ : Set L) Set.univ_nonempty
  have hbot : IsBot m := (minimal_true.1 (by simpa using hm)).isBot
  obtain ⟨_⟩ := nonempty_gradeMinOrder_of_isWeakLowerModularLattice (L := Lᵒᵈ)
  let c (a : L) : ℕ := grade ℕ (OrderDual.toDual a)
  have hle (a : L) : c a ≤ c m := grade_mono (OrderDual.toDual_le_toDual.2 (hbot a))
  refine ⟨{ grade := fun a ↦ c m - c a, grade_strictMono := fun a b hab ↦ ?_,
            covBy_grade := fun a b hab ↦ ?_, isMin_grade := fun a ha ↦ ?_ }⟩
  · have hlt : c b < c a := grade_strictMono (OrderDual.toDual_lt_toDual.2 hab)
    exact Nat.sub_lt_sub_left (hlt.trans_le (hle a)) hlt
  · have hcov : c a = c b + 1 := hab.toDual.grade_eq_add_one
    have := hle a
    exact Nat.covBy_iff_add_one_eq.2 (by omega)
  · obtain rfl : m = a := (hbot a).antisymm (ha (hbot a))
    exact isMin_iff_eq_bot.2 (Nat.sub_self _)

end TauCeti
