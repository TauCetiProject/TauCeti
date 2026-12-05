/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Long
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Short

/-!
# Uniform index for symplectic root one-parameter subgroups

For an arbitrary commutative ring `R` (including the zero ring, with no nontriviality, rank, or
characteristic hypothesis) and `m : ℕ`, this file defines
`TauCeti.GLSymplecticFin.RootSubgroupIndex`, an extensional index unifying all five families of
long- and short-root one-parameter subgroups of `TauCeti.GLSymplecticFin m R`.

The long- and short-root one-parameter subgroups are constructed in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Long` and
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Short`; the scheme-level
root-subgroup morphisms live in `TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic`.

## Main declarations

* `TauCeti.GLSymplecticFin.RootSubgroupIndex`: a uniform index for all long- and short-root
  one-parameter subgroups.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.short`: the canonical root index for a short-root
  family and two distinct indices.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.hom`: the matrix one-parameter subgroup selected by a
  symplectic root index.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.map_hom_apply`: naturality of root one-parameter
  subgroups under change of coefficients.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_injective`: every symplectic root one-parameter
  subgroup is injective.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10(c), where `Sp₂ₙ` is introduced as the subgroup
  of `GL₂ₙ` preserving a nondegenerate alternating form.
-/

public section

namespace TauCeti.GLSymplecticFin

universe u v

/-- An extensional index for the root one-parameter subgroups of the standard symplectic group.

Difference roots retain their ordered pair of indices. The symmetric positive- and negative-sum
roots store their indices in increasing order, so each root has only one index. -/
inductive RootSubgroupIndex (m : ℕ)
  | positiveLong (i : Fin m)
  | negativeLong (i : Fin m)
  | difference (i j : Fin m) (hij : i ≠ j)
  | positiveSum (i j : Fin m) (hij : i < j)
  | negativeSum (i j : Fin m) (hij : i < j)

/-- There are no root subgroups for `m = 0`. -/
instance instIsEmptyRootSubgroupIndexZero : IsEmpty (RootSubgroupIndex 0) :=
  ⟨fun i => by cases i <;> exact Fin.elim0 ‹_›⟩

namespace RootSubgroupIndex

variable {m : ℕ}

/-- The canonical root index for a short-root family and two distinct indices. Sum roots are
normalized to increasing index order. -/
def short (family : ShortRootFamily) (i j : Fin m) (hij : i ≠ j) :
    RootSubgroupIndex m :=
  match family with
  | .difference => .difference i j hij
  | .positiveSum =>
      if h : i < j then .positiveSum i j h
      else .positiveSum j i (lt_of_le_of_ne (le_of_not_gt h) hij.symm)
  | .negativeSum =>
      if h : i < j then .negativeSum i j h
      else .negativeSum j i (lt_of_le_of_ne (le_of_not_gt h) hij.symm)

/-- The canonical short-root index leaves a difference root ordered. -/
@[simp]
theorem short_difference (i j : Fin m) (hij : i ≠ j) :
    short .difference i j hij = .difference i j hij := by
  rw [short]

/-- Increasing indices are already the canonical order for a positive sum root. -/
@[simp]
theorem short_positiveSum_of_lt (i j : Fin m) (hij : i < j) :
    short .positiveSum i j hij.ne = .positiveSum i j hij := by
  rw [short]
  simp only [hij, ↓reduceDIte]

/-- Increasing indices are already the canonical order for a negative sum root. -/
@[simp]
theorem short_negativeSum_of_lt (i j : Fin m) (hij : i < j) :
    short .negativeSum i j hij.ne = .negativeSum i j hij := by
  rw [short]
  simp only [hij, ↓reduceDIte]

/-- Swapping the inputs gives the same canonical positive-sum root index. -/
theorem short_positiveSum_swap (i j : Fin m) (hij : i ≠ j) :
    short .positiveSum i j hij = short .positiveSum j i hij.symm := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [short, h, not_lt_of_ge h.le]
  · simp [short, h, not_lt_of_ge h.le]

/-- Swapping the inputs gives the same canonical negative-sum root index. -/
theorem short_negativeSum_swap (i j : Fin m) (hij : i ≠ j) :
    short .negativeSum i j hij = short .negativeSum j i hij.symm := by
  rcases lt_or_gt_of_ne hij with h | h
  · simp [short, h, not_lt_of_ge h.le]
  · simp [short, h, not_lt_of_ge h.le]


variable {R : Type u} [CommRing R]

/-- The matrix one-parameter subgroup selected by a symplectic root index. -/
def hom (root : RootSubgroupIndex m) : Multiplicative R →* GLSymplecticFin m R :=
  match root with
  | positiveLong i => positiveLongRootTransvectionHom i
  | negativeLong i => negativeLongRootTransvectionHom i
  | difference _ _ hij => differenceShortRootHom hij
  | positiveSum _ _ hij => positiveSumShortRootHom hij.ne
  | negativeSum _ _ hij => negativeSumShortRootHom hij.ne

/-- The positive-long constructor selects the positive long-root homomorphism. -/
@[simp]
theorem hom_positiveLong (i : Fin m) :
    (RootSubgroupIndex.positiveLong i).hom (R := R) = positiveLongRootTransvectionHom i := by
  rw [hom]

/-- The negative-long constructor selects the negative long-root homomorphism. -/
@[simp]
theorem hom_negativeLong (i : Fin m) :
    (RootSubgroupIndex.negativeLong i).hom (R := R) = negativeLongRootTransvectionHom i := by
  rw [hom]

/-- The difference-root constructor selects the corresponding difference-root homomorphism. -/
@[simp]
theorem hom_difference (i j : Fin m) (hij : i ≠ j) :
    (RootSubgroupIndex.difference i j hij).hom (R := R) = differenceShortRootHom hij := by
  rw [hom]

/-- The positive-sum constructor selects the corresponding positive-sum homomorphism. -/
@[simp]
theorem hom_positiveSum (i j : Fin m) (hij : i < j) :
    (RootSubgroupIndex.positiveSum i j hij).hom (R := R) =
      positiveSumShortRootHom hij.ne := by
  rw [hom]

/-- The negative-sum constructor selects the corresponding negative-sum homomorphism. -/
@[simp]
theorem hom_negativeSum (i j : Fin m) (hij : i < j) :
    (RootSubgroupIndex.negativeSum i j hij).hom (R := R) =
      negativeSumShortRootHom hij.ne := by
  rw [hom]

/-- The short constructor selects its family's short-root homomorphism. -/
@[simp]
theorem hom_short (family : ShortRootFamily) (i j : Fin m) (hij : i ≠ j) :
    (RootSubgroupIndex.short family i j hij).hom (R := R) = family.hom hij := by
  cases family with
  | difference => rw [short_difference, hom_difference, ShortRootFamily.hom_difference]
  | positiveSum =>
      rw [short]
      split
      · rw [hom_positiveSum, ShortRootFamily.hom_positiveSum]
      · rw [hom_positiveSum, ShortRootFamily.hom_positiveSum]
        exact (positiveSumShortRootHom_swap (R := R) hij).symm
  | negativeSum =>
      rw [short]
      split
      · rw [hom_negativeSum, ShortRootFamily.hom_negativeSum]
      · rw [hom_negativeSum, ShortRootFamily.hom_negativeSum]
        exact (negativeSumShortRootHom_swap (R := R) hij).symm

/-- Evaluating any root one-parameter subgroup commutes with change of coefficients. -/
@[simp]
theorem map_hom_apply {S : Type v} [CommRing S] (root : RootSubgroupIndex m)
    (f : R →+* S) (c : Multiplicative R) :
    GLSymplecticFin.map m R f (root.hom c) =
      root.hom (Multiplicative.ofAdd (f c.toAdd)) := by
  cases root with
  | positiveLong i => simp [hom]
  | negativeLong i => simp [hom]
  | difference i j hij => simp [hom]
  | positiveSum i j hij => simp [hom]
  | negativeSum i j hij => simp [hom]

/-- Every symplectic root one-parameter subgroup is injective. -/
theorem hom_injective (root : RootSubgroupIndex m) :
    Function.Injective (root.hom (R := R)) := by
  intro c d h
  cases root with
  | positiveLong i =>
      apply Multiplicative.toAdd.injective
      apply positiveLongRootTransvectionUnit_injective i
      simpa only [hom, positiveLongRootTransvectionHom_apply] using h
  | negativeLong i =>
      apply Multiplicative.toAdd.injective
      apply negativeLongRootTransvectionUnit_injective i
      simpa only [hom, negativeLongRootTransvectionHom_apply] using h
  | difference i j hij =>
      exact (ShortRootFamily.difference).hom_injective hij
        (by simpa only [hom_difference, ShortRootFamily.hom_difference] using h)
  | positiveSum i j hij =>
      exact (ShortRootFamily.positiveSum).hom_injective hij.ne
        (by simpa only [hom_positiveSum, ShortRootFamily.hom_positiveSum] using h)
  | negativeSum i j hij =>
      exact (ShortRootFamily.negativeSum).hom_injective hij.ne
        (by simpa only [hom_negativeSum, ShortRootFamily.hom_negativeSum] using h)

end RootSubgroupIndex

end TauCeti.GLSymplecticFin
