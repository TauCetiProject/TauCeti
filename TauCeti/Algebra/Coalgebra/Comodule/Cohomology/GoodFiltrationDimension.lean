/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Functor
public import TauCeti.Data.ENat.LeastBound

/-!
# Good filtration dimension relative to a family of comodules

For a bialgebra over a commutative ring, `ComoduleCat.goodFiltrationDimension` measures
the degrees of nonvanishing cohomology after tensoring by each member of a family.
For the coordinate algebra of a split reductive group over a field, take the induced
modules indexed by dominant weights. The tensor factors occur in reverse order, which
is equivalent by symmetry for a commutative coordinate algebra.

* `goodFiltrationDimension_eq_of_iso` transports the dimension along an isomorphism.
* `goodFiltrationDimension_le_iff_tensorRight` and
  `goodFiltrationDimension_eq_zero_iff_tensorRight` give the criteria with the family
  member on the right.

* `goodFiltrationDimension_le_iff`, `goodFiltrationDimension_eq_zero_iff` and
  `goodFiltrationDimension_eq_top_iff` characterize finite bounds, zero and infinity.
* For a short exact sequence, with the bialgebra and each family member flat over the base,
  `goodFiltrationDimension_X₁_le`, `goodFiltrationDimension_X₂_le` and
  `goodFiltrationDimension_X₃_le` bound each term in terms of the other two.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §VIII.5.1,
  p. 294, for the definition with the family of induced modules.
-/

public section

open CategoryTheory Limits
open TauCeti.Comodule.Cohomology

namespace TauCeti.ComoduleCat

universe u v w z

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
  {ι : Type z} (V : ComoduleCat.{u, v, max v w} R H)
  (D : ι → ComoduleCat.{u, v, max v w} R H)

/-- The least natural number above which all the cohomology groups of the tensors
`D i ⊗ V` vanish, or infinity if no such number exists. -/
noncomputable def goodFiltrationDimension : ℕ∞ :=
  leastENatBound fun n ↦ ∀ i j, n < j →
    IsZero (cohomology R H ((tensorLeftFunctor (D i)).obj V) j)

/-- A finite bound is equivalent to vanishing in all higher degrees for every tensor. -/
@[simp]
theorem goodFiltrationDimension_le_iff (n : ℕ) :
    goodFiltrationDimension V D ≤ n ↔ ∀ i j, n < j →
      IsZero (cohomology R H ((tensorLeftFunctor (D i)).obj V) j) := by
  rw [goodFiltrationDimension]
  refine leastENatBound_le_iff_of_monotone ?_ n
  intro a b hab ha i j hj
  exact ha i j (hab.trans_lt hj)

/-- Dimension zero is equivalent to vanishing in every positive degree for every tensor. -/
@[simp]
theorem goodFiltrationDimension_eq_zero_iff :
    goodFiltrationDimension V D = 0 ↔ ∀ i j, 0 < j →
      IsZero (cohomology R H ((tensorLeftFunctor (D i)).obj V) j) :=
  leastENatBound_eq_zero_iff

/-- Infinite dimension means that there are nonzero cohomology groups in arbitrarily
high degrees, allowing the family member to vary with the degree. -/
@[simp]
theorem goodFiltrationDimension_eq_top_iff :
    goodFiltrationDimension V D = ⊤ ↔ ∀ n : ℕ, ∃ i j, n < j ∧
      ¬IsZero (cohomology R H ((tensorLeftFunctor (D i)).obj V) j) := by
  classical
  rw [goodFiltrationDimension, leastENatBound_eq_top_iff]
  push Not
  exact Iff.rfl

/-- Isomorphic comodules have the same good filtration dimension relative to a fixed family. -/
theorem goodFiltrationDimension_eq_of_iso {W : ComoduleCat.{u, v, max v w} R H}
    (e : V ≅ W) : goodFiltrationDimension V D = goodFiltrationDimension W D := by
  apply congrArg leastENatBound
  funext n
  apply propext
  constructor
  · intro h i j hj
    exact (h i j hj).of_iso
      ((cohomologyFunctor R H j).mapIso ((tensorLeftFunctor (D i)).mapIso e.symm))
  · intro h i j hj
    exact (h i j hj).of_iso
      ((cohomologyFunctor R H j).mapIso ((tensorLeftFunctor (D i)).mapIso e))

section CommSemiring

variable {A : Type v} [CommSemiring A] [Bialgebra R A]
  (W : ComoduleCat.{u, v, max v w} R A)
  (E : ι → ComoduleCat.{u, v, max v w} R A)

/-- For a commutative bialgebra the bound can be tested on the tensors with the family
member on the right. -/
theorem goodFiltrationDimension_le_iff_tensorRight (n : ℕ) :
    goodFiltrationDimension W E ≤ n ↔ ∀ i j, n < j →
      IsZero (cohomology R A ((tensorLeftFunctor W).obj (E i)) j) := by
  rw [goodFiltrationDimension_le_iff]
  constructor
  · intro h i j hj
    exact (h i j hj).of_iso ((cohomologyFunctor R A j).mapIso (tensorCommIso W (E i)))
  · intro h i j hj
    exact (h i j hj).of_iso ((cohomologyFunctor R A j).mapIso (tensorCommIso (E i) W))

/-- The dimension is zero exactly when all positive-degree cohomology vanishes with the
family member on the right. -/
theorem goodFiltrationDimension_eq_zero_iff_tensorRight :
    goodFiltrationDimension W E = 0 ↔ ∀ i j, 0 < j →
      IsZero (cohomology R A ((tensorLeftFunctor W).obj (E i)) j) := by
  rw [← goodFiltrationDimension_le_iff_tensorRight W E 0, Nat.cast_zero, nonpos_iff_eq_zero]

end CommSemiring

variable [Module.Flat R H] {S : ShortComplex (ComoduleCat.{u, v, max v w} R H)}

variable [∀ i, Module.Flat R (D i)]

/-- In a short exact sequence, bounds for the outer terms give their maximum as a
bound for the middle term, provided all family members are flat. -/
theorem goodFiltrationDimension_X₂_le (hS : S.ShortExact) :
    goodFiltrationDimension S.X₂ D ≤
      max (goodFiltrationDimension S.X₁ D) (goodFiltrationDimension S.X₃ D) := by
  cases h₁ : goodFiltrationDimension S.X₁ D using ENat.recTopCoe with
  | top => simp
  | coe a =>
    cases h₃ : goodFiltrationDimension S.X₃ D using ENat.recTopCoe with
    | top => simp
    | coe b =>
      simp only [max_def, ENat.natCast_le_natCast]
      rw [← apply_ite Nat.cast, ← max_def]
      refine (goodFiltrationDimension_le_iff _ _ _).mpr fun i j hj ↦ ?_
      have h := mapShortComplex₂_exact (shortExact_map_tensorLeftFunctor hS (D i)) j
      have z₁ := (goodFiltrationDimension_le_iff _ _ _).mp h₁.le i j ((le_max_left _ _).trans_lt hj)
      have z₃ := (goodFiltrationDimension_le_iff _ _ _).mp h₃.le i j
        ((le_max_right _ _).trans_lt hj)
      exact h.isZero_X₂ (z₁.eq_of_src _ _) (z₃.eq_of_tgt _ _)

/-- In a short exact sequence, bounds for the middle and last terms bound the first
by the maximum of the middle bound and one more than the last bound, provided all
family members are flat. -/
theorem goodFiltrationDimension_X₁_le (hS : S.ShortExact) :
    goodFiltrationDimension S.X₁ D ≤
      max (goodFiltrationDimension S.X₂ D) (goodFiltrationDimension S.X₃ D + 1) := by
  cases h₂ : goodFiltrationDimension S.X₂ D using ENat.recTopCoe with
  | top => simp
  | coe a =>
    cases h₃ : goodFiltrationDimension S.X₃ D using ENat.recTopCoe with
    | top => simp
    | coe b =>
      rw [← ENat.natCast_one, ← ENat.natCast_add]
      simp only [max_def, ENat.natCast_le_natCast]
      rw [← apply_ite Nat.cast, ← max_def]
      refine (goodFiltrationDimension_le_iff _ _ _).mpr fun i j hj ↦ ?_
      cases j with
      | zero => exact (Nat.not_lt_zero _ hj).elim
      | succ j =>
        have h := mapShortComplex₁_exact (shortExact_map_tensorLeftFunctor hS (D i)) (rfl :
          j + 1 = j + 1)
        have z₃ := (goodFiltrationDimension_le_iff _ _ _).mp h₃.le i j
          (Nat.lt_of_succ_lt_succ ((le_max_right _ _).trans_lt hj))
        have z₂ := (goodFiltrationDimension_le_iff _ _ _).mp h₂.le i (j + 1)
          ((le_max_left _ _).trans_lt hj)
        exact h.isZero_X₂ (z₃.eq_of_src _ _) (z₂.eq_of_tgt _ _)

/-- In a short exact sequence, bounds for the first and middle terms bound the last
by the maximum of the middle bound and the first bound decreased by one, provided
all family members are flat. -/
theorem goodFiltrationDimension_X₃_le (hS : S.ShortExact) :
    goodFiltrationDimension S.X₃ D ≤
      max (goodFiltrationDimension S.X₁ D - 1) (goodFiltrationDimension S.X₂ D) := by
  cases h₁ : goodFiltrationDimension S.X₁ D using ENat.recTopCoe with
  | top => simp
  | coe a =>
    cases h₂ : goodFiltrationDimension S.X₂ D using ENat.recTopCoe with
    | top => simp
    | coe b =>
      rw [← ENat.natCast_one, ← ENat.natCast_sub]
      simp only [max_def, ENat.natCast_le_natCast]
      rw [← apply_ite Nat.cast, ← max_def]
      refine (goodFiltrationDimension_le_iff _ _ _).mpr fun i j hj ↦ ?_
      have h := mapShortComplex₃_exact (shortExact_map_tensorLeftFunctor hS (D i)) (rfl :
        j + 1 = j + 1)
      have z₂ := (goodFiltrationDimension_le_iff _ _ _).mp h₂.le i j
        ((le_max_right _ _).trans_lt hj)
      have z₁ := (goodFiltrationDimension_le_iff _ _ _).mp h₁.le i (j + 1) (by omega)
      exact h.isZero_X₂ (z₂.eq_of_src _ _) (z₁.eq_of_tgt _ _)

end TauCeti.ComoduleCat
