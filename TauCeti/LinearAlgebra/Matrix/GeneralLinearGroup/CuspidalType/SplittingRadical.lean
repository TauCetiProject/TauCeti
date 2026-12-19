/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.Basic
public import TauCeti.RingTheory.Idempotents.Radical
import TauCeti.Algebra.Polynomial.Semiconj
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor

/-!
# The splitting radical of an element with reducible characteristic polynomial

Let `F` be a field and `g ∈ GL n F`. Its characteristic polynomial `P` has an idempotent `p`
modulo `P`, chosen once and for all (`Matrix.GeneralLinearGroup.splittingPoly`), such that, when
`P` is separable and not irreducible, neither `p` nor `1 - p` is coprime to `P`. The matrix
`e = p(g)` (`Matrix.GeneralLinearGroup.splittingIdempotent`) is then an idempotent different from
`0` and `1`. The matrices `1 + e * Y * (1 - e)` form the unipotent radical of the parabolic
subgroup stabilising the column space of `e`, the *splitting radical* of `g`
(`Matrix.GeneralLinearGroup.splittingRadical`). Since `e` is a polynomial in `g`, the
construction is compatible with conjugation.

If `j` lies in the splitting radical of `g`, then `j * g` is conjugate to `g` by an element of the
splitting radical (`Matrix.GeneralLinearGroup.exists_splittingRadical_conj`). A cuspidal type
`(J, χ)` has, for each such `g`, an element `j` of `J` in the splitting radical of `g` with
`χ j ≠ 1` (`TauCeti.IsCuspidalType.exists_mem_range_splittingRadical`).

This is the case of reducible characteristic polynomials in the comparison of the marked and the
definite count terms, `ShortGRH/AbelianSchemesWithThetaStructuresAndTheirCohomology` §9.4 of the
roadmap. Translating a triple by such a `j` multiplies its count term by `χ j⁻¹ ≠ 1`, so the
terms of each class sum to `0`.

## Main definitions

* `Matrix.GeneralLinearGroup.splittingPoly`: the chosen idempotent modulo the characteristic
  polynomial.
* `Matrix.GeneralLinearGroup.splittingIdempotent`: the idempotent `p(g)`.
* `Matrix.GeneralLinearGroup.splittingRadical`: the parametrisation `Y ↦ 1 + e * Y * (1 - e)` of
  the splitting radical.

## Main results

* `Polynomial.exists_idempotent_mod`: a separable polynomial that is neither a unit nor
  irreducible has an idempotent `p` modulo it such that neither `p` nor `1 - p` is coprime to it.
* `Matrix.GeneralLinearGroup.splittingIdempotent_ne_zero`,
  `Matrix.GeneralLinearGroup.splittingIdempotent_ne_one`: the idempotent is proper when the
  characteristic polynomial is separable and reducible.
* `Matrix.GeneralLinearGroup.splittingIdempotent_conj`,
  `Matrix.GeneralLinearGroup.mem_range_splittingRadical_conj`: compatibility with conjugation.
* `Matrix.GeneralLinearGroup.exists_splittingRadical_conj`: a translate of `g` by its splitting
  radical is conjugate to `g` under the splitting radical.
* `Matrix.GeneralLinearGroup.range_splittingRadical_conj_self`: conjugating `g` by an element of
  its splitting radical does not change the splitting radical.
* `TauCeti.IsCuspidalType.exists_mem_range_splittingRadical`: a cuspidal type is nontrivial on the
  splitting radical.

## Provenance

The section `Splitting` of `Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` in lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC): `New.Variety.exists_idempotent_mod`, `New.Variety.splittingIdempotent`,
`New.Variety.splittingRadical`, `New.Variety.exists_splittingRadical_conj`,
`New.Variety.range_splittingRadical_conj_self` and
`New.Variety.IsCuspidalType.exists_mem_range_splittingRadical`. Here a cuspidal type lives on a
subgroup of `GL n R` and is read in an `R`-algebra `F`, as in `TauCeti.IsCuspidalType`.
-/

public section

open Polynomial

namespace Polynomial

variable {F : Type*} [Field F]

/-- Every polynomial `P` over a field has an idempotent `p` modulo `P` such that, if `P` is
separable, not irreducible and not a unit, neither `p` nor `1 - p` is coprime to `P`. -/
theorem exists_idempotent_mod (P : F[X]) :
    ∃ p : F[X], P ∣ p * p - p ∧
      (P.Separable → ¬Irreducible P → ¬IsUnit P → ¬IsCoprime P (1 - p) ∧ ¬IsCoprime P p) := by
  by_cases hP : P.Separable ∧ ¬Irreducible P ∧ ¬IsUnit P
  · -- Factor `P = A * B` into coprime non-units, `u * A + v * B = 1`, and take `p = u * A`.
    obtain ⟨h_sep, h_red, h_unit⟩ := hP
    obtain ⟨A, B, hA, hB, rfl⟩ : ∃ A B : F[X], ¬IsUnit A ∧ ¬IsUnit B ∧ P = A * B :=
      (irreducible_or_factor h_unit).resolve_left h_red
    obtain ⟨u, v, huv⟩ : IsCoprime A B := h_sep.isCoprime
    have h_dvd : A * B ∣ u * A * (u * A) - u * A := ⟨-u * v, by linear_combination u * A * huv⟩
    have h_one_sub : ¬IsCoprime (A * B) (1 - u * A) := fun h ↦ by
      rw [← huv, add_sub_cancel_left] at h
      exact hB (isCoprime_self.1 h.of_mul_left_right.of_mul_right_right)
    have h_self : ¬IsCoprime (A * B) (u * A) := fun h ↦
      hA (isCoprime_self.1 h.of_mul_left_left.of_mul_right_right)
    exact ⟨u * A, h_dvd, fun _ _ _ ↦ ⟨h_one_sub, h_self⟩⟩
  · exact ⟨0, by simp, fun h_sep h_red h_unit ↦ absurd ⟨h_sep, h_red, h_unit⟩ hP⟩

end Polynomial

namespace Matrix.GeneralLinearGroup

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- A fixed choice of an idempotent modulo the characteristic polynomial of `g`, as in
`Polynomial.exists_idempotent_mod`. -/
noncomputable def splittingPoly (g : GL n F) : F[X] :=
  (exists_idempotent_mod (g : Matrix n n F).charpoly).choose

/-- The idempotent `p(g)`, where `p = splittingPoly g` is the chosen idempotent modulo the
characteristic polynomial of `g`. -/
noncomputable def splittingIdempotent (g : GL n F) : Matrix n n F :=
  aeval (g : Matrix n n F) (splittingPoly g)

/-- The matrix `p(g)` is idempotent, by the Cayley–Hamilton theorem. -/
theorem isIdempotentElem_splittingIdempotent (g : GL n F) :
    IsIdempotentElem (splittingIdempotent g) := by
  have h_dvd := aeval_dvd (g : Matrix n n F)
    (exists_idempotent_mod (g : Matrix n n F).charpoly).choose_spec.1
  rwa [aeval_self_charpoly, zero_dvd_iff, map_sub, map_mul, sub_eq_zero] at h_dvd

private theorem not_isCoprime_splittingPoly [Nonempty n] {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) :
    ¬IsCoprime (g : Matrix n n F).charpoly (1 - splittingPoly g) ∧
      ¬IsCoprime (g : Matrix n n F).charpoly (splittingPoly g) :=
  (exists_idempotent_mod (g : Matrix n n F).charpoly).choose_spec.2 h_sep h_red
    (not_isUnit_of_natDegree_pos _ (by simp [Fintype.card_pos]))

/-- If the characteristic polynomial of `g` is separable and not irreducible, the idempotent
`splittingIdempotent g` is not `0`. -/
theorem splittingIdempotent_ne_zero [Nonempty n] {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) : splittingIdempotent g ≠ 0 := fun h ↦
  (not_isCoprime_splittingPoly h_sep h_red).1 <| isUnit_aeval_iff_isCoprime_charpoly.1 <| by
    rw [map_sub, map_one]
    change IsUnit (1 - splittingIdempotent g)
    rw [h, sub_zero]
    exact isUnit_one

/-- If the characteristic polynomial of `g` is separable and not irreducible, the idempotent
`splittingIdempotent g` is not `1`. -/
theorem splittingIdempotent_ne_one [Nonempty n] {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) : splittingIdempotent g ≠ 1 := fun h ↦
  (not_isCoprime_splittingPoly h_sep h_red).2 <| isUnit_aeval_iff_isCoprime_charpoly.1 <| by
    change IsUnit (splittingIdempotent g)
    rw [h]
    exact isUnit_one

/-- Conjugation commutes with evaluation of polynomials. -/
private theorem aeval_units_conj (b g : GL n F) (p : F[X]) :
    aeval ((b⁻¹ * g * b : GL n F) : Matrix n n F) p =
      ((b⁻¹ : GL n F) : Matrix n n F) * aeval (g : Matrix n n F) p * (b : Matrix n n F) := by
  have h : SemiconjBy (b : Matrix n n F) ((b⁻¹ * g * b : GL n F) : Matrix n n F) g := by
    simp [SemiconjBy, ← mul_assoc]
  have h' := (h.smeval_right p).eq
  simp only [← aeval_eq_smeval] at h'
  calc aeval ((b⁻¹ * g * b : GL n F) : Matrix n n F) p
      = ((b⁻¹ : GL n F) : Matrix n n F) *
          ((b : Matrix n n F) * aeval ((b⁻¹ * g * b : GL n F) : Matrix n n F) p) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [h', mul_assoc]

/-- Conjugating `g` conjugates its idempotent. -/
theorem splittingIdempotent_conj (b g : GL n F) :
    splittingIdempotent (b⁻¹ * g * b) =
      ((b⁻¹ : GL n F) : Matrix n n F) * splittingIdempotent g * (b : Matrix n n F) := by
  have hpoly : splittingPoly (b⁻¹ * g * b) = splittingPoly g := by
    simp only [splittingPoly, Units.val_mul, Matrix.coe_units_inv, charpoly_units_conj']
  rw [splittingIdempotent, hpoly, aeval_units_conj, splittingIdempotent]

/-- The parametrisation `Y ↦ 1 + e * Y * (1 - e)` of the unipotent radical attached to the
idempotent `e = splittingIdempotent g`. Its range is the *splitting radical* of `g`. -/
noncomputable def splittingRadical (g : GL n F) : Multiplicative (Matrix n n F) →* GL n F :=
  (isIdempotentElem_splittingIdempotent g).radicalHom

/-- The underlying matrix of an element of the splitting radical. -/
theorem coe_splittingRadical (g : GL n F) (Y : Multiplicative (Matrix n n F)) :
    (splittingRadical g Y : Matrix n n F) =
      1 + splittingIdempotent g * Y.toAdd * (1 - splittingIdempotent g) :=
  IsIdempotentElem.coe_radicalHom _ Y

/-- Conjugating `g` conjugates its splitting radical: if `a` lies in the splitting radical of `g`,
then `b⁻¹ * a * b` lies in that of `b⁻¹ * g * b`. -/
theorem mem_range_splittingRadical_conj {b g a : GL n F} (ha : a ∈ (splittingRadical g).range) :
    b⁻¹ * a * b ∈ (splittingRadical (b⁻¹ * g * b)).range := by
  obtain ⟨Y, rfl⟩ := ha
  refine ⟨.ofAdd (((b⁻¹ : GL n F) : Matrix n n F) * Y.toAdd * (b : Matrix n n F)), Units.ext ?_⟩
  have h_one_sub :
      1 - ((b⁻¹ : GL n F) : Matrix n n F) * splittingIdempotent g * (b : Matrix n n F) =
        ((b⁻¹ : GL n F) : Matrix n n F) * (1 - splittingIdempotent g) * (b : Matrix n n F) := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul]
  rw [coe_splittingRadical, splittingIdempotent_conj, h_one_sub, toAdd_ofAdd, Units.val_mul,
    Units.val_mul, coe_splittingRadical]
  simp only [mul_assoc, Units.mul_inv_cancel_left, mul_add, add_mul, one_mul, Units.inv_mul]

/-- A translate `j * g` of `g` by an element `j` of its splitting radical is conjugate to `g`
under the splitting radical. -/
theorem exists_splittingRadical_conj {g j : GL n F} (hj : j ∈ (splittingRadical g).range) :
    ∃ D : Multiplicative (Matrix n n F),
      (splittingRadical g D)⁻¹ * g * splittingRadical g D = j * g := by
  -- With `x = j * g` and `p(g)` the idempotent of `g`, the parameter `D = p(x) - p(g)` works, by
  -- `IsIdempotentElem.semiconjBy_radicalHom_aeval_sub` for the factorisation `x = j * g * 1`.
  obtain ⟨Y, rfl⟩ := hj
  have he := isIdempotentElem_splittingIdempotent g
  have h_semiconj := he.semiconjBy_radicalHom_aeval_sub (k := F) (p := splittingPoly g)
    (g := g) (x := splittingRadical g Y * g) he.eq he.eq Y 1 (by simp [splittingRadical])
  exact ⟨_, by rw [splittingRadical, mul_assoc, ← h_semiconj.eq, inv_mul_cancel_left]; rfl⟩

/-- Conjugating `g` by an element `b` of its splitting radical does not change the splitting
radical, as this group is commutative. -/
theorem range_splittingRadical_conj_self {g b : GL n F} (hb : b ∈ (splittingRadical g).range) :
    (splittingRadical (b⁻¹ * g * b)).range = (splittingRadical g).range := by
  have h_le {g b : GL n F} (hb : b ∈ (splittingRadical g).range) :
      (splittingRadical g).range ≤ (splittingRadical (b⁻¹ * g * b)).range := by
    intro a ha
    have h_comm : Commute a b := by
      obtain ⟨Y, rfl⟩ := ha
      obtain ⟨Z, rfl⟩ := hb
      exact (Commute.all Y Z).map (splittingRadical g)
    have h_fix : b⁻¹ * a * b = a := by rw [mul_assoc, h_comm.eq, inv_mul_cancel_left]
    simpa only [h_fix] using mem_range_splittingRadical_conj (b := b) ha
  -- For the other inclusion, conjugate back by `b⁻¹`, which lies in the radical of `b⁻¹ * g * b`.
  have h_back : b⁻¹⁻¹ * (b⁻¹ * g * b) * b⁻¹ = g := by group
  exact le_antisymm (by simpa only [h_back] using h_le (inv_mem (h_le hb hb))) (h_le hb)

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix Matrix.GeneralLinearGroup

/-- If the characteristic polynomial of `g ∈ GL n F` is separable and not irreducible, a cuspidal
type `(J, χ)`, with `J ≤ GL n R` read in the `R`-algebra `F`, has an element `j` whose image in
`GL n F` lies in the splitting radical of `g` and with `χ j ≠ 1`. -/
theorem IsCuspidalType.exists_mem_range_splittingRadical {R F n M : Type*} [CommRing R] [Field F]
    [Algebra R F] [Fintype n] [DecidableEq n] [Nonempty n] [MulOneClass M]
    {J : Subgroup (GL n R)} {χ : J →* M} (hχ : IsCuspidalType F χ) {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) :
    ∃ j : J, map (algebraMap R F) (j : GL n R) ∈ (splittingRadical g).range ∧ χ j ≠ 1 := by
  obtain ⟨j, ⟨Y, hY⟩, hχj⟩ := isCuspidalType_iff.1 hχ _ (isIdempotentElem_splittingIdempotent g)
    (splittingIdempotent_ne_zero h_sep h_red) (splittingIdempotent_ne_one h_sep h_red)
  exact ⟨j, ⟨.ofAdd Y, Units.ext (by rw [coe_splittingRadical, toAdd_ofAdd, ← hY]; rfl)⟩, hχj⟩

end TauCeti
