/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Idempotents.Radical
import TauCeti.FieldTheory.Separable.Idempotent
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# The splitting radical of a matrix with reducible characteristic polynomial

Let `R` be a commutative ring and `A ∈ M_n(R)`. Its characteristic polynomial `P` has an idempotent
`p` modulo `P`, chosen once and for all (`Matrix.splittingPoly`, from
`Polynomial.exists_idempotent_mod`), such that, when `P` is separable, not irreducible and not a
unit, neither `p` nor `1 - p` is coprime to `P`. The matrix `e = p(A)`
(`Matrix.splittingIdempotent`) is an idempotent, and for such `P` it is different from `0` and `1`;
`P` is not a unit when `R` is nontrivial and `n` is nonempty. The matrices `1 + e * Y * (1 - e)`
form the unipotent radical of the parabolic subgroup stabilising the column space of `e`, the
*splitting radical* of `A`, which is the range of `Matrix.splittingRadicalHom`. Since `e` is a
polynomial in `A`, the construction is compatible with conjugation.

If `j` lies in the splitting radical of `A`, then `j * A` is conjugate to `A` by an element of the
splitting radical (`Matrix.exists_splittingRadicalHom_conj`).

## Main definitions

* `Matrix.splittingPoly`: the chosen idempotent modulo the characteristic polynomial.
* `Matrix.splittingIdempotent`: the idempotent `p(A)`.
* `Matrix.splittingRadicalHom`: the parametrisation `Y ↦ 1 + e * Y * (1 - e)` of the splitting
  radical.

## Main results

* `Matrix.charpoly_dvd_splittingPoly_mul_sub`, `Matrix.not_isCoprime_splittingPoly`,
  `Matrix.splittingPoly_conj`: the defining properties of the chosen polynomial, and its invariance
  under conjugation.
* `Matrix.splittingIdempotent_ne_zero`, `Matrix.splittingIdempotent_ne_one`: the idempotent is
  proper when the characteristic polynomial is separable and reducible.
* `Matrix.mem_range_splittingRadicalHom_iff`: membership in the splitting radical, as `a - 1` being
  an upper-right block for `p(A)`.
* `Matrix.splittingIdempotent_conj`, `Matrix.mem_range_splittingRadicalHom_conj`: compatibility with
  conjugation.
* `Matrix.splittingRadicalHom_splittingIdempotent_conj`: an element `a` of the splitting radical of
  `A` is the element with parameter `p(a⁻¹ A a)`.
* `Matrix.exists_splittingRadicalHom_conj`: a translate of `A` by its splitting radical is conjugate
  to `A` under the splitting radical.
* `Matrix.range_splittingRadicalHom_conj_self`: conjugating `A` by an element of its splitting
  radical does not change the splitting radical.

## Provenance

The section `Splitting` of `Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` in lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.Variety.splittingIdempotent`, `New.Variety.splittingRadical`,
`New.Variety.coe_splittingRadical`, `New.Variety.mem_range_splittingRadical_conj`,
`New.Variety.splittingRadical_aeval_conj`, `New.Variety.exists_splittingRadical_conj` and
`New.Variety.range_splittingRadical_conj_self`. Here `splittingRadical` is renamed
`splittingRadicalHom`, since it is a homomorphism whose range is the radical, and the lemmas about
it are renamed accordingly. The original is stated for `g ∈ GL n F` over a field `F`.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- A fixed choice of an idempotent modulo the characteristic polynomial of `A`, as in
`Polynomial.exists_idempotent_mod`. -/
noncomputable def splittingPoly (A : Matrix n n R) : R[X] :=
  (exists_idempotent_mod A.charpoly).choose

/-- The idempotent `p(A)`, where `p = splittingPoly A` is the chosen idempotent modulo the
characteristic polynomial of `A`. -/
noncomputable def splittingIdempotent (A : Matrix n n R) : Matrix n n R :=
  aeval A (splittingPoly A)

/-- The idempotent of `A` is its chosen polynomial evaluated at `A`. -/
theorem splittingIdempotent_def (A : Matrix n n R) :
    splittingIdempotent A = aeval A (splittingPoly A) := by
  rw [splittingIdempotent]

/-- The polynomial `splittingPoly A` is idempotent modulo the characteristic polynomial of `A`. -/
theorem charpoly_dvd_splittingPoly_mul_sub (A : Matrix n n R) :
    A.charpoly ∣ splittingPoly A * splittingPoly A - splittingPoly A :=
  (exists_idempotent_mod A.charpoly).choose_spec.1

/-- If the characteristic polynomial `P` of `A` is separable and not irreducible, neither
`1 - splittingPoly A` nor `splittingPoly A` is coprime to `P`. -/
theorem not_isCoprime_splittingPoly [Nontrivial R] [Nonempty n] {A : Matrix n n R}
    (h_sep : A.charpoly.Separable) (h_red : ¬Irreducible A.charpoly) :
    ¬IsCoprime A.charpoly (1 - splittingPoly A) ∧ ¬IsCoprime A.charpoly (splittingPoly A) :=
  (exists_idempotent_mod A.charpoly).choose_spec.2 h_sep h_red (not_isUnit_charpoly _)

/-- Conjugate matrices have the same chosen polynomial. -/
@[simp]
theorem splittingPoly_conj (b : GL n R) (A : Matrix n n R) :
    splittingPoly (b.val⁻¹ * A * b.val) = splittingPoly A := by
  simp only [splittingPoly, charpoly_units_conj']

/-- The matrix `p(A)` is idempotent. -/
theorem isIdempotentElem_splittingIdempotent (A : Matrix n n R) :
    IsIdempotentElem (splittingIdempotent A) := by
  rw [IsIdempotentElem, splittingIdempotent_def]
  -- by the Cayley–Hamilton theorem
  have h_dvd := aeval_dvd A (charpoly_dvd_splittingPoly_mul_sub A)
  rwa [aeval_self_charpoly, zero_dvd_iff, map_sub, map_mul, sub_eq_zero] at h_dvd

/-- If the characteristic polynomial of `A` is separable and not irreducible, the idempotent
`splittingIdempotent A` is not `0`. -/
theorem splittingIdempotent_ne_zero [Nontrivial R] [Nonempty n] {A : Matrix n n R}
    (h_sep : A.charpoly.Separable) (h_red : ¬Irreducible A.charpoly) :
    splittingIdempotent A ≠ 0 := fun h ↦ by
  rw [splittingIdempotent_def] at h
  refine (not_isCoprime_splittingPoly h_sep h_red).1 (isUnit_aeval_iff_isCoprime_charpoly.1 ?_)
  rw [map_sub, map_one, h, sub_zero]
  exact isUnit_one

/-- If the characteristic polynomial of `A` is separable and not irreducible, the idempotent
`splittingIdempotent A` is not `1`. -/
theorem splittingIdempotent_ne_one [Nontrivial R] [Nonempty n] {A : Matrix n n R}
    (h_sep : A.charpoly.Separable) (h_red : ¬Irreducible A.charpoly) :
    splittingIdempotent A ≠ 1 := fun h ↦ by
  rw [splittingIdempotent_def] at h
  refine (not_isCoprime_splittingPoly h_sep h_red).2 (isUnit_aeval_iff_isCoprime_charpoly.1 ?_)
  rw [h]
  exact isUnit_one

/-- Conjugating `A` conjugates its idempotent. -/
@[simp]
theorem splittingIdempotent_conj (b : GL n R) (A : Matrix n n R) :
    splittingIdempotent (b.val⁻¹ * A * b.val) = b.val⁻¹ * splittingIdempotent A * b.val := by
  -- evaluation of polynomials commutes with the inner automorphism by `b⁻¹`
  have h := aeval_algHom_apply (GeneralLinearGroup.innerAut b⁻¹).toAlgHom A (splittingPoly A)
  simp only [AlgEquiv.toAlgHom_apply, GeneralLinearGroup.innerAut_apply, inv_inv,
    coe_units_inv] at h
  rw [splittingIdempotent_def, splittingPoly_conj, splittingIdempotent_def]
  exact h

/-- The parametrisation `Y ↦ 1 + e * Y * (1 - e)` of the unipotent radical attached to the
idempotent `e = splittingIdempotent A`. Its range is the *splitting radical* of `A`. -/
noncomputable def splittingRadicalHom (A : Matrix n n R) :
    Multiplicative (Matrix n n R) →* GL n R :=
  (isIdempotentElem_splittingIdempotent A).radicalHom

/-- The splitting radical homomorphism is `IsIdempotentElem.radicalHom` for the idempotent
`splittingIdempotent A`. -/
theorem splittingRadicalHom_def (A : Matrix n n R) :
    splittingRadicalHom A = (isIdempotentElem_splittingIdempotent A).radicalHom :=
  (rfl)

/-- The underlying matrix of an element of the splitting radical. -/
@[simp]
theorem coe_splittingRadicalHom (A : Matrix n n R) (Y : Multiplicative (Matrix n n R)) :
    (splittingRadicalHom A Y : Matrix n n R) =
      1 + splittingIdempotent A * Y.toAdd * (1 - splittingIdempotent A) := by
  rw [splittingRadicalHom_def, IsIdempotentElem.coe_radicalHom]

/-- An element `a` lies in the splitting radical of `A` exactly when `a - 1` is an upper-right
block for the idempotent `splittingIdempotent A`. -/
theorem mem_range_splittingRadicalHom_iff {A : Matrix n n R} {a : GL n R} :
    a ∈ (splittingRadicalHom A).range ↔
      (a : Matrix n n R) - 1 ∈ TauCeti.upperBlocks R (splittingIdempotent A) := by
  rw [splittingRadicalHom_def]
  exact (isIdempotentElem_splittingIdempotent A).mem_range_radicalHom_iff

/-- Conjugating `A` conjugates its splitting radical: if `a` lies in the splitting radical of `A`,
then `b⁻¹ * a * b` lies in that of `b⁻¹ * A * b`. -/
theorem mem_range_splittingRadicalHom_conj {A : Matrix n n R} {a b : GL n R}
    (ha : a ∈ (splittingRadicalHom A).range) :
    b⁻¹ * a * b ∈ (splittingRadicalHom (b.val⁻¹ * A * b.val)).range := by
  obtain ⟨Y, rfl⟩ := ha
  -- naturality of `radicalHom` under the inner automorphism by `b⁻¹`
  have h := (isIdempotentElem_splittingIdempotent A).units_map_radicalHom
    (isIdempotentElem_splittingIdempotent (b.val⁻¹ * A * b.val)) (GeneralLinearGroup.innerAut b⁻¹)
    (by rw [GeneralLinearGroup.innerAut_apply, inv_inv, coe_units_inv, splittingIdempotent_conj]) Y
  refine ⟨.ofAdd (GeneralLinearGroup.innerAut b⁻¹ Y.toAdd), Units.ext ?_⟩
  rw [splittingRadicalHom_def, ← h, splittingRadicalHom_def]
  simp [GeneralLinearGroup.innerAut_apply, -map_inv]

/-- **An element of the splitting radical is recovered from its conjugate**: if `a` lies in the
splitting radical of `A`, it is the element with parameter `p(a⁻¹ A a)`, for `p` the chosen
polynomial of `A`. -/
theorem splittingRadicalHom_splittingIdempotent_conj {A : Matrix n n R} {a : GL n R}
    (ha : a ∈ (splittingRadicalHom A).range) :
    splittingRadicalHom A (.ofAdd (splittingIdempotent (a.val⁻¹ * A * a.val))) = a := by
  rw [splittingRadicalHom_def] at ha ⊢
  have he := isIdempotentElem_splittingIdempotent A
  have h_conj : SemiconjBy ((a⁻¹ : GL n R) : Matrix n n R) (splittingIdempotent A)
      (splittingIdempotent (a.val⁻¹ * A * a.val)) := by
    rw [SemiconjBy, splittingIdempotent_conj, ← coe_units_inv, Units.mul_inv_cancel_right]
  have h_one : he.radicalHom (.ofAdd (splittingIdempotent A)) = 1 := Units.ext <| by
    rw [he.coe_radicalHom, toAdd_ofAdd, he.eq, he.mul_one_sub_self, add_zero, Units.val_one]
  -- `a⁻¹` is recovered from the idempotent it conjugates `p(A)` to; the parameter `p(A)` gives `1`
  have h_inv := he.radicalHom_sub_eq_of_semiconjBy (inv_mem ha) h_conj
  rwa [ofAdd_sub, _root_.map_div, h_one, one_div, _root_.inv_inj] at h_inv

/-- A translate `j * A` of `A` by an element `j` of its splitting radical is conjugate to `A`
under the splitting radical. -/
theorem exists_splittingRadicalHom_conj {A : Matrix n n R} {j : GL n R}
    (hj : j ∈ (splittingRadicalHom A).range) :
    ∃ D : Multiplicative (Matrix n n R),
      (splittingRadicalHom A D).val⁻¹ * A * (splittingRadicalHom A D).val = j.val * A := by
  -- With `x = j * A` and `p(A)` the idempotent of `A`, the parameter `D = p(x) - p(A)` works, by
  -- `TauCeti.semiconjBy_one_add_aeval_sub`.
  have he := isIdempotentElem_splittingIdempotent A
  have h_idem : splittingIdempotent A * aeval A (splittingPoly A) = aeval A (splittingPoly A) := by
    rw [← splittingIdempotent_def, he.eq]
  have h_fix : aeval A (splittingPoly A) * splittingIdempotent A = splittingIdempotent A := by
    rw [← splittingIdempotent_def, he.eq]
  have h_stable := TauCeti.mul_mul_eq_mul_of_aeval h_idem h_fix
  have h_mem : j.val * A - A ∈ TauCeti.upperBlocks R (splittingIdempotent A) := by
    rw [← sub_one_mul]
    exact TauCeti.mul_mem_upperBlocks_right h_stable (mem_range_splittingRadicalHom_iff.1 hj)
  have h_semiconj := TauCeti.semiconjBy_one_add_aeval_sub h_idem h_fix h_mem
  rw [← he.coe_radicalHom_of_mem (TauCeti.aeval_sub_aeval_mem_upperBlocks h_stable h_mem _),
    ← splittingRadicalHom_def] at h_semiconj
  exact ⟨_, by rw [mul_assoc, ← h_semiconj.eq, ← coe_units_inv, Units.inv_mul_cancel_left]⟩

/-- Conjugating `A` by an element `b` of its splitting radical does not change the splitting
radical. -/
theorem range_splittingRadicalHom_conj_self {A : Matrix n n R} {b : GL n R}
    (hb : b ∈ (splittingRadicalHom A).range) :
    (splittingRadicalHom (b.val⁻¹ * A * b.val)).range = (splittingRadicalHom A).range := by
  have he := isIdempotentElem_splittingIdempotent A
  rw [splittingRadicalHom_def] at hb
  obtain ⟨Y, rfl⟩ := hb
  -- With `e = p(A)`, `b * e = e`, so `p(b⁻¹ A b) = b⁻¹ * e * b = e * b` has the same image as `e`.
  have h_fix := he.coe_radicalHom_mul_self Y
  have h_conj : splittingIdempotent ((he.radicalHom Y).val⁻¹ * A * (he.radicalHom Y).val) =
      splittingIdempotent A * (he.radicalHom Y).val := by
    rw [splittingIdempotent_conj, ← coe_units_inv, (Units.inv_mul_eq_iff_eq_mul _).2 h_fix.symm]
  rw [splittingRadicalHom_def, splittingRadicalHom_def]
  refine IsIdempotentElem.range_radicalHom_eq_of_mul_eq _ he ?_ ?_
  · rw [h_conj, mul_assoc, h_fix, he.eq]
  · rw [h_conj, ← mul_assoc, he.eq]

end Matrix
