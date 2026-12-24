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
import TauCeti.FieldTheory.Separable.Idempotent
import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# The splitting radical of an element with reducible characteristic polynomial

Let `F` be a field and `g ∈ GL n F`. Its characteristic polynomial `P` has an idempotent `p`
modulo `P`, chosen once and for all (`Matrix.GeneralLinearGroup.splittingPoly`, from
`Polynomial.exists_idempotent_mod`), such that, when `P` is separable and not irreducible, neither
`p` nor `1 - p` is coprime to `P`. The matrix `e = p(g)`
(`Matrix.GeneralLinearGroup.splittingIdempotent`) is then an idempotent different from `0` and
`1`. The matrices `1 + e * Y * (1 - e)` form the unipotent radical of the parabolic subgroup
stabilising the column space of `e`, the *splitting radical* of `g`, which is the range of
`Matrix.GeneralLinearGroup.splittingRadicalHom`. Since `e` is a polynomial in `g`, the
construction is compatible with conjugation.

If `j` lies in the splitting radical of `g`, then `j * g` is conjugate to `g` by an element of the
splitting radical (`Matrix.GeneralLinearGroup.exists_splittingRadicalHom_conj`). A cuspidal type
`(J, χ)` has, for each `g` whose characteristic polynomial is separable and not irreducible, an
element `j` of `J` in the splitting radical of `g` with `χ j ≠ 1`
(`TauCeti.IsCuspidalType.exists_mem_range_splittingRadicalHom`).

## Main definitions

* `Matrix.GeneralLinearGroup.splittingPoly`: the chosen idempotent modulo the characteristic
  polynomial.
* `Matrix.GeneralLinearGroup.splittingIdempotent`: the idempotent `p(g)`.
* `Matrix.GeneralLinearGroup.splittingRadicalHom`: the parametrisation `Y ↦ 1 + e * Y * (1 - e)`
  of the splitting radical.

## Main results

* `Matrix.GeneralLinearGroup.charpoly_dvd_splittingPoly_mul_sub`,
  `Matrix.GeneralLinearGroup.not_isCoprime_splittingPoly`,
  `Matrix.GeneralLinearGroup.splittingPoly_conj`: the defining properties of the chosen
  polynomial, and its invariance under conjugation.
* `Matrix.GeneralLinearGroup.splittingIdempotent_ne_zero`,
  `Matrix.GeneralLinearGroup.splittingIdempotent_ne_one`: the idempotent is proper when the
  characteristic polynomial is separable and reducible.
* `Matrix.GeneralLinearGroup.mem_range_splittingRadicalHom_iff`: membership in the splitting
  radical, as `a - 1` being an upper-right block for `p(g)`.
* `Matrix.GeneralLinearGroup.splittingIdempotent_conj`,
  `Matrix.GeneralLinearGroup.mem_range_splittingRadicalHom_conj`: compatibility with conjugation.
* `Matrix.GeneralLinearGroup.splittingRadicalHom_splittingIdempotent_conj`: an element `a` of the
  splitting radical of `g` is the element with parameter `p(a⁻¹ g a)`.
* `Matrix.GeneralLinearGroup.exists_splittingRadicalHom_conj`: a translate of `g` by its splitting
  radical is conjugate to `g` under the splitting radical.
* `Matrix.GeneralLinearGroup.range_splittingRadicalHom_conj_self`: conjugating `g` by an element of
  its splitting radical does not change the splitting radical.
* `TauCeti.IsCuspidalType.exists_mem_range_splittingRadicalHom`: for `n` nonempty and `g` whose
  characteristic polynomial is separable and not irreducible, a cuspidal type is nontrivial on
  the splitting radical of `g`.

## Provenance

The section `Splitting` of `Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` in lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC): `New.Variety.splittingIdempotent`, `New.Variety.splittingRadical`,
`New.Variety.coe_splittingRadical`, `New.Variety.mem_range_splittingRadical_conj`,
`New.Variety.splittingRadical_aeval_conj`, `New.Variety.exists_splittingRadical_conj`,
`New.Variety.range_splittingRadical_conj_self` and
`New.Variety.IsCuspidalType.exists_mem_range_splittingRadical`. Here `splittingRadical` is renamed
`splittingRadicalHom`, since it is a homomorphism whose range is the radical, and the lemmas about
it are renamed accordingly. A cuspidal type lives on a subgroup of `GL n R` and is read in an
`R`-algebra `F`, as in `TauCeti.IsCuspidalType`.
-/

public section

open Polynomial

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

/-- The idempotent of `g` is its chosen polynomial evaluated at `g`. -/
theorem splittingIdempotent_def (g : GL n F) :
    splittingIdempotent g = aeval (g : Matrix n n F) (splittingPoly g) := by
  rw [splittingIdempotent]

/-- The polynomial `splittingPoly g` is idempotent modulo the characteristic polynomial of `g`. -/
theorem charpoly_dvd_splittingPoly_mul_sub (g : GL n F) :
    (g : Matrix n n F).charpoly ∣ splittingPoly g * splittingPoly g - splittingPoly g :=
  (exists_idempotent_mod (g : Matrix n n F).charpoly).choose_spec.1

/-- If the characteristic polynomial `P` of `g` is separable and not irreducible, neither
`1 - splittingPoly g` nor `splittingPoly g` is coprime to `P`. -/
theorem not_isCoprime_splittingPoly [Nonempty n] {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) :
    ¬IsCoprime (g : Matrix n n F).charpoly (1 - splittingPoly g) ∧
      ¬IsCoprime (g : Matrix n n F).charpoly (splittingPoly g) :=
  (exists_idempotent_mod (g : Matrix n n F).charpoly).choose_spec.2 h_sep h_red
    (not_isUnit_of_natDegree_pos _ (by simp [Fintype.card_pos]))

/-- Conjugate elements have the same chosen polynomial. -/
theorem splittingPoly_conj (b g : GL n F) : splittingPoly (b⁻¹ * g * b) = splittingPoly g := by
  simp only [splittingPoly, Units.val_mul, Matrix.coe_units_inv, charpoly_units_conj']

/-- The matrix `p(g)` is idempotent. -/
theorem isIdempotentElem_splittingIdempotent (g : GL n F) :
    IsIdempotentElem (splittingIdempotent g) := by
  rw [IsIdempotentElem, splittingIdempotent_def]
  -- by the Cayley–Hamilton theorem
  have h_dvd := aeval_dvd (g : Matrix n n F) (charpoly_dvd_splittingPoly_mul_sub g)
  rwa [aeval_self_charpoly, zero_dvd_iff, map_sub, map_mul, sub_eq_zero] at h_dvd

/-- If the characteristic polynomial of `g` is separable and not irreducible, the idempotent
`splittingIdempotent g` is not `0`. -/
theorem splittingIdempotent_ne_zero [Nonempty n] {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) : splittingIdempotent g ≠ 0 := fun h ↦ by
  rw [splittingIdempotent_def] at h
  refine (not_isCoprime_splittingPoly h_sep h_red).1 (isUnit_aeval_iff_isCoprime_charpoly.1 ?_)
  rw [map_sub, map_one, h, sub_zero]
  exact isUnit_one

/-- If the characteristic polynomial of `g` is separable and not irreducible, the idempotent
`splittingIdempotent g` is not `1`. -/
theorem splittingIdempotent_ne_one [Nonempty n] {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) : splittingIdempotent g ≠ 1 := fun h ↦ by
  rw [splittingIdempotent_def] at h
  refine (not_isCoprime_splittingPoly h_sep h_red).2 (isUnit_aeval_iff_isCoprime_charpoly.1 ?_)
  rw [h]
  exact isUnit_one

/-- Conjugating `g` conjugates its idempotent. -/
theorem splittingIdempotent_conj (b g : GL n F) :
    splittingIdempotent (b⁻¹ * g * b) =
      ((b⁻¹ : GL n F) : Matrix n n F) * splittingIdempotent g * (b : Matrix n n F) := by
  -- evaluation of polynomials commutes with the inner automorphism by `b⁻¹`
  have h := aeval_algHom_apply (innerAut b⁻¹).toAlgHom (g : Matrix n n F) (splittingPoly g)
  simp only [AlgEquiv.toAlgHom_apply, innerAut_apply, inv_inv] at h
  rw [splittingIdempotent_def, splittingPoly_conj, splittingIdempotent_def, Units.val_mul,
    Units.val_mul]
  exact h

/-- The parametrisation `Y ↦ 1 + e * Y * (1 - e)` of the unipotent radical attached to the
idempotent `e = splittingIdempotent g`. Its range is the *splitting radical* of `g`. -/
noncomputable def splittingRadicalHom (g : GL n F) : Multiplicative (Matrix n n F) →* GL n F :=
  (isIdempotentElem_splittingIdempotent g).radicalHom

/-- The splitting radical homomorphism is `IsIdempotentElem.radicalHom` for the idempotent
`splittingIdempotent g`. -/
theorem splittingRadicalHom_def (g : GL n F) :
    splittingRadicalHom g = (isIdempotentElem_splittingIdempotent g).radicalHom :=
  (rfl)

/-- The underlying matrix of an element of the splitting radical. -/
@[simp]
theorem coe_splittingRadicalHom (g : GL n F) (Y : Multiplicative (Matrix n n F)) :
    (splittingRadicalHom g Y : Matrix n n F) =
      1 + splittingIdempotent g * Y.toAdd * (1 - splittingIdempotent g) := by
  rw [splittingRadicalHom_def, IsIdempotentElem.coe_radicalHom]

/-- An element `a` lies in the splitting radical of `g` exactly when `a - 1` is an upper-right
block for the idempotent `splittingIdempotent g`. -/
theorem mem_range_splittingRadicalHom_iff {g a : GL n F} :
    a ∈ (splittingRadicalHom g).range ↔
      (a : Matrix n n F) - 1 ∈ TauCeti.upperBlocks F (splittingIdempotent g) := by
  rw [splittingRadicalHom_def]
  exact (isIdempotentElem_splittingIdempotent g).mem_range_radicalHom_iff

/-- Conjugating `g` conjugates its splitting radical: if `a` lies in the splitting radical of `g`,
then `b⁻¹ * a * b` lies in that of `b⁻¹ * g * b`. -/
theorem mem_range_splittingRadicalHom_conj {b g a : GL n F}
    (ha : a ∈ (splittingRadicalHom g).range) :
    b⁻¹ * a * b ∈ (splittingRadicalHom (b⁻¹ * g * b)).range := by
  obtain ⟨Y, rfl⟩ := ha
  -- naturality of `radicalHom` under the inner automorphism by `b⁻¹`
  have h := (isIdempotentElem_splittingIdempotent g).units_map_radicalHom
    (isIdempotentElem_splittingIdempotent (b⁻¹ * g * b)) (innerAut b⁻¹)
    (by rw [innerAut_apply, inv_inv, splittingIdempotent_conj]) Y
  refine ⟨.ofAdd (innerAut b⁻¹ Y.toAdd), Units.ext ?_⟩
  rw [splittingRadicalHom_def, ← h, splittingRadicalHom_def]
  simp [innerAut_apply, -map_inv]

/-- **An element of the splitting radical is recovered from its conjugate**: if `a` lies in the
splitting radical of `g`, it is the element with parameter `p(a⁻¹ g a)`, for `p` the chosen
polynomial of `g`. -/
theorem splittingRadicalHom_splittingIdempotent_conj {g a : GL n F}
    (ha : a ∈ (splittingRadicalHom g).range) :
    splittingRadicalHom g (.ofAdd (splittingIdempotent (a⁻¹ * g * a))) = a := by
  rw [splittingRadicalHom_def] at ha ⊢
  have he := isIdempotentElem_splittingIdempotent g
  have h_conj : SemiconjBy ((a⁻¹ : GL n F) : Matrix n n F) (splittingIdempotent g)
      (splittingIdempotent (a⁻¹ * g * a)) := by
    rw [SemiconjBy, splittingIdempotent_conj, Units.mul_inv_cancel_right]
  have h_one : he.radicalHom (.ofAdd (splittingIdempotent g)) = 1 := Units.ext <| by
    rw [he.coe_radicalHom, toAdd_ofAdd, he.eq, he.mul_one_sub_self, add_zero, Units.val_one]
  -- `a⁻¹` is recovered from the idempotent it conjugates `p(g)` to; the parameter `p(g)` gives `1`
  have h_inv := he.radicalHom_sub_eq_of_semiconjBy (inv_mem ha) h_conj
  rwa [ofAdd_sub, _root_.map_div, h_one, one_div, _root_.inv_inj] at h_inv

/-- A translate `j * g` of `g` by an element `j` of its splitting radical is conjugate to `g`
under the splitting radical. -/
theorem exists_splittingRadicalHom_conj {g j : GL n F}
    (hj : j ∈ (splittingRadicalHom g).range) :
    ∃ D : Multiplicative (Matrix n n F),
      (splittingRadicalHom g D)⁻¹ * g * splittingRadicalHom g D = j * g := by
  -- With `x = j * g` and `p(g)` the idempotent of `g`, the parameter `D = p(x) - p(g)` works, by
  -- `IsIdempotentElem.semiconjBy_radicalHom_aeval_sub` for the factorisation `x = j * g * 1`.
  obtain ⟨Y, rfl⟩ := hj
  have he := isIdempotentElem_splittingIdempotent g
  have h_range : splittingIdempotent g * aeval (g : Matrix n n F) (splittingPoly g) =
      aeval (g : Matrix n n F) (splittingPoly g) := by
    rw [← splittingIdempotent_def]; exact he.eq
  have h_fix : aeval (g : Matrix n n F) (splittingPoly g) * splittingIdempotent g =
      splittingIdempotent g := by
    rw [← splittingIdempotent_def]; exact he.eq
  have h_semiconj : SemiconjBy (splittingRadicalHom g (.ofAdd
      (aeval ((splittingRadicalHom g Y * g : GL n F) : Matrix n n F) (splittingPoly g) -
        aeval (g : Matrix n n F) (splittingPoly g))))
      (splittingRadicalHom g Y * g) g := by
    rw [splittingRadicalHom_def]
    exact he.semiconjBy_radicalHom_aeval_sub (k := F) h_range h_fix Y 1 (by simp)
  exact ⟨_, by rw [mul_assoc, ← h_semiconj.eq, inv_mul_cancel_left]⟩

/-- Conjugating `g` by an element `b` of its splitting radical does not change the splitting
radical. -/
theorem range_splittingRadicalHom_conj_self {g b : GL n F}
    (hb : b ∈ (splittingRadicalHom g).range) :
    (splittingRadicalHom (b⁻¹ * g * b)).range = (splittingRadicalHom g).range := by
  have h_le {g b : GL n F} (hb : b ∈ (splittingRadicalHom g).range) :
      (splittingRadicalHom g).range ≤ (splittingRadicalHom (b⁻¹ * g * b)).range := by
    intro a ha
    have h_comm : Commute a b := by
      obtain ⟨Y, rfl⟩ := ha
      obtain ⟨Z, rfl⟩ := hb
      exact (Commute.all Y Z).map (splittingRadicalHom g)
    have h_fix : b⁻¹ * a * b = a := by rw [mul_assoc, h_comm.eq, inv_mul_cancel_left]
    simpa only [h_fix] using mem_range_splittingRadicalHom_conj (b := b) ha
  -- For the other inclusion, conjugate back by `b⁻¹`, which lies in the radical of `b⁻¹ * g * b`.
  have h_back : b⁻¹⁻¹ * (b⁻¹ * g * b) * b⁻¹ = g := by group
  exact le_antisymm (by simpa only [h_back] using h_le (inv_mem (h_le hb hb))) (h_le hb)

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix Matrix.GeneralLinearGroup

/-- If the characteristic polynomial of `g ∈ GL n F` is separable and not irreducible, a cuspidal
type `(J, χ)`, with `J ≤ GL n R` read in the `R`-algebra `F`, has an element `j` whose image in
`GL n F` lies in the splitting radical of `g` and with `χ j ≠ 1`. -/
theorem IsCuspidalType.exists_mem_range_splittingRadicalHom {R F n M : Type*} [CommRing R]
    [Field F] [Algebra R F] [Fintype n] [DecidableEq n] [Nonempty n] [MulOneClass M]
    {J : Subgroup (GL n R)} {χ : J →* M} (hχ : IsCuspidalType F χ) {g : GL n F}
    (h_sep : (g : Matrix n n F).charpoly.Separable)
    (h_red : ¬Irreducible (g : Matrix n n F).charpoly) :
    ∃ j : J, map (algebraMap R F) (j : GL n R) ∈ (splittingRadicalHom g).range ∧ χ j ≠ 1 := by
  obtain ⟨j, ⟨Y, hY⟩, hχj⟩ := isCuspidalType_iff.1 hχ _ (isIdempotentElem_splittingIdempotent g)
    (splittingIdempotent_ne_zero h_sep h_red) (splittingIdempotent_ne_one h_sep h_red)
  refine ⟨j, ⟨.ofAdd Y, Units.ext ?_⟩, hχj⟩
  rw [coe_splittingRadicalHom, toAdd_ofAdd, ← hY]
  ext a b
  simp

end TauCeti
