/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import TauCeti.NumberTheory.MulChar.FrobeniusOrbit
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Regular theta-characters and monic irreducible polynomials over finite fields

Let `k` be a finite field, `L` a finite field extension of `k` of degree `d = Module.finrank k L`,
`K` a nontrivial commutative `L`-algebra, and `T : MulChar K ℂ` a multiplicative character with
trivial kernel on `Lˣ`. Through the group isomorphism `MulChar.thetaCharHom T : Lˣ →* MulChar L ℂ`
(and its inverse `MulChar.thetaCharMulEquiv T hT`), the Frobenius orbits of regular characters of
`L` over `k` correspond bijectively to monic irreducible polynomials `P ∈ k[X]` of degree `d` with
`P.coeff 0 ≠ 0`.

## Main definitions

* `MulChar.regularFrobeniusOrbitEquiv`: the bijection between monic irreducible polynomials
  `P ∈ k[X]` of degree `Module.finrank k L` with `P.coeff 0 ≠ 0` and Frobenius orbits of regular
  multiplicative characters of `L` over `k`.

## Main results

* `MulChar.isFrobeniusRegular_thetaCharHom_iff`: `T.thetaCharHom u` is regular over `k` iff
  `(minpoly k (u : L)).natDegree = Module.finrank k L`.
* `MulChar.isFrobeniusRegular_thetaCharHom_of_irreducible`: for monic irreducible `P ∈ k[X]` of
  degree `Module.finrank k L` and root `u : Lˣ`, `T.thetaCharHom u` is regular over `k`.
* `MulChar.existsUnique_monic_irreducible_of_isFrobeniusRegular`: every regular character of `L`
  arises from a unique monic irreducible `P ∈ k[X]` of degree `Module.finrank k L` with
  `P.coeff 0 ≠ 0`.
* `MulChar.regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero`,
  `MulChar.regularFrobeniusOrbitEquiv_symm_apply`: evaluation of `regularFrobeniusOrbitEquiv` and
  its inverse.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* New comparison results built on `MulChar.thetaCharHom` and `MulChar.thetaCharMulEquiv` from
  `TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv` and the Frobenius-orbit lemmas of
  `TauCeti.FieldTheory.Finite.MinpolyOrbit` (whose underlying `thetaChar` construction is adapted
  from `src/Lib/LocalGL/Green/TauFunctions.lean` in `grh-lean`,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace MulChar

variable {k L K : Type*} [Field k] [Fintype k] [Field L] [Finite L] [Algebra k L]
  [CommRing K] [Nontrivial K] [Algebra L K] (T : MulChar K ℂ)

/-- When `T : MulChar K ℂ` has trivial kernel on `Lˣ`, `T.thetaCharHom u` is regular over `k` if
and only if `u : Lˣ` has degree `Module.finrank k L` over `k`. -/
theorem isFrobeniusRegular_thetaCharHom_iff
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) (u : Lˣ) :
    IsFrobeniusRegular k (T.thetaCharHom u) ↔
      (minpoly k (u : L)).natDegree = Module.finrank k L := by
  have := Fintype.ofFinite L
  have hcomp : (fun i : Fin (Module.finrank k L) ↦ T.thetaCharHom u ^ Fintype.card k ^ (i : ℕ)) =
      T.thetaCharHom ∘ (fun i : Fin (Module.finrank k L) ↦ u ^ Fintype.card k ^ (i : ℕ)) :=
    funext fun i ↦ (map_pow (T.thetaCharHom (k := L)) u _).symm
  have hval : (Units.val ∘ fun i : Fin (Module.finrank k L) ↦ u ^ Fintype.card k ^ (i : ℕ)) =
      (fun φ : L →ₐ[k] L ↦ φ (u : L)) ∘ (fun i : Fin (Module.finrank k L) ↦
        (FiniteField.frobeniusAlgHom k L) ^ (i : ℕ)) :=
    funext fun i ↦ by
      simp [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
  have hbij : Function.Bijective (fun i : Fin (Module.finrank k L) ↦
      (FiniteField.frobeniusAlgHom k L) ^ (i : ℕ)) := by
    have hEq : (fun i : Fin (Module.finrank k L) ↦ (FiniteField.frobeniusAlgHom k L) ^ (i : ℕ)) =
        (Algebra.IsAlgebraic.algEquivEquivAlgHom k L) ∘
          (fun i : Fin (Module.finrank k L) ↦
            (FiniteField.frobeniusAlgEquivOfAlgebraic k L) ^ (i : ℕ)) :=
      funext fun i ↦ AlgHom.ext fun x ↦ by
        simp [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, AlgEquiv.coe_pow,
          FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]
    rw [hEq]
    exact (Algebra.IsAlgebraic.algEquivEquivAlgHom k L).bijective.comp
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L)
  rw [isFrobeniusRegular_iff, hcomp, Function.Injective.of_comp_iff (T.thetaCharHom_injective hT),
    ← Function.Injective.of_comp_iff Units.val_injective, hval]
  refine ((Equiv.ofBijective _ hbij).injective_comp _).trans ?_
  rw [← Field.primitive_element_iff_algHom_eq_of_eval' k L
      (fun x ↦ Normal.splits (inferInstance : Normal k L) x) (u : L),
    Field.primitive_element_iff_minpoly_natDegree_eq]

/-- For an irreducible polynomial `P ∈ k[X]` of degree `Module.finrank k L` and a root `u : Lˣ` of
`P`, the character `T.thetaCharHom u` is regular over `k`. -/
theorem isFrobeniusRegular_thetaCharHom_of_irreducible
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {P : k[X]}
    (hirr : Irreducible P) (hdeg : P.natDegree = Module.finrank k L) {u : Lˣ}
    (hu : aeval (u : L) P = 0) :
    IsFrobeniusRegular k (T.thetaCharHom u) := by
  rw [isFrobeniusRegular_iff_card_frobeniusOrbit, ← hdeg, ← Nat.card_eq_fintype_card]
  exact T.thetaCharHom.card_frobeniusOrbit_map (T.thetaCharHom_injective hT) hirr hu

/-- Every regular multiplicative character `χ` of `L` over `k` arises from a unique monic
irreducible polynomial `P ∈ k[X]` of degree `Module.finrank k L` with `P.coeff 0 ≠ 0` via
`T.thetaCharMulEquiv hT χ`. -/
theorem existsUnique_monic_irreducible_of_isFrobeniusRegular
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {χ : MulChar L ℂ}
    (hreg : IsFrobeniusRegular k χ) :
    ∃! P : k[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0 ∧
      aeval (T.thetaCharMulEquiv hT χ : L) P = 0 := by
  let u : Lˣ := T.thetaCharMulEquiv hT χ
  have hχ : T.thetaCharHom u = χ := by
    rw [← T.coe_thetaCharMulEquiv_symm hT]
    exact (T.thetaCharMulEquiv hT).symm_apply_apply χ
  have hint : IsIntegral k (u : L) := .of_finite k (u : L)
  refine ⟨minpoly k (u : L), ⟨minpoly.monic hint, minpoly.irreducible hint,
    (T.isFrobeniusRegular_thetaCharHom_iff hT u).mp (hχ.symm ▸ hreg),
    minpoly.coeff_zero_ne_zero hint u.ne_zero, minpoly.aeval k (u : L)⟩, ?_⟩
  rintro P ⟨hP, hirr, -, -, hu⟩
  exact minpoly.eq_of_irreducible_of_monic hirr hu hP

/-- The bijection between monic irreducible polynomials `P ∈ k[X]` of degree `Module.finrank k L`
with `P.coeff 0 ≠ 0` and Frobenius orbits of regular multiplicative characters of `L` over `k`. -/
noncomputable def regularFrobeniusOrbitEquiv
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) :
    {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0} ≃
      {O : Finset (MulChar L ℂ) //
        ∃ χ : MulChar L ℂ, IsFrobeniusRegular k χ ∧
          O = TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ} where
  toFun P :=
    have hroot : ∃ u : Lˣ, aeval (u : L) P.val = 0 := by
      obtain ⟨_, hPi, hPd, hP0⟩ := P.property
      obtain ⟨x, hx⟩ := hPi.exists_aeval_eq_zero_of_natDegree_dvd_finrank (dvd_of_eq hPd)
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hx
        exact hP0 ((algebraMap k L).injective (by simpa using hx))
      exact ⟨Units.mk0 x hx0, hx⟩
    ⟨TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) (T.thetaCharHom hroot.choose),
      ⟨T.thetaCharHom hroot.choose,
        T.isFrobeniusRegular_thetaCharHom_of_irreducible hT P.property.right.left
          P.property.right.right.left hroot.choose_spec, rfl⟩⟩
  invFun O :=
    let χ := O.property.choose
    let hreg := O.property.choose_spec.left
    let u := T.thetaCharMulEquiv hT χ
    have hχ : T.thetaCharHom u = χ := by
      rw [← T.coe_thetaCharMulEquiv_symm hT]
      exact (T.thetaCharMulEquiv hT).symm_apply_apply χ
    have hint : IsIntegral k (u : L) := .of_finite k (u : L)
    ⟨minpoly k (u : L), minpoly.monic hint, minpoly.irreducible hint,
      (T.isFrobeniusRegular_thetaCharHom_iff hT u).mp (hχ.symm ▸ hreg),
      minpoly.coeff_zero_ne_zero hint u.ne_zero⟩
  left_inv P := by
    apply Subtype.ext
    obtain ⟨hPm, hPi, hPd, hP0⟩ := P.property
    have hroot : ∃ u : Lˣ, aeval (u : L) P.val = 0 := by
      obtain ⟨x, hx⟩ := hPi.exists_aeval_eq_zero_of_natDegree_dvd_finrank (dvd_of_eq hPd)
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hx
        exact hP0 ((algebraMap k L).injective (by simpa using hx))
      exact ⟨Units.mk0 x hx0, hx⟩
    set u₁ := hroot.choose
    have hu₁ : aeval (u₁ : L) P.val = 0 := hroot.choose_spec
    set O : {O : Finset (MulChar L ℂ) // ∃ χ : MulChar L ℂ, IsFrobeniusRegular k χ ∧
        O = TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ} :=
      ⟨TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) (T.thetaCharHom u₁),
        ⟨T.thetaCharHom u₁,
          T.isFrobeniusRegular_thetaCharHom_of_irreducible hT hPi hPd hu₁, rfl⟩⟩
    set χ := O.property.choose
    set u₂ := T.thetaCharMulEquiv hT χ
    have hχ : T.thetaCharHom u₂ = χ := by
      rw [← T.coe_thetaCharMulEquiv_symm hT]
      exact (T.thetaCharMulEquiv hT).symm_apply_apply χ
    have hmem : T.thetaCharHom u₂ ∈
        TauCeti.frobeniusOrbit (Nat.card k) P.val.natDegree (T.thetaCharHom u₁) := by
      rw [Nat.card_eq_fintype_card, hPd, hχ]
      have hO : TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ =
          TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) (T.thetaCharHom u₁) :=
        O.property.choose_spec.right.symm
      exact hO ▸ TauCeti.mem_frobeniusOrbit_self Module.finrank_pos χ
    have hint₂ : IsIntegral k (u₂ : L) := .of_finite k (u₂ : L)
    exact (T.thetaCharHom.eq_of_mem_frobeniusOrbit_map (T.thetaCharHom_injective hT)
      hPm hPi (minpoly.monic hint₂) (minpoly.irreducible hint₂)
      hu₁ (minpoly.aeval k (u₂ : L)) hmem).symm
  right_inv O := by
    apply Subtype.ext
    dsimp only
    set χ := O.property.choose
    obtain ⟨hreg, hO⟩ := O.property.choose_spec
    set u := T.thetaCharMulEquiv hT χ
    have hχ : T.thetaCharHom u = χ := by
      rw [← T.coe_thetaCharMulEquiv_symm hT]
      exact (T.thetaCharMulEquiv hT).symm_apply_apply χ
    have hint : IsIntegral k (u : L) := .of_finite k (u : L)
    have hdeg : (minpoly k (u : L)).natDegree = Module.finrank k L :=
      (T.isFrobeniusRegular_thetaCharHom_iff hT u).mp (hχ.symm ▸ hreg)
    generalize_proofs _ hroot
    have h := T.thetaCharHom.frobeniusOrbit_map_eq_of_aeval_eq_zero (minpoly.irreducible hint)
      hroot.choose_spec (minpoly.aeval k (u : L))
    rw [Nat.card_eq_fintype_card, hdeg, hχ] at h
    exact h.trans hO.symm

/-- Evaluating `regularFrobeniusOrbitEquiv` on a polynomial `P` with any root `u : Lˣ` gives the
Frobenius orbit of `T.thetaCharHom u`. -/
theorem regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1)
    (P : {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0})
    {u : Lˣ} (hu : aeval (u : L) P.val = 0) :
    (T.regularFrobeniusOrbitEquiv hT P).val =
      TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) (T.thetaCharHom u) := by
  obtain ⟨_, hPi, hPd, _⟩ := P.property
  dsimp only [regularFrobeniusOrbitEquiv, Equiv.coe_fn_mk]
  generalize_proofs hroot
  have h := T.thetaCharHom.frobeniusOrbit_map_eq_of_aeval_eq_zero hPi hroot.choose_spec hu
  rwa [Nat.card_eq_fintype_card, hPd] at h

/-- Evaluating `(T.regularFrobeniusOrbitEquiv hT).symm` on the Frobenius orbit of a regular
character `χ` gives `minpoly k (T.thetaCharMulEquiv hT χ : L)`. -/
@[simp]
theorem regularFrobeniusOrbitEquiv_symm_apply
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {χ : MulChar L ℂ}
    (hreg : IsFrobeniusRegular k χ) :
    ((T.regularFrobeniusOrbitEquiv hT).symm
      ⟨TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ, ⟨χ, hreg, rfl⟩⟩).val =
      minpoly k (T.thetaCharMulEquiv hT χ : L) := by
  let u : Lˣ := T.thetaCharMulEquiv hT χ
  have hχ : T.thetaCharHom u = χ := by
    rw [← T.coe_thetaCharMulEquiv_symm hT]
    exact (T.thetaCharMulEquiv hT).symm_apply_apply χ
  have hint : IsIntegral k (u : L) := .of_finite k (u : L)
  let P : {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧
      P.coeff 0 ≠ 0} :=
    ⟨minpoly k (u : L), minpoly.monic hint, minpoly.irreducible hint,
      (T.isFrobeniusRegular_thetaCharHom_iff hT u).mp (hχ.symm ▸ hreg),
      minpoly.coeff_zero_ne_zero hint u.ne_zero⟩
  have hP : T.regularFrobeniusOrbitEquiv hT P =
      ⟨TauCeti.frobeniusOrbit (Fintype.card k) (Module.finrank k L) χ, ⟨χ, hreg, rfl⟩⟩ := by
    apply Subtype.ext
    rw [T.regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero hT P (minpoly.aeval k (u : L)), hχ]
  rw [← hP, Equiv.symm_apply_apply]

end MulChar
