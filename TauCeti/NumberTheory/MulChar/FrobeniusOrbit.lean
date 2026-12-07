/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Group.FrobeniusOrbit

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Frobenius orbits and regularity of finite-field multiplicative characters

Let `k` be a finite field of cardinality `q = Nat.card k` and `L` a finite field extension of `k`
of degree `d = Module.finrank k L`. Every multiplicative character `χ : MulChar L R` satisfies
`χ ^ (q ^ d) = χ`, so the `d`-step `q`-th-power orbit `TauCeti.frobeniusOrbit q d χ` partitions
`MulChar L R` into Frobenius orbits. A character `χ` is *regular* over `k`
(`MulChar.IsFrobeniusRegular`) when `k` is finite, `L / k` is finite, and its `d` Frobenius
conjugates `χ ^ (q ^ i)` (`0 ≤ i < d`) are pairwise distinct, equivalently when
`TauCeti.frobeniusOrbit q d χ` has cardinality `d`.

Through any injective monoid homomorphism `f : Lˣ →* MulChar L R`, regularity of `f u` is
equivalent to `(minpoly k (u : L)).natDegree = d`. Through any group isomorphism
`e : MulChar L R ≃* Lˣ`, the Frobenius orbits of regular characters of `L` over `k` correspond
bijectively (`MulChar.regularFrobeniusOrbitEquiv`) to monic irreducible polynomials `P ∈ k[X]` of
degree `d` with `P.coeff 0 ≠ 0`.

## Main definitions

* `MulChar.IsFrobeniusRegular`: a character `χ : MulChar L R` of a field extension `L / k` is
  regular over `k` if `k` is finite, `L / k` is finite, and its `Module.finrank k L` Frobenius
  conjugates `χ ^ (Nat.card k ^ i)` are pairwise distinct.
* `MulChar.regularFrobeniusOrbitEquiv`: given `e : MulChar L R ≃* Lˣ`, the bijection between monic
  irreducible polynomials `P ∈ k[X]` of degree `Module.finrank k L` with `P.coeff 0 ≠ 0` and
  Frobenius orbits of regular multiplicative characters of `L` over `k`.

## Main results

* `MulChar.isFrobeniusRegular_def`, `MulChar.isFrobeniusRegular_iff`: defining equivalences for
  `MulChar.IsFrobeniusRegular`.
* `MulChar.pow_card_pow_finrank_eq_self`: `χ ^ (Nat.card k ^ d) = χ` on a degree-`d` finite
  extension `L / k`.
* `MulChar.frobeniusOrbit_eq_of_mem`: Frobenius orbits of length `Module.finrank k L` partition
  `MulChar L R`.
* `MulChar.isFrobeniusRegular_iff_card_frobeniusOrbit`: `χ` is regular over `k` iff
  `(TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ).card = Module.finrank k L`.
* `MulChar.IsFrobeniusRegular.of_mem_frobeniusOrbit`: regularity is invariant along a Frobenius
  orbit.
* `MulChar.isFrobeniusRegular_map_iff`, `MulChar.isFrobeniusRegular_map_of_irreducible`:
  regularity of `f u` for an injective `f : Lˣ →* MulChar L R`.
* `MulChar.minpoly_equiv_props`, `MulChar.existsUnique_monic_irreducible_of_isFrobeniusRegular`,
  `MulChar.regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero`,
  `MulChar.regularFrobeniusOrbitEquiv_symm_apply`: minimal-polynomial properties and evaluation of
  `regularFrobeniusOrbitEquiv`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
-/

public section

open Polynomial

namespace MulChar

variable (k : Type*) [Field k] {L R : Type*} [Field L] [Algebra k L] [CommMonoidWithZero R]

/-- A multiplicative character `χ` of a field extension `L / k` is *regular* over `k` if `k` is
finite, `L / k` is finite, and its `Module.finrank k L` Frobenius conjugates
`χ ^ (Nat.card k ^ i)` are pairwise distinct. -/
def IsFrobeniusRegular (χ : MulChar L R) : Prop :=
  Finite k ∧ Module.Finite k L ∧
    Function.Injective (fun i : Fin (Module.finrank k L) ↦ χ ^ Nat.card k ^ (i : ℕ))

/-- Defining equivalence for `MulChar.IsFrobeniusRegular`. -/
theorem isFrobeniusRegular_def (χ : MulChar L R) :
    IsFrobeniusRegular k χ ↔
      Finite k ∧ Module.Finite k L ∧
        Function.Injective (fun i : Fin (Module.finrank k L) ↦ χ ^ Nat.card k ^ (i : ℕ)) :=
  Iff.rfl

variable [Finite k] [Finite L]

/-- Over a finite field extension `L / k`, `MulChar.IsFrobeniusRegular k χ` holds iff the
`Module.finrank k L` Frobenius conjugates `χ ^ (Nat.card k ^ i)` are pairwise distinct. -/
theorem isFrobeniusRegular_iff (χ : MulChar L R) :
    IsFrobeniusRegular k χ ↔
      Function.Injective (fun i : Fin (Module.finrank k L) ↦ χ ^ Nat.card k ^ (i : ℕ)) :=
  ⟨fun h ↦ h.right.right, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- On a finite field extension `L / k` of degree `d`, every multiplicative character satisfies
`χ ^ (Nat.card k ^ d) = χ`. -/
@[simp]
theorem pow_card_pow_finrank_eq_self (χ : MulChar L R) :
    χ ^ Nat.card k ^ Module.finrank k L = χ := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite L
  have hcard : Nat.card k ^ Module.finrank k L = Fintype.card L := by
    rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank]
  ext x
  rw [MulChar.pow_apply_coe, hcard, ← map_pow, FiniteField.pow_card]

/-- If `ψ` lies in the Frobenius orbit of `χ` over `k`, then `ψ` and `χ` have the same Frobenius
orbit. -/
theorem frobeniusOrbit_eq_of_mem {χ ψ : MulChar L R}
    (h : ψ ∈ TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ) :
    TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) ψ =
      TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ :=
  TauCeti.frobeniusOrbit_eq_of_mem Module.finrank_pos (pow_card_pow_finrank_eq_self k χ) h

/-- A multiplicative character of `L` is regular over `k` if and only if its Frobenius orbit has
cardinality `Module.finrank k L`. -/
theorem isFrobeniusRegular_iff_card_frobeniusOrbit (χ : MulChar L R) :
    IsFrobeniusRegular k χ ↔
      (TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ).card = Module.finrank k L := by
  rw [isFrobeniusRegular_iff, TauCeti.card_frobeniusOrbit_eq_iff_injOn]
  constructor
  · intro hinj i hi j hj h
    exact congrArg Fin.val (hinj (a₁ := ⟨i, Finset.mem_range.mp hi⟩)
      (a₂ := ⟨j, Finset.mem_range.mp hj⟩) h)
  · intro hinj i j h
    exact Fin.ext (hinj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) h)

/-- Every character in the Frobenius orbit of a regular character is regular. -/
theorem IsFrobeniusRegular.of_mem_frobeniusOrbit {χ ψ : MulChar L R}
    (hreg : IsFrobeniusRegular k χ)
    (hmem : ψ ∈ TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ) :
    IsFrobeniusRegular k ψ := by
  rw [isFrobeniusRegular_iff_card_frobeniusOrbit, frobeniusOrbit_eq_of_mem k hmem,
    ← isFrobeniusRegular_iff_card_frobeniusOrbit]
  exact hreg

/-- For an injective monoid homomorphism `f : Lˣ →* MulChar L R`, `f u` is regular over `k` if
and only if `u : Lˣ` has degree `Module.finrank k L` over `k`. -/
theorem isFrobeniusRegular_map_iff {f : Lˣ →* MulChar L R} (hf : Function.Injective f) (u : Lˣ) :
    IsFrobeniusRegular k (f u) ↔ (minpoly k (u : L)).natDegree = Module.finrank k L := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite L
  have hcomp : (fun i : Fin (Module.finrank k L) ↦ f u ^ Nat.card k ^ (i : ℕ)) =
      f ∘ (fun i : Fin (Module.finrank k L) ↦ u ^ Nat.card k ^ (i : ℕ)) :=
    funext fun i ↦ (map_pow f u _).symm
  have hval : (Units.val ∘ fun i : Fin (Module.finrank k L) ↦ u ^ Nat.card k ^ (i : ℕ)) =
      (fun φ : L →ₐ[k] L ↦ φ (u : L)) ∘ (fun i : Fin (Module.finrank k L) ↦
        (FiniteField.frobeniusAlgHom k L) ^ (i : ℕ)) :=
    funext fun i ↦ by
      simp [TauCeti.FiniteField.frobeniusAlgHom_pow_apply]
  rw [isFrobeniusRegular_iff, hcomp, Function.Injective.of_comp_iff hf,
    ← Function.Injective.of_comp_iff Units.val_injective, hval]
  refine ((Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgHom_pow k L)).injective_comp
    _).trans ?_
  rw [← Field.primitive_element_iff_algHom_eq_of_eval' k L
      (fun x ↦ Normal.splits (inferInstance : Normal k L) x) (u : L),
    Field.primitive_element_iff_minpoly_natDegree_eq]

/-- For an injective monoid homomorphism `f : Lˣ →* MulChar L R`, an irreducible polynomial
`P ∈ k[X]` of degree `Module.finrank k L`, and a unit root `u : Lˣ` of `P`, `f u` is regular
over `k`. -/
theorem isFrobeniusRegular_map_of_irreducible {f : Lˣ →* MulChar L R} (hf : Function.Injective f)
    {P : k[X]} (hirr : Irreducible P) (hdeg : P.natDegree = Module.finrank k L) {u : Lˣ}
    (hu : aeval (u : L) P = 0) :
    IsFrobeniusRegular k (f u) := by
  rw [isFrobeniusRegular_iff_card_frobeniusOrbit, ← hdeg]
  exact f.card_frobeniusOrbit_map hf hirr hu

/-- For a group isomorphism `e : MulChar L R ≃* Lˣ` and a regular character `χ` of `L` over `k`,
the minimal polynomial `minpoly k (e χ : L)` is monic, irreducible, of degree `Module.finrank k L`,
and has nonzero constant term. -/
theorem minpoly_equiv_props (e : MulChar L R ≃* Lˣ) {χ : MulChar L R}
    (hreg : IsFrobeniusRegular k χ) :
    (minpoly k (e χ : L)).Monic ∧ Irreducible (minpoly k (e χ : L)) ∧
      (minpoly k (e χ : L)).natDegree = Module.finrank k L ∧
      (minpoly k (e χ : L)).coeff 0 ≠ 0 := by
  have hint : IsIntegral k (e χ : L) := .of_finite k (e χ : L)
  refine ⟨minpoly.monic hint, minpoly.irreducible hint, ?_,
    minpoly.coeff_zero_ne_zero hint (e χ).ne_zero⟩
  exact (isFrobeniusRegular_map_iff k (f := e.symm.toMonoidHom) e.symm.injective (e χ)).mp
    (by simpa using hreg)

/-- Given `e : MulChar L R ≃* Lˣ`, every regular multiplicative character `χ` of `L` over `k`
arises from a unique monic irreducible polynomial `P ∈ k[X]` of degree `Module.finrank k L` with
`P.coeff 0 ≠ 0` via `e χ`. -/
theorem existsUnique_monic_irreducible_of_isFrobeniusRegular (e : MulChar L R ≃* Lˣ)
    {χ : MulChar L R} (hreg : IsFrobeniusRegular k χ) :
    ∃! P : k[X], P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0 ∧
      aeval (e χ : L) P = 0 := by
  obtain ⟨hPm, hPi, hPd, hP0⟩ := minpoly_equiv_props k e hreg
  refine ⟨minpoly k (e χ : L), ⟨hPm, hPi, hPd, hP0, minpoly.aeval k (e χ : L)⟩, ?_⟩
  rintro P ⟨hP, hirr, -, -, hu⟩
  exact minpoly.eq_of_irreducible_of_monic hirr hu hP

/-- Given a group isomorphism `e : MulChar L R ≃* Lˣ`, the bijection between monic irreducible
polynomials `P ∈ k[X]` of degree `Module.finrank k L` with `P.coeff 0 ≠ 0` and Frobenius orbits of
regular multiplicative characters of `L` over `k`. -/
noncomputable def regularFrobeniusOrbitEquiv (e : MulChar L R ≃* Lˣ) :
    {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0} ≃
      {O : Finset (MulChar L R) //
        ∃ χ : MulChar L R, IsFrobeniusRegular k χ ∧
          O = TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ} where
  toFun P :=
    have hroot : ∃ u : Lˣ, aeval (u : L) P.val = 0 :=
      P.property.right.left.exists_unit_aeval_eq_zero_of_natDegree_dvd_finrank
        P.property.right.right.right (dvd_of_eq P.property.right.right.left)
    ⟨TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm hroot.choose),
      ⟨e.symm hroot.choose,
        isFrobeniusRegular_map_of_irreducible k (f := e.symm.toMonoidHom) e.symm.injective
          P.property.right.left P.property.right.right.left hroot.choose_spec, rfl⟩⟩
  invFun O :=
    ⟨minpoly k (e O.property.choose : L), minpoly_equiv_props k e O.property.choose_spec.left⟩
  left_inv P := by
    apply Subtype.ext
    obtain ⟨hPm, hPi, hPd, -⟩ := P.property
    dsimp only
    generalize_proofs hroot hO
    set χ := hO.choose
    have hmem : e.symm.toMonoidHom (e χ) ∈
        TauCeti.frobeniusOrbit (Nat.card k) P.val.natDegree (e.symm.toMonoidHom hroot.choose) := by
      have heq : TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ =
          TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm hroot.choose) :=
        hO.choose_spec.right.symm
      rw [hPd, MulEquiv.coe_toMonoidHom, e.symm_apply_apply]
      exact heq ▸ TauCeti.mem_frobeniusOrbit_self Module.finrank_pos χ
    obtain ⟨hQm, hQi, -, -⟩ := minpoly_equiv_props k e hO.choose_spec.left
    exact (e.symm.toMonoidHom.eq_of_mem_frobeniusOrbit_map e.symm.injective
      hPm hPi hQm hQi hroot.choose_spec (minpoly.aeval k (e χ : L)) hmem).symm
  right_inv O := by
    apply Subtype.ext
    dsimp only
    obtain ⟨hreg, hO⟩ := O.property.choose_spec
    obtain ⟨-, hQi, hQd, -⟩ := minpoly_equiv_props k e hreg
    generalize_proofs _ hroot
    have h := e.symm.toMonoidHom.frobeniusOrbit_map_eq_of_aeval_eq_zero hQi
      hroot.choose_spec (minpoly.aeval k (e O.property.choose : L))
    rw [hQd, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at h
    exact h.trans hO.symm

/-- Evaluating `regularFrobeniusOrbitEquiv` on a polynomial `P` with any root `u : Lˣ` gives the
Frobenius orbit of `e.symm u`. -/
theorem regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero (e : MulChar L R ≃* Lˣ)
    (P : {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0})
    {u : Lˣ} (hu : aeval (u : L) P.val = 0) :
    (regularFrobeniusOrbitEquiv k e P).val =
      TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm u) := by
  obtain ⟨-, hPi, hPd, -⟩ := P.property
  dsimp only [regularFrobeniusOrbitEquiv, Equiv.coe_fn_mk]
  generalize_proofs hroot
  have h := e.symm.toMonoidHom.frobeniusOrbit_map_eq_of_aeval_eq_zero hPi hroot.choose_spec hu
  rwa [hPd] at h

/-- Evaluating `(regularFrobeniusOrbitEquiv k e).symm` on the Frobenius orbit of a regular
character `χ` gives `minpoly k (e χ : L)`. -/
@[simp]
theorem regularFrobeniusOrbitEquiv_symm_apply (e : MulChar L R ≃* Lˣ) {χ : MulChar L R}
    (hreg : IsFrobeniusRegular k χ) :
    ((regularFrobeniusOrbitEquiv k e).symm
      ⟨TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ, ⟨χ, hreg, rfl⟩⟩).val =
      minpoly k (e χ : L) := by
  let P : {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧
      P.coeff 0 ≠ 0} :=
    ⟨minpoly k (e χ : L), minpoly_equiv_props k e hreg⟩
  have hP : regularFrobeniusOrbitEquiv k e P =
      ⟨TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ, ⟨χ, hreg, rfl⟩⟩ := by
    apply Subtype.ext
    simpa using regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero k e P (minpoly.aeval k (e χ : L))
  rw [← hP, Equiv.symm_apply_apply]

end MulChar
