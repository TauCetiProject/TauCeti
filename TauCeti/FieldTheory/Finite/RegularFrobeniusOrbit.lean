/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Group.Frobenius.Orbit

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.FieldTheory.Finite.Frobenius.Basic
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Regular Frobenius orbits and monic irreducible polynomials over finite fields

Let `k` be a finite field of cardinality `q = Nat.card k` and `L` a finite field extension of `k`
of degree `d = Module.finrank k L`. An element `a` of a monoid `M` is *Frobenius-regular* for
`L / k` (`TauCeti.IsFrobeniusRegular k L a`) when `k` is finite, `L / k` is finite, and its `d`
Frobenius conjugates `a ^ (q ^ i)` (`0 ≤ i < d`) are pairwise distinct, equivalently when
`TauCeti.frobeniusOrbit q d a` has cardinality `d`.

Through any injective monoid homomorphism `f : Lˣ →* M`, regularity of `f u` is equivalent to
`(minpoly k (u : L)).natDegree = d`. Through any group isomorphism `e : M ≃* Lˣ` (in particular
`MulEquiv.refl Lˣ` for `Lˣ` itself, or `MulChar.thetaCharMulEquiv T hT` for finite-field
multiplicative characters), the Frobenius orbits of regular elements of `M` correspond bijectively
(`TauCeti.regularFrobeniusOrbitEquiv`) to monic irreducible polynomials `P ∈ k[X]` of degree `d`
with `P.coeff 0 ≠ 0`, and an element `a : M` lies in the orbit attached to `P` if and only if
`aeval (e a : L) P = 0`.

## Main definitions

* `TauCeti.IsFrobeniusRegular`: an element `a : M` is Frobenius-regular for `L / k` if `k` is
  finite, `L / k` is finite, and its `Module.finrank k L` Frobenius powers `a ^ (Nat.card k ^ i)`
  are pairwise distinct.
* `TauCeti.RegularFrobeniusPoly`: the subtype of monic irreducible polynomials `P ∈ k[X]` of
  degree `Module.finrank k L` with `P.coeff 0 ≠ 0`.
* `TauCeti.regularFrobeniusOrbitEquiv`: given `e : M ≃* Lˣ`, the bijection between
  `TauCeti.RegularFrobeniusPoly k L` and Frobenius orbits of regular elements of `M`.

## Main results

* `TauCeti.isFrobeniusRegular_def`, `TauCeti.isFrobeniusRegular_iff`: defining equivalences for
  `TauCeti.IsFrobeniusRegular`.
* `TauCeti.isFrobeniusRegular_iff_card_frobeniusOrbit`,
  `TauCeti.IsFrobeniusRegular.of_mem_frobeniusOrbit`: cardinality characterization and orbit
  invariance of regularity.
* `TauCeti.IsFrobeniusRegular.map_iff_natDegree_minpoly`,
  `TauCeti.IsFrobeniusRegular.map_of_aeval_eq_zero`,
  `TauCeti.IsFrobeniusRegular.natDegree_minpoly`: regularity along injective homomorphisms
  `Lˣ →* M` and minimal-polynomial degree along isomorphisms `M ≃* Lˣ`.
* `TauCeti.regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero`,
  `TauCeti.mem_regularFrobeniusOrbitEquiv_iff`, `TauCeti.regularFrobeniusOrbitEquiv_symm_apply`:
  evaluation and membership characterization of `regularFrobeniusOrbitEquiv`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
-/

public section

open Polynomial

namespace TauCeti

variable (k L : Type*) [Field k] [Field L] [Algebra k L]

/-- An element `a` of a monoid `M` is *Frobenius-regular* for `L / k` if `k` is finite, `L / k`
is finite, and its `Module.finrank k L` Frobenius powers `a ^ (Nat.card k ^ i)` are pairwise
distinct. -/
def IsFrobeniusRegular {M : Type*} [Monoid M] (a : M) : Prop :=
  Finite k ∧ Module.Finite k L ∧
    Function.Injective (fun i : Fin (Module.finrank k L) ↦ a ^ Nat.card k ^ (i : ℕ))

/-- Defining equivalence for `TauCeti.IsFrobeniusRegular`. -/
theorem isFrobeniusRegular_def {M : Type*} [Monoid M] (a : M) :
    IsFrobeniusRegular k L a ↔
      Finite k ∧ Module.Finite k L ∧
        Function.Injective (fun i : Fin (Module.finrank k L) ↦ a ^ Nat.card k ^ (i : ℕ)) :=
  Iff.rfl

/-- Monic irreducible polynomials `P ∈ k[X]` of degree `Module.finrank k L` with nonzero constant
term (`P.coeff 0 ≠ 0`). -/
abbrev RegularFrobeniusPoly :=
  {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0}

namespace RegularFrobeniusPoly

variable {k L}

/-- A polynomial in `RegularFrobeniusPoly k L` is monic. -/
theorem monic (P : RegularFrobeniusPoly k L) : P.val.Monic :=
  let ⟨hPm, _, _, _⟩ := P.property; hPm

/-- A polynomial in `RegularFrobeniusPoly k L` is irreducible. -/
theorem irreducible (P : RegularFrobeniusPoly k L) : Irreducible P.val :=
  let ⟨_, hPi, _, _⟩ := P.property; hPi

/-- A polynomial in `RegularFrobeniusPoly k L` has degree `Module.finrank k L`. -/
theorem natDegree_eq (P : RegularFrobeniusPoly k L) : P.val.natDegree = Module.finrank k L :=
  let ⟨_, _, hPd, _⟩ := P.property; hPd

/-- A polynomial in `RegularFrobeniusPoly k L` has nonzero constant term. -/
theorem coeff_zero_ne_zero (P : RegularFrobeniusPoly k L) : P.val.coeff 0 ≠ 0 :=
  let ⟨_, _, _, hP0⟩ := P.property; hP0

end RegularFrobeniusPoly

variable [Finite L]

private theorem exists_unit_root (P : RegularFrobeniusPoly k L) :
    ∃ u : Lˣ, aeval (u : L) P.val = 0 :=
  P.irreducible.exists_unit_aeval_eq_zero_of_natDegree_dvd_finrank
    P.coeff_zero_ne_zero (dvd_of_eq P.natDegree_eq)

private noncomputable def chosenUnitRoot (P : RegularFrobeniusPoly k L) : Lˣ :=
  (exists_unit_root k L P).choose

private theorem aeval_chosenUnitRoot (P : RegularFrobeniusPoly k L) :
    aeval (chosenUnitRoot k L P : L) P.val = 0 :=
  (exists_unit_root k L P).choose_spec

variable [Finite k]

/-- Over a finite field extension `L / k`, `TauCeti.IsFrobeniusRegular k L a` holds iff the
`Module.finrank k L` Frobenius powers `a ^ (Nat.card k ^ i)` are pairwise distinct. -/
theorem isFrobeniusRegular_iff {M : Type*} [Monoid M] (a : M) :
    IsFrobeniusRegular k L a ↔
      Function.Injective (fun i : Fin (Module.finrank k L) ↦ a ^ Nat.card k ^ (i : ℕ)) :=
  ⟨fun h ↦ h.right.right, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- An element `a : M` is Frobenius-regular for `L / k` if and only if its Frobenius orbit has
cardinality `Module.finrank k L`. -/
theorem isFrobeniusRegular_iff_card_frobeniusOrbit {M : Type*} [Monoid M] (a : M) :
    IsFrobeniusRegular k L a ↔
      (frobeniusOrbit (Nat.card k) (Module.finrank k L) a).card = Module.finrank k L := by
  rw [isFrobeniusRegular_iff, card_frobeniusOrbit_eq_iff_injOn]
  constructor
  · intro hinj i hi j hj h
    exact congrArg Fin.val (hinj (a₁ := ⟨i, Finset.mem_range.mp hi⟩)
      (a₂ := ⟨j, Finset.mem_range.mp hj⟩) h)
  · intro hinj i j h
    exact Fin.ext (hinj (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) h)

/-- If `a` is fixed by the `Nat.card k ^ Module.finrank k L`-th power map and is regular, then
every element in its Frobenius orbit is regular. -/
theorem IsFrobeniusRegular.of_mem_frobeniusOrbit {M : Type*} [Monoid M] {a b : M}
    (hreg : IsFrobeniusRegular k L a) (hfix : a ^ (Nat.card k ^ Module.finrank k L) = a)
    (hmem : b ∈ frobeniusOrbit (Nat.card k) (Module.finrank k L) a) :
    IsFrobeniusRegular k L b := by
  rw [isFrobeniusRegular_iff_card_frobeniusOrbit,
    frobeniusOrbit_eq_of_mem Module.finrank_pos hfix hmem,
    ← isFrobeniusRegular_iff_card_frobeniusOrbit]
  exact hreg

/-- For an injective monoid homomorphism `f : Lˣ →* M`, `f u` is Frobenius-regular for `L / k` if
and only if `u : Lˣ` has degree `Module.finrank k L` over `k`. -/
theorem IsFrobeniusRegular.map_iff_natDegree_minpoly {M : Type*} [Monoid M] {f : Lˣ →* M}
    (hf : Function.Injective f) (u : Lˣ) :
    IsFrobeniusRegular k L (f u) ↔ (minpoly k (u : L)).natDegree = Module.finrank k L := by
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

/-- For an injective monoid homomorphism `f : Lˣ →* M`, an irreducible polynomial `P ∈ k[X]` of
degree `Module.finrank k L`, and a unit root `u : Lˣ` of `P`, `f u` is Frobenius-regular for
`L / k`. -/
theorem IsFrobeniusRegular.map_of_aeval_eq_zero {M : Type*} [Monoid M] {f : Lˣ →* M}
    (hf : Function.Injective f) {P : k[X]} (hirr : Irreducible P)
    (hdeg : P.natDegree = Module.finrank k L) {u : Lˣ} (hu : aeval (u : L) P = 0) :
    IsFrobeniusRegular k L (f u) := by
  rw [isFrobeniusRegular_iff_card_frobeniusOrbit, ← hdeg]
  exact f.card_frobeniusOrbit_map hf hirr hu

/-- For a group isomorphism `e : M ≃* Lˣ` and a Frobenius-regular element `a : M`, the minimal
polynomial of `e a : L` over `k` has degree `Module.finrank k L`. -/
theorem IsFrobeniusRegular.natDegree_minpoly {M : Type*} [Monoid M] (e : M ≃* Lˣ) {a : M}
    (hreg : IsFrobeniusRegular k L a) :
    (minpoly k (e a : L)).natDegree = Module.finrank k L :=
  (IsFrobeniusRegular.map_iff_natDegree_minpoly k L (f := e.symm.toMonoidHom) e.symm.injective
    (e a)).mp (by simpa using hreg)

private noncomputable def regularFrobeniusOrbitOfPoly {M : Type*} [Monoid M] (e : M ≃* Lˣ)
    (P : RegularFrobeniusPoly k L) :
    {O : Finset M // ∃ a : M, IsFrobeniusRegular k L a ∧
      O = frobeniusOrbit (Nat.card k) (Module.finrank k L) a} :=
  ⟨frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm (chosenUnitRoot k L P)),
    ⟨e.symm (chosenUnitRoot k L P), by
      simpa [MulEquiv.coe_toMonoidHom] using
        IsFrobeniusRegular.map_of_aeval_eq_zero k L (f := e.symm.toMonoidHom) e.symm.injective
          P.irreducible P.natDegree_eq (aeval_chosenUnitRoot k L P), rfl⟩⟩

private theorem regularFrobeniusOrbitOfPoly_eq_of_aeval_eq_zero {M : Type*} [Monoid M]
    (e : M ≃* Lˣ) (P : RegularFrobeniusPoly k L) {u : Lˣ} (hu : aeval (u : L) P.val = 0) :
    (regularFrobeniusOrbitOfPoly k L e P).val =
      frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm u) := by
  have h := e.symm.toMonoidHom.frobeniusOrbit_map_eq_of_aeval_eq_zero P.irreducible
    (aeval_chosenUnitRoot k L P) hu
  simpa [regularFrobeniusOrbitOfPoly, MulEquiv.coe_toMonoidHom, P.natDegree_eq] using h

private noncomputable def minpolyOfRegular {M : Type*} [Monoid M] (e : M ≃* Lˣ) {a : M}
    (hreg : IsFrobeniusRegular k L a) : RegularFrobeniusPoly k L :=
  have hint : IsIntegral k (e a : L) := .of_finite k (e a : L)
  ⟨minpoly k (e a : L), minpoly.monic hint, minpoly.irreducible hint,
    hreg.natDegree_minpoly k L e, minpoly.coeff_zero_ne_zero hint (e a).ne_zero⟩

/-- Given `e : M ≃* Lˣ`, the bijection between monic irreducible polynomials `P ∈ k[X]` of degree
`Module.finrank k L` with `P.coeff 0 ≠ 0` and Frobenius orbits of regular elements of `M`. -/
noncomputable def regularFrobeniusOrbitEquiv {M : Type*} [Monoid M] (e : M ≃* Lˣ) :
    RegularFrobeniusPoly k L ≃
      {O : Finset M // ∃ a : M, IsFrobeniusRegular k L a ∧
        O = frobeniusOrbit (Nat.card k) (Module.finrank k L) a} where
  toFun := regularFrobeniusOrbitOfPoly k L e
  invFun O := minpolyOfRegular k L e O.property.choose_spec.left
  left_inv P := by
    apply Subtype.ext
    obtain ⟨u, hu⟩ := exists_unit_root k L P
    set O := regularFrobeniusOrbitOfPoly k L e P
    set a := O.property.choose
    have hO : O.val = frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm u) :=
      regularFrobeniusOrbitOfPoly_eq_of_aeval_eq_zero k L e P hu
    have hmem : e.symm.toMonoidHom (e a) ∈
        frobeniusOrbit (Nat.card k) P.val.natDegree (e.symm.toMonoidHom u) := by
      have ha : a ∈ O.val :=
        O.property.choose_spec.right ▸ mem_frobeniusOrbit_self Module.finrank_pos a
      simpa [P.natDegree_eq, hO] using ha
    have hint : IsIntegral k (e a : L) := .of_finite k (e a : L)
    exact (e.symm.toMonoidHom.eq_of_mem_frobeniusOrbit_map e.symm.injective
      P.monic P.irreducible (minpoly.monic hint) (minpoly.irreducible hint) hu
      (minpoly.aeval k (e a : L)) hmem).symm
  right_inv O := by
    apply Subtype.ext
    set a := O.property.choose
    obtain ⟨hreg, hO⟩ := O.property.choose_spec
    have h := regularFrobeniusOrbitOfPoly_eq_of_aeval_eq_zero k L e
      (minpolyOfRegular k L e hreg) (minpoly.aeval k (e a : L))
    rw [e.symm_apply_apply] at h
    exact h.trans hO.symm

/-- Evaluating `regularFrobeniusOrbitEquiv` on a polynomial `P` with any root `u : Lˣ` gives the
Frobenius orbit of `e.symm u`. -/
theorem regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero {M : Type*} [Monoid M] (e : M ≃* Lˣ)
    (P : RegularFrobeniusPoly k L) {u : Lˣ} (hu : aeval (u : L) P.val = 0) :
    (regularFrobeniusOrbitEquiv k L e P).val =
      frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm u) :=
  regularFrobeniusOrbitOfPoly_eq_of_aeval_eq_zero k L e P hu

/-- An element `a : M` lies in the Frobenius orbit attached to `P` by
`regularFrobeniusOrbitEquiv k L e` if and only if `e a` is a root of `P`. -/
@[simp]
theorem mem_regularFrobeniusOrbitEquiv_iff {M : Type*} [Monoid M] (e : M ≃* Lˣ)
    (P : RegularFrobeniusPoly k L) (a : M) :
    a ∈ (regularFrobeniusOrbitEquiv k L e P).val ↔ aeval (e a : L) P.val = 0 := by
  classical
  obtain ⟨u, hu⟩ := exists_unit_root k L P
  have horb : frobeniusOrbit (Nat.card k) (Module.finrank k L) (e.symm u) =
      (frobeniusOrbit (Nat.card k) P.val.natDegree u).image e.symm := by
    simpa [P.natDegree_eq, MulEquiv.coe_toMonoidHom] using
      (e.symm.toMonoidHom.image_frobeniusOrbit (Nat.card k) P.val.natDegree u).symm
  rw [regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero k L e P hu, horb, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : (v : L) ∈ (P.val.aroots L).toFinset := by
      rw [← TauCeti.FiniteField.image_val_frobeniusOrbit_eq_aroots_toFinset P.irreducible hu]
      exact Finset.mem_image_of_mem Units.val hv
    simpa [P.irreducible.ne_zero] using Multiset.mem_toFinset.mp hv'
  · intro ha
    have ha' : (e a : L) ∈ (frobeniusOrbit (Nat.card k) P.val.natDegree u).image Units.val := by
      rw [TauCeti.FiniteField.image_val_frobeniusOrbit_eq_aroots_toFinset P.irreducible hu,
        Multiset.mem_toFinset]
      simpa [P.irreducible.ne_zero] using ha
    obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp ha'
    exact ⟨v, hv, by simpa using congrArg e.symm (Units.val_injective hveq)⟩

/-- Evaluating `(regularFrobeniusOrbitEquiv k L e).symm` on the Frobenius orbit of a regular
element `a : M` gives `minpoly k (e a : L)`. -/
@[simp]
theorem regularFrobeniusOrbitEquiv_symm_apply {M : Type*} [Monoid M] (e : M ≃* Lˣ) {a : M}
    (hreg : IsFrobeniusRegular k L a) :
    ((regularFrobeniusOrbitEquiv k L e).symm
      ⟨frobeniusOrbit (Nat.card k) (Module.finrank k L) a, ⟨a, hreg, rfl⟩⟩).val =
      minpoly k (e a : L) := by
  have hP : regularFrobeniusOrbitEquiv k L e (minpolyOfRegular k L e hreg) =
      ⟨frobeniusOrbit (Nat.card k) (Module.finrank k L) a, ⟨a, hreg, rfl⟩⟩ := by
    apply Subtype.ext
    simpa using regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero k L e
      (minpolyOfRegular k L e hreg) (minpoly.aeval k (e a : L))
  rw [← hP, Equiv.symm_apply_apply]
  simp [minpolyOfRegular]

end TauCeti
