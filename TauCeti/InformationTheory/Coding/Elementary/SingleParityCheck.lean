/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Pi
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Coordinates of the single-parity-check code

A word of the single-parity-check code `TauCeti.singleParityCheckCode R ι` is determined by its
coordinates other than one coordinate `q`: the coordinate at `q` is minus the sum of the others.
Over a ring, restriction to the coordinates other than `q` is a linear equivalence of the code
onto `{i // i ≠ q} → R`. A relabelling of the coordinates carries the code onto the code, and so
does adding the coordinates over the fibres of a surjection of the index types.

## Main definitions

* `TauCeti.singleParityCheckCodeEquiv`: restriction to the coordinates other than `q`, as a
  linear equivalence onto `{i // i ≠ q} → R`.

## Main statements

* `TauCeti.singleParityCheckCodeEquiv_symm_apply_self` and
  `TauCeti.singleParityCheckCodeEquiv_symm_apply_of_ne`: the inverse of
  `TauCeti.singleParityCheckCodeEquiv` puts minus the sum of the supplied coordinates at `q` and
  keeps the supplied coordinate at `i ≠ q`.

* `TauCeti.map_funCongrLeft_singleParityCheckCode`: a relabelling of the coordinates carries the
  single-parity-check code onto the single-parity-check code.

* `TauCeti.map_funOnFinite_linearMap_singleParityCheckCode`: adding the coordinates over the fibres
  of a surjection carries the single-parity-check code onto the single-parity-check code.

## References

W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
Press (2003), §§1.2–1.4, for the single-parity-check code.
-/

public section

namespace TauCeti

open Finset

variable (R : Type*) {ι κ : Type*} [Fintype ι]

/-- Relabelling the coordinates along a bijection `e : ι ≃ κ` carries the single-parity-check
code of length `ι` onto the single-parity-check code of length `κ`. -/
theorem map_funCongrLeft_singleParityCheckCode [Semiring R] [Fintype κ] (e : ι ≃ κ) :
    (singleParityCheckCode R ι).map
        (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] κ → R) =
      singleParityCheckCode R κ := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext z
  simp [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply, Equiv.sum_comp]

/-- Adding the coordinates over the fibres of a surjection `g : ι → κ` carries the
single-parity-check code of length `ι` onto the single-parity-check code of length `κ`. -/
theorem map_funOnFinite_linearMap_singleParityCheckCode [Semiring R] [Fintype κ] {g : ι → κ}
    (hg : Function.Surjective g) :
    (singleParityCheckCode R ι).map (FunOnFinite.linearMap R R g) = singleParityCheckCode R κ := by
  classical
  have hsum (w : ι → R) : ∑ k, FunOnFinite.linearMap R R g w k = ∑ i, w i := by
    simp only [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_fiberwise _ _ _
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_singleParityCheckCode] at hw
    rw [mem_singleParityCheckCode, hsum, hw]
  · -- Put the coordinate at `k` at a chosen point of the fibre over `k`.
    let w : ι → R := ∑ k, u k • Pi.single (Function.surjInv hg k) 1
    have hw : FunOnFinite.linearMap R R g w = u := by
      simp only [w, map_sum, map_smul, FunOnFinite.linearMap_piSingle, Function.surjInv_eq hg]
      exact (pi_eq_sum_univ' u).symm
    refine ⟨w, ?_, hw⟩
    rw [SetLike.mem_coe, mem_singleParityCheckCode, ← hsum, hw]
    exact (mem_singleParityCheckCode R _).1 hu

variable [Ring R] [DecidableEq ι]

/-- Restriction to the coordinates other than `q` is a linear equivalence of the
single-parity-check code onto `{i // i ≠ q} → R`. The inverse puts minus the sum of the other
coordinates at `q`. -/
def singleParityCheckCodeEquiv (q : ι) : singleParityCheckCode R ι ≃ₗ[R] ({i // i ≠ q} → R) where
  toFun z i := (z : ι → R) i
  map_add' z w := by
    ext i
    simp
  map_smul' c z := by
    ext i
    simp
  invFun y := ⟨fun i ↦ if h : i = q then -∑ j, y j else y ⟨i, h⟩, by
    rw [mem_singleParityCheckCode, Fintype.sum_eq_add_sum_subtype_ne _ q]
    simp [fun i : {i // i ≠ q} ↦ i.property]⟩
  left_inv z := by
    have hz := (mem_singleParityCheckCode R ι).1 z.property
    rw [Fintype.sum_eq_add_sum_subtype_ne _ q] at hz
    ext i
    by_cases h : i = q
    · subst h
      simp [eq_neg_of_add_eq_zero_left hz]
    · simp [h]
  right_inv y := by
    ext i
    simp [i.property]

/-- `singleParityCheckCodeEquiv R q` restricts a word to the coordinates other than `q`. -/
@[simp]
theorem singleParityCheckCodeEquiv_apply (q : ι) (z : singleParityCheckCode R ι)
    (i : {i // i ≠ q}) : singleParityCheckCodeEquiv R q z i = (z : ι → R) i := by
  simp [singleParityCheckCodeEquiv]

/-- The inverse of `singleParityCheckCodeEquiv R q` puts minus the sum of the supplied
coordinates at `q`. -/
@[simp]
theorem singleParityCheckCodeEquiv_symm_apply_self (q : ι) (y : {i // i ≠ q} → R) :
    ((singleParityCheckCodeEquiv R q).symm y : ι → R) q = -∑ j, y j := by
  simp [singleParityCheckCodeEquiv]

/-- The inverse of `singleParityCheckCodeEquiv R q` keeps the supplied coordinate at `i ≠ q`. -/
@[simp]
theorem singleParityCheckCodeEquiv_symm_apply_of_ne {q i : ι} (y : {i // i ≠ q} → R)
    (h : i ≠ q) : ((singleParityCheckCodeEquiv R q).symm y : ι → R) i = y ⟨i, h⟩ := by
  simp [singleParityCheckCodeEquiv, h]

end TauCeti
