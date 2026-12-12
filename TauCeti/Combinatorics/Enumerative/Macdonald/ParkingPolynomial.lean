/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Tactic.Order

/-!
# Finite parking polynomials

This file defines finite-alphabet parking polynomials using Dyck area sequences,
decreasing vertical labels, and ordered attacks. It also proves the size-one
formula identifying the parking polynomial with the sum of the alphabet
variables.
-/

@[expose] public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

open scoped BigOperators

/-- Integer polynomial coefficients in the two independent parameters `q` and `t`. -/
abbrev Coefficients := MvPolynomial (Fin 2) ℤ

/-- Finite-alphabet polynomials over the `q,t` coefficient ring. -/
abbrev ParkingPoly (m : ℕ) := MvPolynomial (Fin m) Coefficients

/-- The dinv parameter. -/
def q : Coefficients := MvPolynomial.X 0

/-- The area parameter. -/
def t : Coefficients := MvPolynomial.X 1

/-- Area sequences of paths above the diagonal, indexed by zero-based rows. -/
def DyckArea {n : ℕ} (a : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, (a i).val ≤ i.val) ∧
  ∀ i j : Fin n, j.val = i.val + 1 → (a j).val ≤ (a i).val + 1

/-- Decreasing labels on successive vertical north steps. -/
def wordParking {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    i.val + 1 - (a i).val = j.val + 1 - (a j).val → w j < w i

/-- The ordered primary and secondary attacks between two rows of an area sequence. -/
def attack {n : ℕ} (a : Fin n → Fin n) (i j : Fin n) : Prop :=
  (i < j ∧ a i = a j) ∨ (j < i ∧ (a j).val = (a i).val + 1)

/-- The sum of a Dyck area sequence. -/
def area {n : ℕ} (a : Fin n → Fin n) : ℕ := ∑ i, (a i).val

/-- The number of ordered attacks whose word labels are strictly decreasing. -/
def wordDinv {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun ij : Fin n × Fin n ↦
    attack a ij.fst ij.snd ∧ w ij.snd < w ij.fst)).card

/-- The finite parking polynomial weighted by dinv, area, and word-label monomials. -/
def parkingPolynomial (n m : ℕ) : ParkingPoly m := by
  classical
  exact ∑ a ∈ (Finset.univ.filter (fun a : Fin n → Fin n ↦ DyckArea a)),
    ∑ w ∈ (Finset.univ.filter (fun w : Fin n → Fin m ↦ wordParking a w)),
      MvPolynomial.C (q ^ wordDinv a w * t ^ area a) * ∏ i, MvPolynomial.X (w i)

private lemma dyckArea_fin_one (a : Fin 1 → Fin 1) : DyckArea a := by
  constructor
  · intro i
    omega
  · intro i j hij
    omega

private lemma wordParking_fin_one (a : Fin 1 → Fin 1) (w : Fin 1 → Fin m) :
    wordParking a w := by
  intro i j hij _
  omega

private lemma not_attack_fin_one (a : Fin 1 → Fin 1) (i j : Fin 1) :
    ¬ attack a i j := by
  simp only [attack, not_or, not_and]
  constructor <;> intro _ <;> omega

private lemma wordDinv_fin_one (a : Fin 1 → Fin 1) (w : Fin 1 → Fin m) :
    wordDinv a w = 0 := by
  classical
  simp [wordDinv, not_attack_fin_one]

private lemma area_fin_one (a : Fin 1 → Fin 1) : area a = 0 := by
  simp [area]

private lemma prod_X_fin_one (w : Fin 1 → Fin m) :
    (∏ i : Fin 1, (MvPolynomial.X (w i) : ParkingPoly m)) =
      (MvPolynomial.X (w 0) : ParkingPoly m) := by
  simp

/-- The size-one parking polynomial is the sum of the finite alphabet variables. -/
theorem parkingPolynomial_one (m : ℕ) :
    parkingPolynomial 1 m = ∑ i : Fin m, MvPolynomial.X i := by
  classical
  have hlabels :
      (∑ w : Fin 1 → Fin m, (MvPolynomial.X (w 0) : ParkingPoly m)) =
        ∑ i : Fin m, (MvPolynomial.X i : ParkingPoly m) := by
    simpa using
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin m))
        (fun i : Fin m ↦ (MvPolynomial.X i : ParkingPoly m)))
  simpa [parkingPolynomial, dyckArea_fin_one, wordParking_fin_one,
    wordDinv_fin_one, area_fin_one, prod_X_fin_one] using hlabels

end

end TauCeti.MacdonaldParkingFunctions
