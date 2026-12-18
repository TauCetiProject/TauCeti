/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Tactic.Order
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite parking polynomials

This file defines finite-alphabet parking polynomials using Dyck area sequences,
decreasing vertical labels, and ordered attacks. It also proves the size-one
formula identifying the parking polynomial with the sum of the alphabet
variables.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §2.2.
* J. Haglund, M. Haiman, N. Loehr, J. B. Remmel and A. Ulyanov, *A combinatorial formula for
  the character of the diagonal coinvariants*, arXiv:math/0310424.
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

/-- The two-row area sequence `[0, 1]` satisfies both Dyck-area conditions. -/
theorem dyckArea_zero_one : DyckArea (fun i : Fin 2 ↦ i) := by
  constructor
  · intro i
    exact le_rfl
  · intro i j _hij
    omega

/-- The sequence `[0, 0, 2]` satisfies every row bound but fails the adjacent-row bound. -/
theorem rowBounds_zero_zero_two_and_not_dyckArea :
    (∀ i : Fin 3, ((if i = 2 then 2 else 0 : Fin 3)).val ≤ i.val) ∧
      ¬ DyckArea (fun i : Fin 3 ↦ if i = 2 then 2 else 0) := by
  constructor
  · intro i
    split_ifs <;> omega
  · intro h
    have hadj := h.2 (1 : Fin 3) (2 : Fin 3) (by decide)
    simp at hadj

/-- On area sequence `[0, 1]`, decreasing labels `[1, 0]` form a parking word. -/
theorem wordParking_zero_one_one_zero :
    wordParking (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ 1 - i) := by
  intro i j hij _
  have hi : i = 0 := by
    apply Fin.ext
    omega
  have hj : j = 1 := by
    apply Fin.ext
    omega
  subst i
  subst j
  decide

/-- On area sequence `[0, 1]`, increasing labels `[0, 1]` do not form a parking word. -/
theorem not_wordParking_zero_one_zero_one :
    ¬ wordParking (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i) := by
  intro h
  have hlabels := h (0 : Fin 2) (1 : Fin 2) (by decide) (by decide)
  simp at hlabels

/-- Rows zero and one form a primary attack in the constant two-row area sequence. -/
theorem primaryAttack_zero_zero : attack (fun _ : Fin 2 ↦ 0) 0 1 := by
  exact Or.inl ⟨by decide, rfl⟩

/-- Rows two and one form a secondary attack in area sequence `[0, 1, 0]`. -/
theorem secondaryAttack_zero_one_zero :
    attack (fun i : Fin 3 ↦ if i = 1 then 1 else 0) 2 1 := by
  exact Or.inr ⟨by decide, by decide⟩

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
    wordDinv_fin_one, area_fin_one, Fin.prod_univ_one] using hlabels

end

end TauCeti.MacdonaldParkingFunctions
