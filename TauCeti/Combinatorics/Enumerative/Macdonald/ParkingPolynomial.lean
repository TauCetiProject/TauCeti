/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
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

public section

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

/-- The dinv parameter is the first coefficient variable. -/
theorem q_def : q = MvPolynomial.X 0 :=
  (rfl)

/-- The area parameter is the second coefficient variable. -/
theorem t_def : t = MvPolynomial.X 1 :=
  (rfl)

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

/-- Unfolding `DyckArea` into its row and adjacent-row bounds. -/
theorem dyckArea_iff {n : ℕ} (a : Fin n → Fin n) :
    DyckArea a ↔ (∀ i : Fin n, (a i).val ≤ i.val) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → (a j).val ≤ (a i).val + 1 :=
  (Iff.rfl)

/-- Unfolding `wordParking`: labels decrease along successive vertical steps. -/
theorem wordParking_iff {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) :
    wordParking a w ↔ ∀ i j : Fin n, j.val = i.val + 1 →
      i.val + 1 - (a i).val = j.val + 1 - (a j).val → w j < w i :=
  (Iff.rfl)

/-- Unfolding `attack` into primary and secondary attacks. -/
theorem attack_iff {n : ℕ} (a : Fin n → Fin n) (i j : Fin n) :
    attack a i j ↔ (i < j ∧ a i = a j) ∨ (j < i ∧ (a j).val = (a i).val + 1) :=
  (Iff.rfl)

/-- `area` is the sum of the area sequence. -/
theorem area_def {n : ℕ} (a : Fin n → Fin n) : area a = ∑ i, (a i).val :=
  (rfl)

open Classical in
/-- `wordDinv` counts the attacks whose labels decrease. -/
theorem wordDinv_eq_card {n m : ℕ} (a : Fin n → Fin n) (w : Fin n → Fin m) :
    wordDinv a w = (Finset.univ.filter (fun ij : Fin n × Fin n ↦
      attack a ij.fst ij.snd ∧ w ij.snd < w ij.fst)).card :=
  (rfl)

open Classical in
/-- `parkingPolynomial` as a double sum over Dyck area sequences and parking words. -/
theorem parkingPolynomial_eq_sum (n m : ℕ) :
    parkingPolynomial n m =
      ∑ a ∈ (Finset.univ.filter (fun a : Fin n → Fin n ↦ DyckArea a)),
        ∑ w ∈ (Finset.univ.filter (fun w : Fin n → Fin m ↦ wordParking a w)),
          MvPolynomial.C (q ^ wordDinv a w * t ^ area a) * ∏ i, MvPolynomial.X (w i) :=
  (rfl)

-- The two-row area sequence `[0, 1]` satisfies both Dyck-area conditions.
example : DyckArea (fun i : Fin 2 ↦ i) := by
  constructor
  · intro i
    exact le_rfl
  · intro i j _hij
    omega

-- The sequence `[0, 0, 2]` satisfies every row bound but fails the adjacent-row bound.
example :
    (∀ i : Fin 3, ((if i = 2 then 2 else 0 : Fin 3)).val ≤ i.val) ∧
      ¬ DyckArea (fun i : Fin 3 ↦ if i = 2 then 2 else 0) := by
  constructor
  · intro i
    split_ifs <;> omega
  · intro h
    have hadj := h.2 (1 : Fin 3) (2 : Fin 3) (by decide)
    simp at hadj

-- On area sequence `[0, 1]`, decreasing labels `[1, 0]` form a parking word.
example :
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

-- On area sequence `[0, 1]`, increasing labels `[0, 1]` do not form a parking word.
example :
    ¬ wordParking (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i) := by
  intro h
  have hlabels := h (0 : Fin 2) (1 : Fin 2) (by decide) (by decide)
  simp at hlabels

-- Rows zero and one form a primary attack in the constant two-row area sequence.
example : attack (fun _ : Fin 2 ↦ 0) 0 1 := by
  exact Or.inl ⟨by decide, rfl⟩

-- Rows two and one form a secondary attack in area sequence `[0, 1, 0]`.
example :
    attack (fun i : Fin 3 ↦ if i = 1 then 1 else 0) 2 1 := by
  exact Or.inr ⟨by decide, by decide⟩

/-- Every size-one sequence is a Dyck area sequence. -/
@[simp]
theorem dyckArea_fin_one (a : Fin 1 → Fin 1) : DyckArea a := by
  constructor
  · intro i
    omega
  · intro i j hij
    omega

/-- Every size-one word is a parking word. -/
@[simp]
theorem wordParking_fin_one (a : Fin 1 → Fin 1) (w : Fin 1 → Fin m) :
    wordParking a w := by
  intro i j hij _
  omega

/-- There are no attacks in a size-one area sequence. -/
@[simp]
theorem not_attack_fin_one (a : Fin 1 → Fin 1) (i j : Fin 1) :
    ¬ attack a i j := by
  simp only [attack, not_or, not_and]
  constructor <;> intro _ <;> omega

/-- Size-one parking words have dinv zero. -/
@[simp]
theorem wordDinv_fin_one (a : Fin 1 → Fin 1) (w : Fin 1 → Fin m) :
    wordDinv a w = 0 := by
  classical
  simp [wordDinv, not_attack_fin_one]

/-- Size-one area sequences have area zero. -/
@[simp]
theorem area_fin_one (a : Fin 1 → Fin 1) : area a = 0 := by
  simp [area]

/-- The size-one parking polynomial is the sum of the finite alphabet variables. -/
@[simp]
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
