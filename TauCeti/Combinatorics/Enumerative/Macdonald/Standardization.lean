/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macdonald.CompositionalParking
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition.Fundamental

/-!
# Standardization and fundamental expansions of parking words

An attack characteristic function expands in fundamental quasisymmetric polynomials once
ties are broken in a reading order in which attacks and corners point forwards
(`attackCharacteristic_eq_sum_fundamentalQuasisymmetric`, in the attack-characteristic module, which
evaluates standardization classes by `TauCeti.sum_prod_X_filter_standardize_eq`). The
fundamental index is the descent composition of the inverse of the standardized word in that
reading order.

For the original area-sequence model of parking functions, the required reading order is
increasing area, with equal areas read from bottom to top. Ordinary bottom-to-top
standardization would fail to preserve secondary attacks. We construct the appropriate
standardization, prove that it preserves `dinv` and the parking condition, and expand both
the total and touch-refined parking polynomials in the supplied fundamental basis.

This is the finite-alphabet form of Carlsson–Mellit (3.2) for parking words.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*,
  arXiv:1508.06239v3, §3, (3.2) and (3.4).
* I. M. Gessel, *Multipartite P-partitions and inner products of skew Schur functions*,
  Contemporary Mathematics 34 (1984).
-/

public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

open Finset MvPolynomial

variable {n m : ℕ} {R : Type*}

/-! ### Diagonal reading for area sequences -/

/-- Standardization of a parking word: ties between equal labels are broken first by
increasing row area and then from bottom to top. The result labels the original rows by a
permutation, rather than changing the order of the rows. -/
def parkingStandardize {α : Type*} [LinearOrder α] (a : Fin n → Fin n) (w : Fin n → α) :
    Equiv.Perm (Fin n) :=
  Tuple.standardize fun x ↦ toLex (w x, a x)

theorem parkingStandardize_def {α : Type*} [LinearOrder α] (a : Fin n → Fin n) (w : Fin n → α) :
    parkingStandardize a w = Tuple.standardize fun x ↦ toLex (w x, a x) :=
  (rfl)

/-- Parking standardization is the standardization of the word read in diagonal order,
relabelled back to the original rows. -/
theorem parkingStandardize_eq_mul {α : Type*} [LinearOrder α]
    (a : Fin n → Fin n) (w : Fin n → α) :
    parkingStandardize a w = Tuple.standardize (w ∘ Tuple.sort a) * (Tuple.sort a)⁻¹ := by
  rw [← Tuple.standardize_def, Tuple.standardize_mul_standardize, parkingStandardize_def]
  simp only [Function.comp_apply, Tuple.standardize_def, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply]

theorem parkingStandardize_apply {α : Type*} [LinearOrder α]
    (a : Fin n → Fin n) (w : Fin n → α) (i : Fin n) :
    parkingStandardize a w i = Tuple.standardize (w ∘ Tuple.sort a) ((Tuple.sort a).symm i) := by
  rw [parkingStandardize_eq_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- Standardized labels compare lexicographically by label, area and original row. -/
theorem parkingStandardize_lt_parkingStandardize_iff {α : Type*} [LinearOrder α]
    (a : Fin n → Fin n) (w : Fin n → α) (i j : Fin n) :
    parkingStandardize a w i < parkingStandardize a w j ↔
      w i < w j ∨ (w i = w j ∧ (a i < a j ∨ (a i = a j ∧ i < j))) := by
  rw [parkingStandardize_def, Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_lt_toLex]
  simp only [toLex_inj, Prod.mk.injEq]
  tauto

/-- A permutation of the row labels is already standardized. -/
@[simp]
theorem parkingStandardize_coe (a : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    parkingStandardize a σ = σ := by
  simp only [parkingStandardize_eq_mul, ← Equiv.Perm.coe_mul, Tuple.standardize_coe,
    mul_inv_cancel_right]

/-- Every attack points forwards in diagonal reading order. -/
theorem sort_symm_lt_sort_symm_of_attack (a : Fin n → Fin n) {i j : Fin n} (h : attack a i j) :
    (Tuple.sort a).symm i < (Tuple.sort a).symm j := by
  rw [← Equiv.Perm.inv_def, ← Tuple.standardize_def, Tuple.standardize_lt_standardize_iff]
  exact (isAttackSet_attackSet a).lt ((mem_attackSet a).mpr h)

/-- Every vertical corner points forwards in diagonal reading order. -/
theorem sort_symm_lt_sort_symm_of_mem_columnSet (a : Fin n → Fin n) {c : Fin n × Fin n}
    (hc : c ∈ columnSet a) :
    (Tuple.sort a).symm c.1 < (Tuple.sort a).symm c.2 := by
  rw [← Equiv.Perm.inv_def, ← Tuple.standardize_def, Tuple.standardize_lt_standardize_iff]
  exact (isAttackSet_insert_attackSet a hc).lt (Finset.mem_insert_self _ _)

/-- Diagonal standardization preserves the inversion status of every attack. -/
theorem parkingStandardize_lt_parkingStandardize_iff_of_attack {α : Type*} [LinearOrder α]
    (a : Fin n → Fin n) (w : Fin n → α)
    {i j : Fin n} (h : attack a i j) :
    parkingStandardize a w j < parkingStandardize a w i ↔ w j < w i := by
  simp only [parkingStandardize_apply]
  exact Tuple.standardize_comp_lt_standardize_comp_iff_of_symm_le w _
    (sort_symm_lt_sort_symm_of_attack a h).le

/-- Diagonal standardization preserves `dinv`. -/
@[simp]
theorem wordDinv_parkingStandardize (a : Fin n → Fin n) (w : Fin n → Fin m) :
    wordDinv a (parkingStandardize a w) = wordDinv a w := by
  classical
  simp only [wordDinv_eq_attackInv, parkingStandardize_eq_mul, Equiv.Perm.coe_mul,
    Equiv.Perm.inv_def]
  exact attackInv_standardize_comp_symm (attackSet a) (Tuple.sort a)
    (fun e he => (sort_symm_lt_sort_symm_of_attack a ((mem_attackSet a).mp he)).le) w

/-- Diagonal standardization preserves, and detects, the strict vertical parking condition. -/
@[simp]
theorem wordParking_parkingStandardize (a : Fin n → Fin n)
    (ha : ∀ i, (a i).val ≤ i.val) (w : Fin n → Fin m) :
    wordParking a (parkingStandardize a w) ↔ wordParking a w := by
  simp only [wordParking_iff_forall_mem_columnSet ha]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  simp only [parkingStandardize_apply]
  exact Tuple.standardize_comp_lt_standardize_comp_iff_of_symm_le w _
    (sort_symm_lt_sort_symm_of_mem_columnSet a hc).le

/-! ### Parking polynomials in the fundamental basis -/

open Classical in
/-- The parking sum on a fixed area sequence expands over its parking permutations.
The permutation `σ` lists ranks in diagonal reading order, so its inverse descent set is
the fundamental index; `σ ∘ (Tuple.sort a).symm` labels the original rows. -/
theorem sum_wordParking_eq_sum_fundamentalQuasisymmetric [CommSemiring R]
    (a : Fin n → Fin n) (ha : ∀ i, (a i).val ≤ i.val) (r : R) :
    (∑ w : Fin n → Fin m with wordParking a w,
      C (r ^ wordDinv a w) * ∏ i, X (w i)) =
    ∑ σ : Equiv.Perm (Fin n) with
        wordParking a (⇑(σ : Equiv.Perm (Fin n)) ∘ (Tuple.sort a).symm),
      C (r ^ wordDinv a (⇑σ ∘ (Tuple.sort a).symm)) *
        fundamentalQuasisymmetric (Fin m) R
          (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)) := by
  classical
  rw [sum_wordParking_eq_attackCharacteristic ha,
    attackCharacteristic_eq_sum_fundamentalQuasisymmetric (ρ := Tuple.sort a)
      (hE := fun e he => (sort_symm_lt_sort_symm_of_attack a ((mem_attackSet a).mp he)).le)
      (hK := fun _ hc => (sort_symm_lt_sort_symm_of_mem_columnSet a hc).le), sum_filter]
  apply sum_congr rfl
  intro σ _
  have hc (c : Fin n × Fin n) :
      (if σ ((Tuple.sort a).symm c.1) ≤ σ ((Tuple.sort a).symm c.2)
        then (0 : Fin n × Fin n → R) c else 1) =
      if σ ((Tuple.sort a).symm c.2) < σ ((Tuple.sort a).symm c.1) then 1 else 0 := by
    simp only [← not_lt, ite_not, Pi.zero_apply]
  simp only [prod_filter, hc, prod_boole, ← wordDinv_eq_attackInv,
    wordParking_iff_forall_mem_columnSet ha, Function.comp_apply]
  split_ifs <;> simp

open Classical in
/-- The fundamental expansion of the parking polynomial with prescribed touch composition.
The area sequences keep their original bottom-to-top order, and only the labels are read
in diagonal order to form the inverse descent set. -/
theorem compositionalParkingPolynomial_eq_sum_fundamentalQuasisymmetric
    (α : Composition n) (m : ℕ) :
    compositionalParkingPolynomial α m =
      ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
        ∑ σ : Equiv.Perm (Fin n) with
            wordParking a.toFin (⇑(σ : Equiv.Perm (Fin n)) ∘ (Tuple.sort a.toFin).symm),
          C (q ^ wordDinv a.toFin (⇑σ ∘ (Tuple.sort a.toFin).symm) * t ^ a.area) *
            fundamentalQuasisymmetric (Fin m) Coefficients
              (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)) := by
  classical
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  apply sum_congr rfl
  intro a _
  rw [← sum_wordParking_eq_attackCharacteristic
    ((dyckArea_iff _).mp (dyckArea_toFin a)).1, sum_wordParking_eq_sum_fundamentalQuasisymmetric]
  · simp only [mul_sum, ← mul_assoc, ← C_mul, mul_comm (t ^ a.area)]
  · exact ((dyckArea_iff _).mp (dyckArea_toFin a)).1

open Classical in
/-- The total parking polynomial is the area- and `dinv`-weighted fundamental expansion
over Dyck paths and their parking permutations, indexed by diagonal inverse descents. -/
theorem parkingPolynomial_eq_sum_fundamentalQuasisymmetric (n m : ℕ) :
    parkingPolynomial n m = ∑ a : TauCeti.DyckArea n,
      ∑ σ : Equiv.Perm (Fin n) with
          wordParking a.toFin (⇑(σ : Equiv.Perm (Fin n)) ∘ (Tuple.sort a.toFin).symm),
        C (q ^ wordDinv a.toFin (⇑σ ∘ (Tuple.sort a.toFin).symm) * t ^ a.area) *
          fundamentalQuasisymmetric (Fin m) Coefficients
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)) := by
  classical
  rw [← sum_compositionalParkingPolynomial]
  simp only [compositionalParkingPolynomial_eq_sum_fundamentalQuasisymmetric, sum_fiberwise]

end

end TauCeti.MacdonaldParkingFunctions
