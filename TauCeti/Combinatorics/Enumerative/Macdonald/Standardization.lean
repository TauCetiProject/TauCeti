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

An attack characteristic function expands in fundamental quasisymmetric polynomials by
grouping words with the same standardization. The exponent of `q` and every corner weight
are constant on a standardization class, provided ties are broken in an order in which
attacks and corners point forwards. The fundamental index is the descent composition of
the inverse of the standardized word in that reading order.

For the original area-sequence model of parking functions, the required reading order is
increasing area, with equal areas read from bottom to top. Ordinary bottom-to-top
standardization would fail to preserve secondary attacks. We construct the appropriate
standardization, prove that it preserves `dinv` and the parking condition, and expand both
the total and touch-refined parking polynomials in the supplied fundamental basis.

The characteristic-function expansion is the finite-alphabet form of Carlsson–Mellit
(3.2). It is also valid with weighted corners, including zero corner weights, over any
commutative semiring. The standardization classes themselves are evaluated using
`TauCeti.sum_prod_X_filter_standardize_eq`.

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

/-! ### Characteristic functions in a reading order -/

/-- Standardization preserves attack inversions if all attacks point forwards in the
reading order `ρ`. Here `ρ` sends reading positions to the original positions. -/
theorem attackInv_standardize_reading {α : Type*} [LinearOrder α]
    (E : Finset (Fin n × Fin n)) (ρ : Equiv.Perm (Fin n))
    (hE : ∀ e ∈ E, ρ.symm e.1 < ρ.symm e.2) (w : Fin n → α) :
    attackInv E (Tuple.standardize (w ∘ ρ) ∘ ρ.symm) = attackInv E w := by
  classical
  simp only [attackInv_def]
  congr 1
  apply filter_congr
  intro e he
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    Tuple.standardize_lt_standardize_iff_of_lt (w ∘ ρ) (hE e he)

/-- The fundamental expansion of an attack characteristic function with weighted corners.
The permutation `ρ` sends reading positions to original positions; both attacks and corners
must point forwards in this order. No interval-closure or symmetry hypothesis is required. -/
theorem attackCharacteristic_eq_sum_fundamental [CommSemiring R]
    (E K : Finset (Fin n × Fin n)) (wt : Fin n × Fin n → R) (q : R)
    (ρ : Equiv.Perm (Fin n))
    (hE : ∀ e ∈ E, ρ.symm e.1 < ρ.symm e.2)
    (hK : ∀ e ∈ K, ρ.symm e.1 < ρ.symm e.2) :
    attackCharacteristic m E K wt q = ∑ σ : Equiv.Perm (Fin n),
      C (q ^ attackInv E (σ ∘ ρ.symm) *
        ∏ c ∈ K with σ (ρ.symm c.1) ≤ σ (ρ.symm c.2), wt c) *
      fundamentalQuasisymmetric (Fin m) R
        (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)) := by
  classical
  have hweight (w : Fin n → Fin m) :
      (∏ c ∈ K with Tuple.standardize (w ∘ ρ) (ρ.symm c.1) ≤
          Tuple.standardize (w ∘ ρ) (ρ.symm c.2), wt c) =
        ∏ c ∈ K with w c.1 ≤ w c.2, wt c := by
    apply prod_congr
    · apply filter_congr
      intro c hc
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (Tuple.standardize_le_standardize_iff (i := w ∘ ρ) (hK c hc).le)
    · intros; rfl
  rw [attackCharacteristic_def, ← sum_fiberwise univ (fun w : Fin n → Fin m =>
    Tuple.standardize (w ∘ ρ))]
  apply sum_congr rfl
  intro σ _
  calc
    _ = C (q ^ attackInv E (σ ∘ ρ.symm) *
          ∏ c ∈ K with σ (ρ.symm c.1) ≤ σ (ρ.symm c.2), wt c) *
        ∑ w : Fin n → Fin m with Tuple.standardize (w ∘ ρ) = σ, ∏ i, X (w i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [← (mem_filter_univ _).mp hw, attackInv_standardize_reading E ρ hE, hweight]
    _ = _ := by
      congr 1
      rw [← sum_prod_X_filter_standardize_eq]
      refine sum_equiv (Equiv.arrowCongr ρ.symm (Equiv.refl (Fin m))) ?_ ?_
      · intro w
        simp only [mem_filter_univ]
        rfl
      · intro w _
        exact (Equiv.prod_comp ρ fun i => X (w i)).symm

/-! ### Diagonal reading for area sequences -/

/-- Standardization of a parking word: ties between equal labels are broken first by
increasing row area and then from bottom to top. The result labels the original rows by a
permutation, rather than changing the order of the rows. -/
def parkingStandardize {α : Type*} [LinearOrder α] (a : Fin n → Fin n) (w : Fin n → α) :
    Equiv.Perm (Fin n) :=
  Tuple.standardize (w ∘ Tuple.sort a) * (Tuple.sort a)⁻¹

@[simp]
theorem parkingStandardize_apply {α : Type*} [LinearOrder α]
    (a : Fin n → Fin n) (w : Fin n → α) (i : Fin n) :
    parkingStandardize a w i = Tuple.standardize (w ∘ Tuple.sort a) ((Tuple.sort a).symm i) :=
  (rfl)

/-- Standardized labels compare lexicographically by label, area and original row. -/
theorem parkingStandardize_lt_parkingStandardize_iff {α : Type*} [LinearOrder α]
    (a : Fin n → Fin n) (w : Fin n → α) (i j : Fin n) :
    parkingStandardize a w i < parkingStandardize a w j ↔
      w i < w j ∨ (w i = w j ∧ (a i < a j ∨ (a i = a j ∧ i < j))) := by
  rw [parkingStandardize_apply, parkingStandardize_apply,
    Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [← Equiv.Perm.inv_def, ← Tuple.standardize_def,
    Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex]

/-- A permutation of the row labels is already standardized. -/
@[simp]
theorem parkingStandardize_perm (a : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    parkingStandardize a σ = σ := by
  simp only [parkingStandardize, ← Equiv.Perm.coe_mul, Tuple.standardize_coe,
    mul_inv_cancel_right]

/-- Every attack points forwards in diagonal reading order. -/
theorem sort_symm_lt_of_attack (a : Fin n → Fin n) {i j : Fin n} (h : attack a i j) :
    (Tuple.sort a).symm i < (Tuple.sort a).symm j := by
  rw [← Equiv.Perm.inv_def, ← Tuple.standardize_def, Tuple.standardize_lt_standardize_iff,
    Prod.Lex.toLex_lt_toLex]
  dsimp only
  rcases (attack_iff a i j).mp h with ⟨hij, ha⟩ | ⟨_, ha⟩
  · exact Or.inr ⟨ha, hij⟩
  · exact Or.inl (by omega)

/-- Every vertical corner points forwards in diagonal reading order. -/
theorem sort_symm_lt_of_mem_columnSet (a : Fin n → Fin n) {c : Fin n × Fin n}
    (hc : c ∈ columnSet a) :
    (Tuple.sort a).symm c.1 < (Tuple.sort a).symm c.2 := by
  rw [← Equiv.Perm.inv_def, ← Tuple.standardize_def, Tuple.standardize_lt_standardize_iff,
    Prod.Lex.toLex_lt_toLex]
  dsimp only
  exact Or.inl (by have := (mem_columnSet a).mp hc; omega)

/-- Diagonal standardization preserves the inversion status of every attack. -/
theorem parkingStandardize_lt_iff_of_attack {α : Type*} [LinearOrder α]
    (a : Fin n → Fin n) (w : Fin n → α)
    {i j : Fin n} (h : attack a i j) :
    parkingStandardize a w j < parkingStandardize a w i ↔ w j < w i := by
  simp only [parkingStandardize_apply]
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    Tuple.standardize_lt_standardize_iff_of_lt (w ∘ Tuple.sort a)
      (sort_symm_lt_of_attack a h)

/-- Diagonal standardization preserves `dinv`. -/
@[simp]
theorem wordDinv_parkingStandardize (a : Fin n → Fin n) (w : Fin n → Fin m) :
    wordDinv a (parkingStandardize a w) = wordDinv a w := by
  classical
  simp only [wordDinv_eq_attackInv, parkingStandardize, Equiv.Perm.coe_mul,
    Equiv.Perm.inv_def]
  exact attackInv_standardize_reading (attackSet a) (Tuple.sort a)
    (fun e he => sort_symm_lt_of_attack a ((mem_attackSet a).mp he)) w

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
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    Tuple.standardize_lt_standardize_iff_of_lt (w ∘ Tuple.sort a)
      (sort_symm_lt_of_mem_columnSet a hc)

/-! ### Parking polynomials in the fundamental basis -/

open Classical in
/-- The parking sum on a fixed area sequence expands over its parking permutations.
The permutation `σ` lists ranks in diagonal reading order, so its inverse descent set is
the fundamental index; `σ ∘ (Tuple.sort a).symm` labels the original rows. -/
theorem sum_wordParking_eq_sum_fundamental [CommSemiring R]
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
    attackCharacteristic_eq_sum_fundamental (ρ := Tuple.sort a)
      (hE := fun e he => sort_symm_lt_of_attack a ((mem_attackSet a).mp he))
      (hK := fun _ hc => sort_symm_lt_of_mem_columnSet a hc), sum_filter]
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
theorem compositionalParkingPolynomial_eq_sum_fundamental (α : Composition n) (m : ℕ) :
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
    ((dyckArea_iff _).mp (dyckArea_toFin a)).1, sum_wordParking_eq_sum_fundamental]
  · simp only [mul_sum, ← mul_assoc, ← C_mul, mul_comm (t ^ a.area)]
  · exact ((dyckArea_iff _).mp (dyckArea_toFin a)).1

open Classical in
/-- The total parking polynomial is the area- and `dinv`-weighted fundamental expansion
over Dyck paths and their parking permutations, indexed by diagonal inverse descents. -/
theorem parkingPolynomial_eq_sum_fundamental (n m : ℕ) :
    parkingPolynomial n m = ∑ a : TauCeti.DyckArea n,
      ∑ σ : Equiv.Perm (Fin n) with
          wordParking a.toFin (⇑(σ : Equiv.Perm (Fin n)) ∘ (Tuple.sort a.toFin).symm),
        C (q ^ wordDinv a.toFin (⇑σ ∘ (Tuple.sort a.toFin).symm) * t ^ a.area) *
          fundamentalQuasisymmetric (Fin m) Coefficients
            (Composition.ofDescentSet n (descentSet ⇑σ⁻¹)) := by
  classical
  rw [← sum_compositionalParkingPolynomial]
  simp only [compositionalParkingPolynomial_eq_sum_fundamental, sum_fiberwise]

end

end TauCeti.MacdonaldParkingFunctions
