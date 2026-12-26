/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.AreaSequence
public import TauCeti.Combinatorics.Enumerative.Macdonald.StableParking
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Combinatorics.Enumerative.Composition

/-!
# Compositional parking polynomials

A Dyck path of size `n` touches the diagonal at its rows of area `0`, and the gaps between these
rows form its *touch composition* `α` of `n` (`TauCeti.DyckArea.touchComposition`). The
compositional parking polynomial `D_α` is the part of the parking polynomial coming from the paths
with touch composition `α`: the sum of `t ^ area * q ^ dinv` times the monomial of the word, over
those paths and their parking words, whose labels decrease up each column. These are the
combinatorial sides of the compositional shuffle theorem of Haglund, Morse and Zabrocki, proved by
Carlsson and Mellit, which identifies `D_α` with the diagonal operator `∇` applied to a product of
creation operators indexed by `α`. Summing over all compositions of `n` gives back the parking
polynomial.

The parking polynomial is a sum over the functions `Fin n → Fin n` satisfying the predicate
`TauCeti.MacdonaldParkingFunctions.DyckArea`, while the touch composition is defined on the
structure `TauCeti.DyckArea n` of area sequences. The two carriers are identified by
`TauCeti.MacdonaldParkingFunctions.dyckAreaEquiv`, and
`TauCeti.MacdonaldParkingFunctions.sum_filter_dyckArea` passes between the two sums.

## Main definitions

* `TauCeti.MacdonaldParkingFunctions.compositionalParkingPolynomial α m`: the polynomial `D_α` in
  the alphabet `Fin m`.
* `TauCeti.MacdonaldParkingFunctions.compositionalParkingSymmetricFunction α`: the symmetric
  function `D_α` of degree `n`.

## Main results

* `TauCeti.MacdonaldParkingFunctions.sum_compositionalParkingPolynomial`: the polynomials `D_α`,
  over all compositions `α` of `n`, add up to the parking polynomial.
* `TauCeti.MacdonaldParkingFunctions.compositionalParkingPolynomial_isSymmetric`,
  `TauCeti.MacdonaldParkingFunctions.compositionalParkingPolynomial_isHomogeneous` and
  `TauCeti.MacdonaldParkingFunctions.aeval_snoc_zero_compositionalParkingPolynomial`: each `D_α`
  is symmetric, homogeneous of degree `n` and stable in the alphabet.
* `TauCeti.MacdonaldParkingFunctions.compositionalParkingPolynomial_zero`: for `n = 0` the empty
  path and the empty word give `D_α = 1`.
* `TauCeti.MacdonaldParkingFunctions.compositionalParkingPolynomial_ones_two`,
  `TauCeti.MacdonaldParkingFunctions.compositionalParkingPolynomial_single_two` and
  `TauCeti.MacdonaldParkingFunctions.parkingPolynomial_two`: the two polynomials of size two,
  `D_(1,1) = m_(2) + (1 + q) m_(1,1)` and `D_(2) = t m_(1,1)`, and their sum, the parking
  polynomial `m_(2) + (1 + q + t) m_(1,1)` of size two.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §2.2 and
  Theorem 7.5.
* J. Haglund, J. Morse and M. Zabrocki, *A compositional shuffle conjecture specifying touch
  points of the Dyck path*, arXiv:1008.0828v2.
-/

public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

open Finset MvPolynomial

variable {n : ℕ}

/-! ### Compositional parking polynomials -/

/-- **The compositional parking polynomial** `D_α` in the alphabet `Fin m`: the sum of
`t ^ area * q ^ dinv` times the monomial of the word, over the Dyck paths whose touch composition
is `α` and their parking words. -/
def compositionalParkingPolynomial (α : Composition n) (m : ℕ) : ParkingPoly m := by
  classical
  exact ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
    ∑ w : Fin n → Fin m with wordParking a.toFin w,
      C (q ^ wordDinv a.toFin w * t ^ a.area) * ∏ i, X (w i)

open Classical in
theorem compositionalParkingPolynomial_def (α : Composition n) (m : ℕ) :
    compositionalParkingPolynomial α m = ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
      ∑ w : Fin n → Fin m with wordParking a.toFin w,
        C (q ^ wordDinv a.toFin w * t ^ a.area) * ∏ i, X (w i) :=
  (rfl)

open Classical in
/-- `D_α` as a sum over the paths with touch composition `α` of characteristic functions of their
attack sets, weighted by area. -/
theorem compositionalParkingPolynomial_eq_sum_attackCharacteristic (α : Composition n) (m : ℕ) :
    compositionalParkingPolynomial α m = ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
      C (t ^ a.area) * attackCharacteristic m (attackSet a.toFin) (columnSet a.toFin) 0 q := by
  rw [compositionalParkingPolynomial_def]
  refine sum_congr rfl fun a _ => ?_
  rw [← area_toFin, sum_wordParking_area_eq_attackCharacteristic
    ((dyckArea_iff _).mp (dyckArea_toFin a)).1]

/-- **The parking polynomial is the sum of the compositional parking polynomials** `D_α` over all
compositions `α` of `n`. -/
theorem sum_compositionalParkingPolynomial (n m : ℕ) :
    ∑ α : Composition n, compositionalParkingPolynomial α m = parkingPolynomial n m := by
  classical
  simp only [compositionalParkingPolynomial_def]
  rw [sum_fiberwise, parkingPolynomial_eq_sum, sum_filter_dyckArea]
  simp

/-- The compositional parking polynomial `D_α` is symmetric. -/
theorem compositionalParkingPolynomial_isSymmetric (α : Composition n) (m : ℕ) :
    (compositionalParkingPolynomial α m).IsSymmetric := by
  classical
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  exact sum_C_mul_attackCharacteristic_isSymmetric _ _ _ 0 q

/-- The compositional parking polynomial `D_α`, for a composition `α` of `n`, is homogeneous of
degree `n`. -/
theorem compositionalParkingPolynomial_isHomogeneous (α : Composition n) (m : ℕ) :
    (compositionalParkingPolynomial α m).IsHomogeneous n := by
  classical
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  exact sum_C_mul_attackCharacteristic_isHomogeneous _ _ _ 0 q

/-- The compositional parking polynomials are stable: setting the last of `m + 1` variables to
zero gives the compositional parking polynomial in `m` variables. -/
theorem aeval_snoc_zero_compositionalParkingPolynomial (α : Composition n) (m : ℕ) :
    aeval (Fin.snoc (X : Fin m → ParkingPoly m) 0) (compositionalParkingPolynomial α (m + 1)) =
      compositionalParkingPolynomial α m := by
  classical
  simp only [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  exact aeval_snoc_zero_sum_C_mul_attackCharacteristic _ _ _ 0 q

/-! ### The symmetric functions `D_α` -/

/-- **The compositional parking symmetric function** `D_α` of a composition `α` of `n`: the sum of
`t ^ area * q ^ dinv` times the monomial of the word, over the Dyck paths whose touch composition
is `α` and their parking words, as a symmetric function of degree `n`. -/
def compositionalParkingSymmetricFunction (α : Composition n) :
    stableSymmetricSubmodule Coefficients n :=
  ⟨fun m => ⟨compositionalParkingPolynomial α m, mem_symmetricHomogeneousSubmodule.mpr
    ⟨compositionalParkingPolynomial_isSymmetric α m,
      compositionalParkingPolynomial_isHomogeneous α m⟩⟩,
    mem_stableSymmetricSubmodule.mpr (aeval_snoc_zero_compositionalParkingPolynomial α)⟩

/-- The projection of `D_α` to `m` variables is the compositional parking polynomial. -/
@[simp]
theorem coe_stableSymmetricProj_compositionalParkingSymmetricFunction (α : Composition n)
    (m : ℕ) :
    (stableSymmetricProj Coefficients n m (compositionalParkingSymmetricFunction α) :
      ParkingPoly m) = compositionalParkingPolynomial α m := by
  rw [compositionalParkingSymmetricFunction, stableSymmetricProj_mk]

/-- **The parking symmetric function is the sum of the symmetric functions** `D_α` over all
compositions `α` of `n`. -/
theorem sum_compositionalParkingSymmetricFunction (n : ℕ) :
    ∑ α : Composition n, compositionalParkingSymmetricFunction α = parkingSymmetricFunction n := by
  refine stableSymmetricSubmodule_ext fun m => Subtype.ext ?_
  simp [map_sum, sum_compositionalParkingPolynomial]

/-! ### Small sizes -/

/-- For `n = 0`, the empty path and the empty word give `D_α = 1`. -/
@[simp]
theorem compositionalParkingPolynomial_zero (α : Composition 0) (m : ℕ) :
    compositionalParkingPolynomial α m = 1 := by
  rw [← parkingPolynomial_zero m, ← sum_compositionalParkingPolynomial,
    Fintype.sum_subsingleton _ α]

/-- **The compositional parking polynomial of the composition `(1, 1)`**: the only path is the one
along the diagonal, of area `0` with one attack, so `D_(1,1) = m_(2) + (1 + q) m_(1,1)`. -/
theorem compositionalParkingPolynomial_ones_two (m : ℕ) :
    compositionalParkingPolynomial (Composition.ones 2) m =
      (∑ i : Fin m, X i ^ 2) +
        C (1 + q) * ∑ ij : Fin m × Fin m with ij.1 < ij.2, X ij.1 * X ij.2 := by
  classical
  let a₀ : TauCeti.DyckArea 2 := ⟨fun _ => 0, fun _ _ => rfl, fun _ _ _ => by omega⟩
  have ha₀ (j : Fin 2) : a₀ j = 0 := rfl
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic, sum_eq_single_of_mem a₀
    (by simp [TauCeti.DyckArea.touchComposition_eq_ones_iff, ha₀]) fun b hb hne => absurd
      (TauCeti.DyckArea.ext fun j => by
        simp only [mem_filter_univ, TauCeti.DyckArea.touchComposition_eq_ones_iff] at hb
        rw [hb, ha₀]) hne]
  have hE : attackSet a₀.toFin = insert (0, 1) ∅ := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [attack_iff, Fin.ext_iff, ha₀]
  have hK : columnSet a₀.toFin = ∅ := by
    ext ⟨i, j⟩
    simp [ha₀]
  have harea : a₀.area = 0 := by simp [TauCeti.DyckArea.area_def, ha₀]
  have hinv (w : Fin 2 → Fin m) : attackInv (insert (0, 1) ∅) w = if w 1 < w 0 then 1 else 0 := by
    rw [attackInv_insert (notMem_empty _), attackInv_empty, zero_add]
  rw [hE, hK, harea, attackCharacteristic_empty_right]
  simp only [hinv, Fin.prod_univ_two, pow_zero, map_one, one_mul]
  -- Split the words `(w 0, w 1)` into the diagonal and the pairs of distinct letters.
  rw [sum_finTwoArrow_eq_sum_diag_add_sum_lt_add_swap
    (fun i j => C (q ^ (if j < i then 1 else 0)) * (X i * X j)), mul_sum]
  refine congrArg₂ (· + · : ParkingPoly m → ParkingPoly m → ParkingPoly m) ?_
    (sum_congr rfl fun ij hij => ?_)
  · simp [sq]
  have h := (mem_filter_univ _).mp hij
  simp only [h, h.not_gt, ite_false, ite_true, pow_zero, pow_one, C_add, map_one]
  ring

/-- **The compositional parking polynomial of the composition `(2)`**: the only path is the one of
area `1`, whose two rows lie in one column and do not attack each other, so `D_(2) = t m_(1,1)`. -/
theorem compositionalParkingPolynomial_single_two (m : ℕ) :
    compositionalParkingPolynomial (Composition.single 2 two_pos) m =
      C t * ∑ ij : Fin m × Fin m with ij.1 < ij.2, X ij.1 * X ij.2 := by
  classical
  let a₁ : TauCeti.DyckArea 2 := ⟨fun j => j, fun _ h => h, fun _ _ h => h.le⟩
  have ha₁ (j : Fin 2) : a₁ j = j := rfl
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic, sum_eq_single_of_mem a₁
    (by simp [TauCeti.DyckArea.touchComposition_eq_single_iff, ha₁]) fun b hb hne => absurd
      (TauCeti.DyckArea.ext fun j => by
        simp only [mem_filter_univ, TauCeti.DyckArea.touchComposition_eq_single_iff] at hb
        have h₁ : b 1 ≠ 0 := fun h => absurd (hb 1 h) (by simp)
        fin_cases j
        · exact b.apply_zero
        · exact (b.apply_le 1).antisymm (Nat.one_le_iff_ne_zero.mpr h₁)) hne]
  have hE : attackSet a₁.toFin = ∅ := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [attack_iff, Fin.ext_iff, ha₁]
  have hK : columnSet a₁.toFin = {(0, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [ha₁]
  have harea : a₁.area = 1 := by simp [TauCeti.DyckArea.area_def, ha₁]
  have hfilter : univ.filter (fun w : Fin 2 → Fin m =>
      ∀ c ∈ ({(0, 1)} : Finset (Fin 2 × Fin 2)), w c.2 < w c.1) =
        univ.filter fun w => w 1 < w 0 := by
    ext w
    simp
  rw [hE, hK, harea, pow_one, attackCharacteristic_zero, hfilter]
  simp only [attackInv_empty, pow_zero, map_one, one_mul, Fin.prod_univ_two]
  -- Only the words with decreasing letters remain; they vanish on the diagonal.
  rw [sum_filter, sum_finTwoArrow_eq_sum_diag_add_sum_lt_add_swap
    (fun i j => if j < i then (X i * X j : ParkingPoly m) else 0)]
  simp only [lt_irrefl, ite_false, sum_const_zero, zero_add]
  refine congrArg _ (sum_congr rfl fun ij hij => ?_)
  have h := (mem_filter_univ _).mp hij
  simp only [h, h.not_gt, ite_false, ite_true, zero_add, mul_comm]

/-- **The parking polynomial of size two** is `m_(2) + (1 + q + t) m_(1,1)`: the sum of
`D_(1,1)` and `D_(2)`. -/
theorem parkingPolynomial_two (m : ℕ) :
    parkingPolynomial 2 m = (∑ i : Fin m, X i ^ 2) +
      C (1 + q + t) * ∑ ij : Fin m × Fin m with ij.1 < ij.2, X ij.1 * X ij.2 := by
  have hne : Composition.ones 2 ≠ Composition.single 2 two_pos := by
    simp [Composition.eq_single_iff_length]
  rw [← sum_compositionalParkingPolynomial, Fintype.sum_eq_add _ _ hne fun c hc => ?_,
    compositionalParkingPolynomial_ones_two, compositionalParkingPolynomial_single_two]
  · simp only [C_add, map_one]
    ring
  · simp only [ne_eq, Composition.eq_ones_iff_length, Composition.eq_single_iff_length] at hc
    have h₁ := c.length_le
    have h₂ := c.length_pos_iff.mpr two_pos
    omega

end

end TauCeti.MacdonaldParkingFunctions
