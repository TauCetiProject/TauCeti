/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.Combinatorics.Design.Basic

import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.GramIdentity
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round
import TauCeti.NumberTheory.LegendreEquation

/-!
# The Bruck–Ryser–Chowla theorem for odd `v`

Let `N` be the incidence matrix of a symmetric `2`-`(v, k, ℓ)` design and `m = k - ℓ`. The Gram
identity `N Nᵀ = m I + ℓ J` says that `N` carries the sum of squares `⟨1, …, 1⟩` of rank `v` to the
form `m |x|² + ℓ (∑ᵢ xᵢ)²` over `ℚ`. Splitting off the all-ones vector, on which this form takes the
value `v (m + v ℓ) = v k²`, and adjoining one more coordinate turns this into the congruence
`⟨1, …, 1, m v⟩ ≅ ⟨m, …, m, v⟩` of diagonal forms of rank `v + 1`
(`TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`).

The congruence holds for every square matrix `N` over a field with `N Nᵀ = m I + ℓ J`, where
`m ≠ 0`, `n ≠ 0` and `m + n ℓ` is a nonzero square `k²`
(`TauCeti.equivalent_weightedSumSquares_of_mul_transpose_eq`); this file applies it to the
square incidence matrix of the design.

For odd `v` the congruence yields the Bruck–Ryser–Chowla condition: the equation
`x² = m y² + (-1) ^ ((v - 1) / 2) ℓ z²` has an integer solution other than `0`
(`TauCeti.Design.IsSymmetricDesign.exists_brc_solution`). The natural number `m` is a sum of four
squares, so `⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`
(`TauCeti.RegularFormClass.four_nsmul_mk_eq_of_mem_unitValueSet`), and Witt cancellation in
`TauCeti.RegularFormClass ℚ` removes these blocks from the congruence. For
`v ≡ 1 (mod 4)` this leaves `⟨1, m v⟩ ≅ ⟨m, v⟩`, so `m a² + v b² = 1` for some rationals `a`, `b`;
for `v ≡ 3 (mod 4)` adjoining one more `⟨m⟩` leaves `⟨m, m v⟩ ≅ ⟨1, v⟩`, so `a² + v b² = m`. Unless
`b = 0`, in which case `m` is a square, this exhibits `(-1) ^ ((v - 1) / 2) v` as a value
`X² - m Y²` of the norm form of `ℚ(√m)`. So is `ℓ v = k² - m`, and the product of the two values,
divided by `v²`, is a value `(-1) ^ ((v - 1) / 2) ℓ = x² - m y²`. Clearing denominators
(`TauCeti.exists_int_sq_eq_mul_sq_add_mul_sq_of_rat`) gives the integer solution.

## Main results

* `TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`: for a symmetric
  `2`-`(v, k, ℓ)` design, `⟨1, …, 1, (k - ℓ) v⟩ ≅ ⟨k - ℓ, …, k - ℓ, v⟩` over `ℚ`.
* `TauCeti.Design.IsSymmetricDesign.exists_brc_solution`: **the Bruck–Ryser–Chowla theorem** for
  odd `v`.

## References

* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, §8.3.1 and Theorem 8.3.1, p. 201.
* R. H. Bruck and H. J. Ryser, *The nonexistence of certain finite projective planes*, Canadian
  Journal of Mathematics 1 (1949), 88–93.
* S. Chowla and H. J. Ryser, *Combinatorial problems*, Canadian Journal of Mathematics 2 (1950),
  93–99.
-/

public section

open Matrix QuadraticMap TauCeti

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-- **The rational congruence of a symmetric design.** For a symmetric `2`-`(v, k, ℓ)` design, with
`m = k - ℓ`, the diagonal forms `⟨1, …, 1, m v⟩` and `⟨m, …, m, v⟩` of rank `v + 1` are equivalent
over `ℚ`. -/
theorem IsSymmetricDesign.equivalent_weightedSumSquares (h : IsSymmetricDesign inc v k ℓ) :
    (weightedSumSquares ℚ fun i : Fin (v + 1) ↦
        if (i : ℕ) < v then (1 : ℚ) else ((k : ℚ) - ℓ) * v).Equivalent
      (weightedSumSquares ℚ fun i : Fin (v + 1) ↦
        if (i : ℕ) < v then (k : ℚ) - ℓ else (v : ℚ)) := by
  have := h.finite_points
  have := h.finite_blocks
  let := Fintype.ofFinite P
  let := Fintype.ofFinite L
  classical
  have hP : Fintype.card P = v := by rw [← Nat.card_eq_fintype_card, h.card_points]
  have hL : Fintype.card L = v := by rw [← Nat.card_eq_fintype_card, h.card_blocks_eq]
  -- Order the points and the blocks by `Fin v`, making `N` a square matrix.
  let eP : Fin v ≃ P := (Fintype.equivFinOfCardEq hP).symm
  let eL : Fin v ≃ L := (Fintype.equivFinOfCardEq hL).symm
  have hℓk : ℓ < k := h.lt
  have hv : 1 ≤ v := by have := h.lt_card; omega
  refine equivalent_weightedSumSquares_of_mul_transpose_eq
    (N := (incMatrix ℚ inc).submatrix eP eL) (ℓ := ℓ) (k := k) ?_ ?_ ?_ ?_ ?_
  · exact h.submatrix_mul_transpose eP eL
  · exact sub_ne_zero.2 (by exact_mod_cast hℓk.ne')
  · exact Nat.cast_ne_zero.2 (by have := h.two_le; omega)
  · exact Nat.cast_ne_zero.2 (by omega)
  · have hsq : ((k + ℓ * (v - 1) : ℕ) : ℚ) = ((k ^ 2 : ℕ) : ℚ) := by
      rw [h.add_mul_sub_one_eq_sq]
    push_cast [Nat.cast_sub hv] at hsq
    linear_combination hsq

/-! ### The odd case -/

/-- Splitting `(4 q + r) • x` as `q • (4 • x) + r • x`, the form in which `4 • b = 4 • a`
applies. -/
private theorem four_mul_add_nsmul {M : Type*} [AddCommMonoid M] (q r : ℕ) (x : M) :
    (4 * q + r) • x = q • (4 • x) + r • x := by
  rw [add_nsmul, mul_nsmul]

/-- Cancellation of `4 • b = 4 • a` from `v • a + c = v • b + d` when `v ≡ 1 (mod 4)`. -/
private theorem add_eq_add_of_mod_four_eq_one {M : Type*} [AddCommMonoid M] [IsLeftCancelAdd M]
    {a b c d : M} {v : ℕ} (hv : v % 4 = 1) (h4 : 4 • b = 4 • a)
    (h : v • a + c = v • b + d) : a + c = b + d := by
  obtain ⟨q, rfl⟩ : ∃ q, v = 4 * q + 1 := ⟨v / 4, by omega⟩
  simp only [four_mul_add_nsmul, one_nsmul, h4, add_assoc] at h
  exact add_left_cancel h

/-- Cancellation of `4 • b = 4 • a` from `v • a + c = v • b + d` when `v ≡ 3 (mod 4)`: adding `b`
to both sides turns `v • b + b` into `(v + 1) • a`. -/
private theorem add_eq_add_of_mod_four_eq_three {M : Type*} [AddCommMonoid M]
    [IsLeftCancelAdd M] {a b c d : M} {v : ℕ} (hv : v % 4 = 3) (h4 : 4 • b = 4 • a)
    (h : v • a + c = v • b + d) : b + c = a + d := by
  have hb : v • b + b = v • a + a := by
    rw [← succ_nsmul, ← succ_nsmul, show v + 1 = 4 * ((v + 1) / 4) by omega, mul_nsmul,
      mul_nsmul, h4]
  apply add_left_cancel (a := v • a)
  rw [← add_assoc, ← add_assoc, add_right_comm, h, add_right_comm, hb, add_assoc]

/-- The last step of the odd case: if `X² - m Y² = ε v`, then `x² = m y² + ε ℓ z²` has a rational
solution with `z = 1`. Here `m = k - ℓ` and `k² - m = ℓ v`, so this is the product of two values
`X² - m Y²` and `k² - m · 1²` of the norm form of `ℚ(√m)`, divided by `v²`. -/
private theorem exists_brc_solution_of_sq_sub_mul_sq {k ℓ v ε X Y : ℚ} (hv : v ≠ 0)
    (hrel : k ^ 2 - (k - ℓ) = ℓ * v) (h : X ^ 2 - (k - ℓ) * Y ^ 2 = ε * v) :
    ∃ x y z : ℚ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = (k - ℓ) * y ^ 2 + ε * ℓ * z ^ 2 := by
  refine ⟨(X * k + (k - ℓ) * Y) / v, (X + Y * k) / v, 1, by simp, ?_⟩
  field_simp
  linear_combination (k ^ 2 - (k - ℓ)) * h + ε * v * hrel

/-- The case `v ≡ 1 (mod 4)` of the odd case: if `m a² + v b² = 1`, then `x² = m y² + ℓ z²` has a
nonzero rational solution. -/
private theorem exists_brc_solution_of_add_eq_one {k ℓ v a b : ℚ} (hv : v ≠ 0)
    (hrel : k ^ 2 - (k - ℓ) = ℓ * v) (hab : (k - ℓ) * a ^ 2 + v * b ^ 2 = 1) :
    ∃ x y z : ℚ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = (k - ℓ) * y ^ 2 + 1 * ℓ * z ^ 2 := by
  by_cases hb : b = 0
  · refine ⟨1, a, 0, by simp, ?_⟩
    rw [hb] at hab
    linear_combination -hab
  · -- `(1/b)² - m (a/b)² = v`.
    refine exists_brc_solution_of_sq_sub_mul_sq (X := 1 / b) (Y := a / b) hv hrel ?_
    field_simp
    linear_combination -hab

/-- The case `v ≡ 3 (mod 4)` of the odd case: if `a² + v b² = m`, then `x² = m y² - ℓ z²` has a
nonzero rational solution. -/
private theorem exists_brc_solution_of_add_eq_sub {k ℓ v a b : ℚ} (hv : v ≠ 0)
    (hrel : k ^ 2 - (k - ℓ) = ℓ * v) (hab : a ^ 2 + v * b ^ 2 = k - ℓ) :
    ∃ x y z : ℚ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = (k - ℓ) * y ^ 2 + -1 * ℓ * z ^ 2 := by
  by_cases hb : b = 0
  · refine ⟨a, 1, 0, by simp, ?_⟩
    rw [hb] at hab
    linear_combination hab
  · -- `(a/b)² - m (1/b)² = -v`.
    refine exists_brc_solution_of_sq_sub_mul_sq (X := a / b) (Y := 1 / b) hv hrel ?_
    field_simp
    linear_combination hab

/-- The rational congruence of a symmetric design as an equation of isometry classes:
`v • ⟨1⟩ + ⟨m v⟩ = v • ⟨m⟩ + ⟨v⟩`, for units `m = k - ℓ` and `v`. -/
private theorem IsSymmetricDesign.nsmul_add_eq (h : IsSymmetricDesign inc v k ℓ) {m w : ℚˣ}
    (hm : (m : ℚ) = k - ℓ) (hw : (w : ℚ) = v) :
    v • Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ 1⟩ +
        Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ m * w⟩ =
      v • Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ m⟩ +
        Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ w⟩ := by
  rw [← RegularFormClass.mk_snoc_const, ← RegularFormClass.mk_snoc_const,
    RegularFormClass.mk_eq_mk_iff, presentedForm_eq_weightedSumSquares_coe,
    presentedForm_eq_weightedSumSquares_coe]
  convert h.equivalent_weightedSumSquares using 3 <;> rename_i i <;>
    induction i using Fin.lastCases <;> simp [hm, hw]

/-- `4 • ⟨m⟩ = 4 • ⟨1⟩` when `m` is a nonzero natural number: it is a sum of four squares, so it
is a similarity factor of `⟨1, 1, 1, 1⟩`. -/
private theorem four_nsmul_mk_eq {m : ℚˣ} {n : ℕ} (hm : (m : ℚ) = n) :
    4 • Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ m⟩ =
      4 • Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ 1⟩ := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  refine RegularFormClass.four_nsmul_mk_eq_of_mem_unitValueSet ?_
  rw [mem_unitValueSet, QuadraticMap.represents_iff]
  refine ⟨![(a : ℚ), b, c, d], ?_⟩
  simp only [weightedSumSquares_apply, Fin.sum_univ_four, smul_eq_mul, hm, ← habcd]
  push_cast
  simp [pow_two]

/-- **The Bruck–Ryser–Chowla theorem, odd case.** If a symmetric `2`-`(v, k, ℓ)` design exists
and `v` is odd, then `x² = (k - ℓ) y² + (-1) ^ ((v - 1) / 2) ℓ z²` has an integer solution with
`x`, `y`, `z` not all zero. -/
theorem IsSymmetricDesign.exists_brc_solution (h : IsSymmetricDesign inc v k ℓ) (hv : Odd v) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      x ^ 2 = ((k : ℤ) - ℓ) * y ^ 2 + (-1) ^ ((v - 1) / 2) * ℓ * z ^ 2 := by
  have hℓk : ℓ < k := h.lt
  have hm0 : (k : ℚ) - ℓ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hℓk.ne')
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.lt_card; omega)
  have hrel : (k : ℚ) ^ 2 - (k - ℓ) = ℓ * v := by
    have hsq : ((k + ℓ * (v - 1) : ℕ) : ℚ) = ((k ^ 2 : ℕ) : ℚ) := by
      rw [h.add_mul_sub_one_eq_sq]
    push_cast [Nat.cast_sub (show 1 ≤ v by have := h.lt_card; omega)] at hsq
    linear_combination -hsq
  -- The rational congruence, and `⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`, in `RegularFormClass ℚ`.
  have hcong := h.nsmul_add_eq (m := Units.mk0 _ hm0) (w := Units.mk0 _ hv0) rfl rfl
  have h4 := four_nsmul_mk_eq (m := Units.mk0 _ hm0) (n := k - ℓ) (by simp [hℓk.le])
  obtain ⟨s, hvs⟩ := hv
  rw [show (v - 1) / 2 = s by omega]
  apply exists_int_sq_eq_mul_sq_add_mul_sq_of_rat
  push_cast
  rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · -- `v ≡ 1 (mod 4)`: Witt cancellation leaves `⟨1, m v⟩ ≅ ⟨m, v⟩`, so `⟨m, v⟩` represents `1`.
    obtain ⟨u, hu⟩ := (QuadraticMap.represents_iff _ _).1 <| mem_unitValueSet.1 <|
      RegularFormClass.mem_unitValueSet_of_mk_add_mk_eq <|
        add_eq_add_of_mod_four_eq_one (by omega) h4 hcong
    rw [Even.neg_one_pow ⟨t, rfl⟩]
    exact exists_brc_solution_of_add_eq_one hv0 hrel (a := u 0) (b := u 1)
      (by simpa [weightedSumSquares_apply, Fin.sum_univ_two, pow_two] using hu)
  · -- `v ≡ 3 (mod 4)`: Witt cancellation leaves `⟨m, m v⟩ ≅ ⟨1, v⟩`, so `⟨1, v⟩` represents `m`.
    obtain ⟨u, hu⟩ := (QuadraticMap.represents_iff _ _).1 <| mem_unitValueSet.1 <|
      RegularFormClass.mem_unitValueSet_of_mk_add_mk_eq <|
        add_eq_add_of_mod_four_eq_three (by omega) h4 hcong
    rw [Odd.neg_one_pow ⟨t, rfl⟩]
    exact exists_brc_solution_of_add_eq_sub hv0 hrel (a := u 0) (b := u 1)
      (by simpa [weightedSumSquares_apply, Fin.sum_univ_two, pow_two] using hu)

end TauCeti.Design
