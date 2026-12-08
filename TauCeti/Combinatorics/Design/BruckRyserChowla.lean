/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.Combinatorics.Design.Basic

import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Append
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.GramIdentity

/-!
# The Bruck–Ryser–Chowla theorem for symmetric designs of odd order

Let `N` be the incidence matrix of a symmetric `2`-`(v, k, ℓ)` design and `m = k - ℓ`. The Gram
identity `N Nᵀ = m I + ℓ J` says that `N` carries the sum of squares `⟨1, …, 1⟩` of rank `v` to the
form `m |x|² + ℓ (∑ᵢ xᵢ)²` over `ℚ`. Splitting off the all-ones vector, on which this form takes the
value `v (m + v ℓ) = v k²`, and adjoining one more coordinate turns this into the congruence
`⟨1, …, 1, m v⟩ ≅ ⟨m, …, m, v⟩` of diagonal forms of rank `v + 1`
(`TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`).

For odd `v` this gives the Bruck–Ryser–Chowla theorem
(`TauCeti.Design.IsSymmetricDesign.exists_brc_solution`). By Lagrange's four-square theorem
`⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`, so Witt cancellation removes the first `4 t` coordinates, where
`v = 4 t + 1` or `v = 4 t + 3`. For `v = 4 t + 1` this leaves `⟨1, m v⟩ ≅ ⟨m, v⟩`, so
`1 = m a² + v b²` for rational `a`, `b`, and `(k + m a, k a + 1, v b)` solves `x² = m y² + ℓ z²`,
by `ℓ v = k² - m`. For `v = 4 t + 3` it leaves `⟨1, 1, 1, m v⟩ ≅ ⟨m, m, m, v⟩`; adjoining `⟨m⟩` and
cancelling once more gives `⟨m v, m⟩ ≅ ⟨1, v⟩`, so `m = a² + v b²`, and `(a k + m, a + k, v b)`
solves `x² = m y² - ℓ z²`. The solutions are not `(0, 0, 0)` since `m ≠ k²`.

The congruence holds for every square matrix `N` over a field with `N Nᵀ = m I + ℓ J`, where
`m ≠ 0`, `n ≠ 0` and `m + n ℓ` is a nonzero square `k²`
(`TauCeti.equivalent_weightedSumSquares_of_mul_transpose_eq`); this file applies it to the
square incidence matrix of the design.

## Main results

* `TauCeti.Design.IsSymmetricDesign.equivalent_weightedSumSquares`: for a symmetric
  `2`-`(v, k, ℓ)` design, `⟨1, …, 1, (k - ℓ) v⟩ ≅ ⟨k - ℓ, …, k - ℓ, v⟩` over `ℚ`.
* `TauCeti.Design.IsSymmetricDesign.exists_brc_solution`: for a symmetric `2`-`(v, k, ℓ)` design
  with `v` odd, `x² = (k - ℓ) y² + (-1) ^ ((v - 1) / 2) ℓ z²` has an integral solution other than
  `(0, 0, 0)`.

## References

* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, §8.3.1 and Theorem 8.3.1, p. 201.
-/

public section

open Matrix QuadraticMap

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

/-! ### The odd case of the Bruck–Ryser–Chowla theorem -/

/-- The weights that are `a` on the first `p + s` coordinates and `c` on the last one, as the
concatenation of a constant block of length `p` and the weights of the same kind of length
`s + 1`. -/
private theorem ite_lt_eq_append {K : Type*} (p s : ℕ) (a c : K) :
    (fun i : Fin (p + s + 1) ↦ if (i : ℕ) < p + s then a else c) =
      Fin.append (fun _ : Fin p ↦ a) (fun j : Fin (s + 1) ↦ if (j : ℕ) < s then a else c) := by
  funext i
  refine Fin.addCases (m := p) (n := s + 1) (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left, ite_eq_left (by simp; omega)]
  · rw [Fin.append_right]
    simp

/-- If `⟨m, m, m, m⟩ ≅ ⟨1, 1, 1, 1⟩`, then `⟨1, 1, 1, c⟩ ≅ ⟨m, m, m, c'⟩` implies
`⟨c, m⟩ ≅ ⟨1, c'⟩`: adjoin `⟨m⟩`, replace the block `⟨m, m, m, m⟩` and cancel `⟨1, 1, 1⟩`. -/
private theorem equivalent_binary_of_equivalent_quaternary {K : Type*} [Field K]
    [Invertible (2 : K)] {m c c' : K}
    (h4 : (weightedSumSquares K fun _ : Fin 4 ↦ m).Equivalent
      (weightedSumSquares K fun _ : Fin 4 ↦ (1 : K)))
    (h : (weightedSumSquares K fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then 1 else c).Equivalent
      (weightedSumSquares K fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then m else c')) :
    (weightedSumSquares K ![c, m]).Equivalent (weightedSumSquares K ![1, c']) := by
  have h1 : Fin.append (fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then 1 else c) ![m] =
      Fin.append (fun _ : Fin 3 ↦ (1 : K)) ![c, m] := by
    funext i
    fin_cases i <;> rfl
  have h2 : ∀ i : Fin 5, (Fin.append (fun j : Fin (3 + 1) ↦ if (j : ℕ) < 3 then m else c') ![m])
      (Equiv.swap (3 : Fin 5) 4 i) • (1 : K) =
        (Fin.append (fun _ : Fin 4 ↦ m) ![c']) i • (1 : K) := by
    intro i
    fin_cases i <;> rfl
  have h3 : Fin.append (fun _ : Fin 4 ↦ (1 : K)) ![c'] =
      Fin.append (fun _ : Fin 3 ↦ (1 : K)) ![1, c'] := by
    funext i
    fin_cases i <;> rfl
  have key := ((equivalent_weightedSumSquares_append h (Equivalent.refl
    (weightedSumSquares K ![m]))).trans
      (QuadraticForm.equivalent_weightedSumSquares_of_comp_eq _ h2).symm).trans
        (equivalent_weightedSumSquares_append h4 (Equivalent.refl (weightedSumSquares K ![c'])))
  rw [h1, h3] at key
  exact equivalent_weightedSumSquares_of_append_left (fun _ ↦ one_ne_zero) key

/-- A nontrivial rational solution of `X² = A Y² + B Z²` with integers `A`, `B` gives a nontrivial
integral one, by clearing denominators. -/
private theorem exists_int_sq_eq_of_rat {A B : ℤ} {X Y Z : ℚ} (hne : ¬(X = 0 ∧ Y = 0 ∧ Z = 0))
    (h : X ^ 2 = A * Y ^ 2 + B * Z ^ 2) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = A * y ^ 2 + B * z ^ 2 := by
  obtain ⟨⟨N, hN⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (Fin 3)) ![X, Y, Z]
  have hN0 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hN)
  obtain ⟨x, hx⟩ := hint 0 (Finset.mem_univ _)
  obtain ⟨y, hy⟩ := hint 1 (Finset.mem_univ _)
  obtain ⟨z, hz⟩ := hint 2 (Finset.mem_univ _)
  simp only [eq_intCast, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zsmul_eq_mul] at hx hy hz
  refine ⟨x, y, z, fun h0 ↦ hne ?_, ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    simp only [Int.cast_zero, zero_eq_mul, hN0, false_or] at hx hy hz
    exact ⟨hx, hy, hz⟩
  · have : ((x ^ 2 : ℤ) : ℚ) = ((A * y ^ 2 + B * z ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hx, hy, hz]
      linear_combination (N : ℚ) ^ 2 * h
    exact_mod_cast this

/-- For integers with `ℓ v = k² - m` and `m ≠ k²`, a congruence `⟨1, m v⟩ ≅ ⟨m, v⟩` over `ℚ` gives
a nontrivial integral solution of `x² = m y² + ℓ z²`: if `1 = m a² + v b²`, then
`(k + m a, k a + 1, v b)` is a rational solution. -/
private theorem exists_int_sq_eq_add_of_equivalent {m ℓ v k : ℤ}
    (hrel : ℓ * v = k ^ 2 - m) (hmk : m ≠ k ^ 2)
    (h : (weightedSumSquares ℚ ![(1 : ℚ), m * v]).Equivalent
      (weightedSumSquares ℚ ![(m : ℚ), v])) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = m * y ^ 2 + ℓ * z ^ 2 := by
  obtain ⟨e⟩ := h
  have he := e.map_app (Pi.single 0 1)
  rw [weightedSumSquares_apply_single] at he
  simp only [weightedSumSquares_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_one] at he
  have hrel' : (ℓ : ℚ) * v = (k : ℚ) ^ 2 - m := by exact_mod_cast hrel
  refine exists_int_sq_eq_of_rat (X := k + m * e (Pi.single 0 1) 0)
    (Y := k * e (Pi.single 0 1) 0 + 1) (Z := v * e (Pi.single 0 1) 1) (fun h0 ↦ hmk ?_) ?_
  · obtain ⟨h1, h2, -⟩ := h0
    have : (m : ℚ) = (k : ℚ) ^ 2 := by linear_combination (-(k : ℚ)) * h1 + (m : ℚ) * h2
    exact_mod_cast this
  · linear_combination (-((v : ℚ) * e (Pi.single 0 1) 1 ^ 2)) * hrel' - ((k : ℚ) ^ 2 - m) * he

/-- For integers with `ℓ v = k² - m` and `m ≠ k²`, a congruence `⟨m v, m⟩ ≅ ⟨1, v⟩` over `ℚ` gives
a nontrivial integral solution of `x² = m y² - ℓ z²`: if `m = a² + v b²`, then
`(a k + m, a + k, v b)` is a rational solution. -/
private theorem exists_int_sq_eq_sub_of_equivalent {m ℓ v k : ℤ}
    (hrel : ℓ * v = k ^ 2 - m) (hmk : m ≠ k ^ 2)
    (h : (weightedSumSquares ℚ ![(m : ℚ) * v, m]).Equivalent
      (weightedSumSquares ℚ ![(1 : ℚ), v])) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ x ^ 2 = m * y ^ 2 + -1 * ℓ * z ^ 2 := by
  obtain ⟨e⟩ := h
  have he := e.map_app (Pi.single 1 1)
  rw [weightedSumSquares_apply_single] at he
  simp only [weightedSumSquares_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, mul_one, one_mul] at he
  have hrel' : (ℓ : ℚ) * v = (k : ℚ) ^ 2 - m := by exact_mod_cast hrel
  refine exists_int_sq_eq_of_rat (A := m) (B := -1 * ℓ) (X := e (Pi.single 1 1) 0 * k + m)
    (Y := e (Pi.single 1 1) 0 + k) (Z := v * e (Pi.single 1 1) 1) (fun h0 ↦ hmk ?_) ?_
  · obtain ⟨h1, h2, -⟩ := h0
    have : (m : ℚ) = (k : ℚ) ^ 2 := by linear_combination h1 - (k : ℚ) * h2
    exact_mod_cast this
  · push_cast
    linear_combination ((v : ℚ) * e (Pi.single 1 1) 1 ^ 2) * hrel' + ((k : ℚ) ^ 2 - m) * he

/-- **The Bruck–Ryser–Chowla theorem, odd case.** If a symmetric `2`-`(v, k, ℓ)` design exists
and `v` is odd, then `x² = (k - ℓ) y² + (-1) ^ ((v - 1) / 2) ℓ z²` has an integral solution other
than `(0, 0, 0)`. -/
theorem IsSymmetricDesign.exists_brc_solution (h : IsSymmetricDesign inc v k ℓ) (hv : Odd v) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      x ^ 2 = ((k : ℤ) - ℓ) * y ^ 2 + (-1) ^ ((v - 1) / 2) * ℓ * z ^ 2 := by
  have hcong := h.equivalent_weightedSumSquares
  have hℓk : ℓ < k := h.lt
  have hv1 : 1 ≤ v := by have := h.lt_card; omega
  have hrel : (ℓ : ℤ) * v = (k : ℤ) ^ 2 - ((k : ℤ) - ℓ) := by
    have hsq : ((k + ℓ * (v - 1) : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by
      rw [h.add_mul_sub_one_eq_sq]
    push_cast [Nat.cast_sub hv1] at hsq
    linear_combination hsq
  have hmk : (k : ℤ) - ℓ ≠ (k : ℤ) ^ 2 := by
    have : (0 : ℤ) < ℓ := by exact_mod_cast h.pos
    nlinarith [sq_nonneg ((k : ℤ) - 1)]
  -- `k - ℓ` is a sum of four squares, so `⟨k - ℓ, k - ℓ, k - ℓ, k - ℓ⟩ ≅ ⟨1, 1, 1, 1⟩`
  have h4 : (weightedSumSquares ℚ fun _ : Fin 4 ↦ (k : ℚ) - ℓ).Equivalent
      (weightedSumSquares ℚ fun _ : Fin 4 ↦ (1 : ℚ)) := by
    rw [← Nat.cast_sub hℓk.le]
    exact equivalent_weightedSumSquares_fin_four_natCast (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨t, rfl | rfl⟩ : ∃ t, v = t * 4 + 1 ∨ v = t * 4 + 3 :=
    ⟨v / 4, by obtain ⟨r, hr⟩ := hv; omega⟩
  · -- `v ≡ 1 (mod 4)`: cancelling the blocks leaves `⟨1, m v⟩ ≅ ⟨m, v⟩`
    rw [ite_lt_eq_append (t * 4) 1, ite_lt_eq_append (t * 4) 1] at hcong
    have hbin := equivalent_weightedSumSquares_of_append_const_mul t h4 hcong
    have hpair (x y : ℚ) : (fun j : Fin (1 + 1) ↦ if (j : ℕ) < 1 then x else y) = ![x, y] := by
      funext j
      fin_cases j <;> rfl
    rw [hpair, hpair] at hbin
    rw [Even.neg_one_pow ⟨t, by omega⟩, one_mul]
    refine exists_int_sq_eq_add_of_equivalent hrel hmk ?_
    push_cast at hbin ⊢
    exact hbin
  · -- `v ≡ 3 (mod 4)`: cancelling the blocks leaves `⟨1, 1, 1, m v⟩ ≅ ⟨m, m, m, v⟩`
    rw [ite_lt_eq_append (t * 4) 3, ite_lt_eq_append (t * 4) 3] at hcong
    have hbin := equivalent_binary_of_equivalent_quaternary h4
      (equivalent_weightedSumSquares_of_append_const_mul t h4 hcong)
    rw [Odd.neg_one_pow ⟨t, by omega⟩]
    refine exists_int_sq_eq_sub_of_equivalent hrel hmk ?_
    push_cast at hbin ⊢
    exact hbin

end TauCeti.Design
