/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Matrix

/-!
# The integral Taylor matrix: reference values

At precision one the Taylor matrix has no rows and no columns. At precision three its rows are the
order-one value, the order-two value and the order-one first jet, and its columns are the digit
basis vectors `1`, `1 - q` and `q (1 - q)`. With rows and columns in these orders,

`M_3 = !![1, 0, 0; 1, 2, -2; 0, 1, 1]`,

with determinant `4`. Its last entry `1` is the coefficient of `u` in `q (1 - q)` at `q = 1 - u`. In
the additive coordinate, `q = 1 + X`, the coefficient of `X` is `-1`.

The matrix `M_3` sends the digit vectors `[1, -1, 0]`, `[1, -1, -1]` and `[0, 1, 0]` of `q`, `q ^ 2`
and `1 - q` to their jet vectors `[1, -1, -1]`, `[1, 1, -2]` and `[0, 2, 1]`. The polynomial
`(1 - q) ^ 2 = (1 - q) - q (1 - q)` has digit vector `[0, 1, -1]` and jet vector `[0, 4, 0]`. Modulo
two its jet vector is zero and its digit vector is not, so `M_3` is singular over `𝔽_2`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (312) and the discussion before it, pp. 61–62.
-/

public section

open Polynomial Matrix TauCeti CycloCompletion PolyFamilyLimit TaylorProduct

namespace TauCeti.Examples

/-- At precision one the Taylor matrix has no rows and no columns. -/
example : IsEmpty (jetIndex 1) ∧ IsEmpty (Σ n : Fin (1 - 1), Fin (n + 1)) := by
  refine ⟨Set.isEmpty_coe_sort.2 ((Set.ncard_eq_zero (finite_jetIndex 1)).1 ?_), by simp⟩
  rw [ncard_jetIndex]

/-- The rows of `M_3`: the order-one value, the order-two value and the order-one first jet. The
weight increases, and the order `m` decreases within a weight. -/
def rowThree : Fin 3 → jetIndex 3 :=
  ![⟨(1, 0, 0), by simp⟩, ⟨(2, 0, 0), by simp⟩, ⟨(1, 1, 0), by simp⟩]

/-- The first row of `M_3` is the value in order one. -/
@[simp]
theorem rowThree_zero : rowThree 0 = ⟨(1, 0, 0), by simp⟩ := by
  simp [rowThree]

/-- The second row of `M_3` is the value in order two. -/
@[simp]
theorem rowThree_one : rowThree 1 = ⟨(2, 0, 0), by simp⟩ := by
  simp [rowThree]

/-- The third row of `M_3` is the first jet in order one. -/
@[simp]
theorem rowThree_two : rowThree 2 = ⟨(1, 1, 0), by simp⟩ := by
  simp [rowThree]

/-- `rowThree` lists every row of `M_3` once. -/
theorem rowThree_bijective : Function.Bijective rowThree := by
  refine Function.Injective.bijective_of_nat_card_le (fun i j h ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp_all
  · rw [Nat.card_coe_set_eq, ncard_jetIndex, Nat.card_fin]

/-- The columns of `M_3`: the digit basis vectors `1`, `1 - q` and `q (1 - q)`. -/
def colThree : Fin 3 → Σ n : Fin (3 - 1), Fin (n + 1) :=
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩]

/-- The first column of `M_3` is the digit basis vector `1`. -/
@[simp]
theorem colThree_zero : colThree 0 = ⟨0, 0⟩ := by
  simp [colThree]

/-- The second column of `M_3` is the digit basis vector `1 - q`. -/
@[simp]
theorem colThree_one : colThree 1 = ⟨1, 0⟩ := by
  simp [colThree]

/-- The third column of `M_3` is the digit basis vector `q (1 - q)`. -/
@[simp]
theorem colThree_two : colThree 2 = ⟨1, 1⟩ := by
  simp [colThree]

/-- `colThree` lists every column of `M_3` once. -/
theorem colThree_bijective : Function.Bijective colThree := by
  decide

/-- If `Φ_m = q - a`, the constant reduced coordinate of the coefficient of `u ^ k` in the order-`m`
component of `ι(g)` is `(-a) ^ k (D_k g)(a)`. -/
theorem coord_iota_fromPoly_of_cyclotomic_eq {R : Type*} [CommRing R] {m : ℕ+} {a : R}
    (hm : cyclotomic (m : ℕ) R = X - C a) (g : R[X]) (k : ℕ) :
    coord m k 0 (iota R (fromPoly R {n | 0 < n} g)) = (-a) ^ k * (hasseDeriv k g).eval a := by
  rw [coord_iota_fromPoly, hm, modByMonic_X_sub_C_eq_C_eval, coeff_C_zero, eval_mul, eval_pow,
    eval_neg, eval_X]

/-- The jet vector at precision three of a polynomial `g` is `[g(1), g(-1), -g'(1)]`. -/
theorem jet_three_iota_fromPoly {R : Type*} [CommRing R] (g : R[X]) :
    (fun i ↦ jet 3 (iota R (fromPoly R {n | 0 < n} g)) (rowThree i)) =
      ![g.eval 1, g.eval (-1), -(derivative g).eval 1] := by
  have h1 : cyclotomic ((1 : ℕ+) : ℕ) R = X - C 1 := by simp
  have h2 : cyclotomic ((2 : ℕ+) : ℕ) R = X - C (-1) := by simp
  funext i
  fin_cases i <;> simp [coord_iota_fromPoly_of_cyclotomic_eq h1,
    coord_iota_fromPoly_of_cyclotomic_eq h2]

/-- **The Taylor matrix at precision three.** -/
theorem taylorMatrix_int_three :
    (taylorMatrix ℤ 3).submatrix rowThree colThree = !![1, 0, 0; 1, 2, -2; 0, 1, 1] := by
  ext r c
  rw [submatrix_apply, taylorMatrix_apply, ← jet_apply, congrFun (jet_three_iota_fromPoly _) r]
  fin_cases r <;> fin_cases c <;> simp [colThree, factorialPoly_zero, factorialPoly_one]

/-- `M_3` has determinant `4`. -/
example : ((taylorMatrix ℤ 3).submatrix rowThree colThree).det = 4 := by
  rw [taylorMatrix_int_three, det_fin_three]
  simp

/-- `M_3` sends the digit vector `[1, -1, 0]` of `q` to its jet vector `[1, -1, -1]`. -/
example : (taylorMatrix ℤ 3).submatrix rowThree colThree *ᵥ ![1, -1, 0] = ![1, -1, -1] ∧
    (fun i ↦ jet 3 (iota ℤ (fromPoly ℤ {n | 0 < n} X)) (rowThree i)) = ![1, -1, -1] := by
  rw [taylorMatrix_int_three, jet_three_iota_fromPoly]
  exact ⟨by decide, by simp⟩

/-- `M_3` sends the digit vector `[1, -1, -1]` of `q ^ 2` to its jet vector `[1, 1, -2]`. -/
example : (taylorMatrix ℤ 3).submatrix rowThree colThree *ᵥ ![1, -1, -1] = ![1, 1, -2] ∧
    (fun i ↦ jet 3 (iota ℤ (fromPoly ℤ {n | 0 < n} (X ^ 2))) (rowThree i)) = ![1, 1, -2] := by
  rw [taylorMatrix_int_three, jet_three_iota_fromPoly]
  exact ⟨by decide, by simp⟩

/-- `M_3` sends the digit vector `[0, 1, 0]` of `1 - q` to its jet vector `[0, 2, 1]`. -/
example : (taylorMatrix ℤ 3).submatrix rowThree colThree *ᵥ ![0, 1, 0] = ![0, 2, 1] ∧
    (fun i ↦ jet 3 (iota ℤ (fromPoly ℤ {n | 0 < n} (1 - X))) (rowThree i)) = ![0, 2, 1] := by
  rw [taylorMatrix_int_three, jet_three_iota_fromPoly]
  exact ⟨by decide, by simp⟩

/-- Over `𝔽_2` the Taylor matrix at precision three is the reduction of the integral one, and it
kills the digit vector `[0, 1, -1]` of `(1 - q) ^ 2`. -/
example : (taylorMatrix (ZMod 2) 3).submatrix rowThree colThree = !![1, 0, 0; 1, 0, 0; 0, 1, 1] ∧
    (taylorMatrix (ZMod 2) 3).submatrix rowThree colThree *ᵥ ![0, 1, -1] = 0 := by
  have h : (taylorMatrix (ZMod 2) 3).submatrix rowThree colThree =
      !![1, 0, 0; 1, 0, 0; 0, 1, 1] := by
    rw [← map_intCast_taylorMatrix, submatrix_map, taylorMatrix_int_three]
    decide
  rw [h]
  exact ⟨rfl, by decide⟩

end TauCeti.Examples
