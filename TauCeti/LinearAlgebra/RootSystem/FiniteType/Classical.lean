/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Algebra.Order.Star.Rat
public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The classical Cartan matrices are of finite type, and the simply-laced ones positive definite

`TauCeti.IsFiniteType` asks of an integer matrix that it be a generalized Cartan matrix carrying a
positive rational symmetriser whose symmetrisation is positive definite. This file certifies the
four infinite families of the standard list, Mathlib's `CartanMatrix.A`, `CartanMatrix.B`,
`CartanMatrix.C` and `CartanMatrix.D`, uniformly in the rank and with no appeal to an already
constructed root system: only the matrices themselves are involved.

The proof is the Gram-matrix one. The symmetrisation `d i * A i j` of a Cartan matrix is the matrix
of inner products of the *simple coroots* `α_i^∨ = 2 α_i / (α_i, α_i)`, so it is positive definite
as soon as those vectors are linearly independent. Types `A`, `B`, and `D` therefore get explicit
rational matrices whose rows are their simple coroots in the standard orthogonal coordinates, and
two facts are proved about each: that its Gram matrix is the symmetrisation, and that its rows are
independent. Positive definiteness is then
Mathlib's `Matrix.PosDef.mul_conjTranspose_self`. Type `C` follows from type `B` because finite type
is invariant under transpose.

The coordinates are the classical ones, and the rows are listed in the Bourbaki order carried by
Mathlib's matrices, so that the last node is the one the `Bₙ`/`Cₙ` double edge ends at. The one
exception is `CartanMatrix.D`, which numbers the fork nodes first, so the type `D` rows below are
in the reverse of its order.

| type | simple coroots | ambient space |
| --- | --- | --- |
| `Aₙ` | `eᵢ - eᵢ₊₁` | `ℚ^{n+1}` |
| `Bₙ` | `eᵢ - eᵢ₊₁`, and `2 e_{n-1}` | `ℚ^n` |
| `Dₙ` | `eᵢ - eᵢ₊₁`, and `e_{n-2} + e_{n-1}` | `ℚ^n` |

Type `A` is the one family whose ambient space is larger than its rank. A square rational `M` with
`M Mᵀ = CartanMatrix.A n` would make the determinant of that matrix, which is `n + 1`, a rational
square, so no `n`-dimensional rational coordinate model exists whenever `n + 1` is not a square.
The sum-zero hyperplane of `ℚ^{n+1}` instead gives one uniform model for every `n`.

Independence of the rows is where the families part company, and it is why type `D` is handled
last. For `A` and `B` the matrix is triangular against an increasing choice of coordinates -
`TauCeti.vecMul_injective_of_submatrix_isUpperTriangular` - with a nonzero diagonal. No such choice
exists for `D`, whose two fork coordinates `e_{n-2}`, `e_{n-1}` support three rows between them, so
that family is treated in two steps: the sum of all coordinates annihilates every row but the fork
one, which pins the last coefficient to zero, and the rows that remain are the triangular chain
again.

## Main results

* `TauCeti.isFiniteType_cartanMatrix_A`, `TauCeti.isFiniteType_cartanMatrix_B`,
  `TauCeti.isFiniteType_cartanMatrix_C`, `TauCeti.isFiniteType_cartanMatrix_D`: the standard Cartan
  matrix of each classical family is of finite type, at every rank. No rank restriction is imposed:
  the low-rank coincidences `B 1 = C 1 = A 1`, `C 2 = B 2` and `D 3 = A 3` are finite-type matrices
  too, and it is `TauCeti.DynkinType.Valid`, not this file, that discards them.
* `TauCeti.posDef_map_intCast_cartanMatrix_A`, `TauCeti.posDef_map_intCast_cartanMatrix_D`:
  those two families being simply laced, the constant-one vector is a symmetriser for them, and
  its symmetrisation is the Cartan matrix itself read over `ℚ`; so the Gram models give positive
  definiteness of the Cartan matrix with no symmetriser in the way, and the finite-type statements
  for `A` and `D` are read off these. `TauCeti.posDef_cartanMatrix_A` and
  `TauCeti.posDef_cartanMatrix_D` are the corresponding statements read back over `ℤ`. Types `B`
  and `C` have no such statement at rank `2` and
  above, where their Cartan matrices are not symmetric; the degenerate ranks `0` and `1`, at which
  they coincide with `A 0` and `A 1`, are handled in
  `TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced`.

Since `TauCeti.DynkinType.cartanMatrix` is Mathlib's matrix on each of these four constructors, a
consumer that needs the standard Cartan matrix of a classical Dynkin type to be nonsingular reaches
it through `TauCeti.DynkinType.cartanMatrix_A` and its siblings together with
`TauCeti.IsFiniteType.det_ne_zero`.

## Implementation notes

Every simple system above has each row supported on at most two coordinates, so a private common
construction and Gram-matrix calculation are shared by the three coordinate proofs. A row supported
on a single coordinate is written with a zero second coefficient rather than with a separate
constructor, using the clamped successor `Order.succ` for its second coordinate. A private helper
selects the first coordinate of the type `D` fork row.

## References

The coordinate models are the standard ones of Bourbaki, *Lie Groups and Lie Algebras, Chapters
4-6*, plates I-IV, and of J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, section 12.1.
-/

public section

open scoped Matrix

namespace TauCeti

variable {r c : ℕ}

/-! ### Simple systems supported on two coordinates -/

/-- The `r × c` rational matrix whose `i`-th row is `a i` in column `f i` plus `b i` in column
`g i`. Each classical simple system below is of this shape, a simple coroot being supported on at
most two of the standard coordinates. -/
private def twoTermRows (f g : Fin r → Fin c) (a b : Fin r → ℚ) : Matrix (Fin r) (Fin c) ℚ :=
  .of fun i j ↦ (if j = f i then a i else 0) + (if j = g i then b i else 0)

/-- The entries of a two-term system, in the shape the computations below consume. -/
@[simp]
private lemma twoTermRows_apply (f g : Fin r → Fin c) (a b : Fin r → ℚ) (i : Fin r) (j : Fin c) :
    twoTermRows f g a b i j = (if j = f i then a i else 0) + (if j = g i then b i else 0) :=
  by simp only [twoTermRows, Matrix.of_apply]

/-- **The Gram matrix of a two-term system.** The inner product of two rows is the sum of the four
products of coefficients whose columns agree. Nothing is assumed of `f` and `g`: a row supported on
a single column, written with `f i = g i` or with a vanishing coefficient, is covered as it
stands. -/
private lemma twoTermRows_mul_conjTranspose_apply (f g : Fin r → Fin c)
    (a b : Fin r → ℚ) (i j : Fin r) :
    (twoTermRows f g a b * (twoTermRows f g a b)ᴴ) i j =
      ((if f i = f j then a i * a j else 0) + (if f i = g j then a i * b j else 0)) +
        ((if g i = f j then b i * a j else 0) + (if g i = g j then b i * b j else 0)) := by
  have key : ∀ k : Fin c,
      ((if k = f i then a i else 0) + (if k = g i then b i else 0)) *
          ((if k = f j then a j else 0) + (if k = g j then b j else 0)) =
        ((if k = f i then (if k = f j then a i * a j else 0) else 0) +
            (if k = f i then (if k = g j then a i * b j else 0) else 0)) +
          ((if k = g i then (if k = f j then b i * a j else 0) else 0) +
            (if k = g i then (if k = g j then b i * b j else 0) else 0)) := by
    intro k; split_ifs <;> ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, twoTermRows_apply, star_trivial, key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Fintype.sum_ite_eq']

/-- **The coordinate sum of a row of a two-term system.** This is the linear functional that tells
the fork row of type `D` from the chain rows, all of which it kills. -/
private lemma sum_twoTermRows_apply (f g : Fin r → Fin c) (a b : Fin r → ℚ) (i : Fin r) :
    ∑ j, twoTermRows f g a b i j = a i + b i := by
  simp only [twoTermRows_apply]
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_ite_eq']

/-! ### Independence of the rows -/

/-- The natural-number value of the successor on `Fin`, including its clamping at the top. -/
private lemma orderSucc_val {n : ℕ} (i : Fin n) :
    (Order.succ i).val = if i.val + 1 < n then i.val + 1 else i.val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.orderSucc_apply]

/-- The coordinate that the first term of a row of the type `Dₙ` system points at: `i` itself,
except at the last node, whose row is the fork one and starts two coordinates below the top. -/
private def forkIndex {k : ℕ} (i : Fin (k + 2)) : Fin (k + 2) :=
  if i.val + 1 < k + 2 then i else (Fin.last k).castSucc

/-- The coordinate `TauCeti.forkIndex` selects, as a natural number. -/
private lemma forkIndex_val {k : ℕ} (i : Fin (k + 2)) :
    (forkIndex i).val = if i.val + 1 < k + 2 then i.val else k := by
  unfold forkIndex; split_ifs <;> rfl

/-! ### Type `Aₙ` -/

/-- **The simple coroots of type `Aₙ`**: the `i`-th row is `eᵢ - eᵢ₊₁` in `ℚ^{n+1}`. -/
private def simpleCorootsA (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℚ :=
  twoTermRows Fin.castSucc Fin.succ (fun _ ↦ 1) (fun _ ↦ -1)

/-- The entries of the simple-coroot matrix of type `Aₙ`. -/
@[simp]
private lemma simpleCorootsA_apply (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    simpleCorootsA n i j = (if j = i.castSucc then 1 else 0) + (if j = i.succ then -1 else 0) :=
  by rw [simpleCorootsA, twoTermRows_apply]

/-- The Gram matrix of the simple coroots of type `Aₙ` is the Cartan matrix itself: the family is
simply laced, so it is its own symmetrisation. -/
private lemma simpleCorootsA_mul_conjTranspose (n : ℕ) :
    simpleCorootsA n * (simpleCorootsA n)ᴴ = (CartanMatrix.A n).map (Int.cast : ℤ → ℚ) := by
  ext i j
  rw [simpleCorootsA, twoTermRows_mul_conjTranspose_apply]
  simp only [Matrix.map_apply, Matrix.of_apply, CartanMatrix.A, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The simple coroots of type `Aₙ` are independent: dropping the last coordinate leaves the
matrix upper triangular with unit diagonal. -/
private lemma simpleCorootsA_vecMul_injective (n : ℕ) :
    Function.Injective (simpleCorootsA n).vecMul := by
  refine vecMul_injective_of_submatrix_isUpperTriangular Fin.castSucc (fun i j hji ↦ ?_) fun i ↦ ?_
  · have _ : j.val < i.val := hji
    simp only [simpleCorootsA, twoTermRows_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · simp [simpleCorootsA, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

/-- **The Cartan matrix of type `Aₙ` is positive definite** over `ℚ`, at every rank: it is the
Gram matrix of the simple coroots, which are independent. -/
theorem posDef_map_intCast_cartanMatrix_A (n : ℕ) :
    ((CartanMatrix.A n).map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [← simpleCorootsA_mul_conjTranspose]
  exact Matrix.PosDef.mul_conjTranspose_self _ (simpleCorootsA_vecMul_injective n)

/-- **The Cartan matrix of type `Aₙ` is positive definite** over `ℤ`, at every rank. -/
theorem posDef_cartanMatrix_A (n : ℕ) : (CartanMatrix.A n).PosDef :=
  Matrix.posDef_map_intCast_iff.mp (posDef_map_intCast_cartanMatrix_A n)

/-- **The Cartan matrix of type `Aₙ` is of finite type**, at every rank. The family is simply
laced, so the constant-one vector is a symmetriser and `TauCeti.posDef_map_intCast_cartanMatrix_A`
is the positive definiteness of its symmetrisation. -/
theorem isFiniteType_cartanMatrix_A (n : ℕ) : IsFiniteType (CartanMatrix.A n) :=
  isFiniteType_of_posDef_map_intCast (fun i ↦ by simp [CartanMatrix.A])
    (fun i j hij ↦ CartanMatrix.A_apply_le_zero_of_ne n i j hij)
    (posDef_map_intCast_cartanMatrix_A n)

/-! ### Type `Bₙ` -/

/-- **The simple coroots of type `Bₙ`**: the `i`-th row is `eᵢ - eᵢ₊₁` in `ℚ^n`, except for the last
one, which is `2 e_{n-1}`, the coroot of the short simple root of the family. -/
private def simpleCorootsB (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  twoTermRows id Order.succ (fun i ↦ if i.val + 1 < n then 1 else 2)
    (fun i ↦ if i.val + 1 < n then -1 else 0)

/-- The entries of the simple-coroot matrix of type `Bₙ`. -/
@[simp]
private lemma simpleCorootsB_apply (n : ℕ) (i j : Fin n) :
    simpleCorootsB n i j =
      (if j = i then (if i.val + 1 < n then 1 else 2) else 0) +
        (if j = Order.succ i then (if i.val + 1 < n then -1 else 0) else 0) :=
  by simp only [simpleCorootsB, twoTermRows_apply, id_eq]

/-- The Gram matrix of the simple coroots of type `Bₙ` is the symmetrisation of the Cartan matrix
by `(1, …, 1, 2)`, the reciprocal squared root lengths of the family scaled to clear
denominators. -/
private lemma simpleCorootsB_mul_conjTranspose (n : ℕ) :
    simpleCorootsB n * (simpleCorootsB n)ᴴ =
      Matrix.of fun i j ↦ (if i.val + 1 < n then 1 else 2) * ((CartanMatrix.B n i j : ℤ) : ℚ) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [simpleCorootsB, twoTermRows_mul_conjTranspose_apply]
  simp only [Matrix.of_apply, CartanMatrix.B, id_eq, Fin.ext_iff, orderSucc_val]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The simple coroots of type `Bₙ` are independent: the matrix is upper triangular, with
diagonal `(1, …, 1, 2)`. -/
private lemma simpleCorootsB_vecMul_injective (n : ℕ) :
    Function.Injective (simpleCorootsB n).vecMul := by
  refine vecMul_injective_of_submatrix_isUpperTriangular id (fun i j hji ↦ ?_) fun i ↦ ?_
  · have _ : j.val < i.val := hji
    have hle := Order.le_succ i
    simp only [simpleCorootsB, twoTermRows_apply, id_eq, Fin.ext_iff]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · simp only [simpleCorootsB, twoTermRows_apply, id_eq, Fin.ext_iff, orderSucc_val]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- **The Cartan matrix of type `Bₙ` is of finite type**, at every rank. -/
theorem isFiniteType_cartanMatrix_B (n : ℕ) : IsFiniteType (CartanMatrix.B n) := by
  refine isFiniteType_of (fun i ↦ CartanMatrix.B_diag n i)
    (fun i j hij ↦ CartanMatrix.B_off_diag_nonpos n i j hij)
    (d := fun i ↦ if i.val + 1 < n then 1 else 2) (fun i ↦ by positivity) ?_
  rw [← simpleCorootsB_mul_conjTranspose]
  exact Matrix.PosDef.mul_conjTranspose_self _ (simpleCorootsB_vecMul_injective n)

/-- **The Cartan matrix of type `Cₙ` is of finite type**, at every rank. -/
theorem isFiniteType_cartanMatrix_C (n : ℕ) : IsFiniteType (CartanMatrix.C n) := by
  rw [← CartanMatrix.B_transpose]
  exact (isFiniteType_cartanMatrix_B n).transpose

/-! ### Type `Dₙ` -/

/-- **The simple coroots of type `Dₙ`**, for `n = k + 2`: the `i`-th row is `eᵢ - eᵢ₊₁` in `ℚ^n`,
except for the last one, which is `e_{n-2} + e_{n-1}`. The rank restriction `n ≥ 4` of the family
is not imposed: the model is still the right one at `D 3 = A 3`, and at `D 2`, whose two orthogonal
rows realize its two `A 1` components. -/
private def simpleCorootsD (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℚ :=
  twoTermRows forkIndex Order.succ (fun _ ↦ 1) (fun i ↦ if i.val + 1 < k + 2 then -1 else 1)

/-- The entries of the simple-coroot matrix of type `Dₙ`, with the fork row written directly. -/
@[simp]
private lemma simpleCorootsD_apply (k : ℕ) (i j : Fin (k + 2)) :
    simpleCorootsD k i j =
      (if j = if i.val + 1 < k + 2 then i else (Fin.last k).castSucc then 1 else 0) +
        (if j = Order.succ i then (if i.val + 1 < k + 2 then -1 else 1) else 0) := by
  rw [simpleCorootsD, twoTermRows_apply, forkIndex]

/-- An entry of `CartanMatrix.D n` is `2` on the diagonal, `-1` at the edges of the diagram and `0`
otherwise, with the edge condition written as a single disjunction. -/
private lemma cartanMatrixD_apply_eq_ite (n : ℕ) (i j : Fin n) :
    CartanMatrix.D n i j = if i = j then 2 else
      if ¬ n ≤ 2 ∧ ((i.val = 2 ∧ j.val < 2) ∨ (j.val = 2 ∧ i.val < 2) ∨
        (i.val + 1 = j.val ∧ 2 ≤ i.val) ∨ (j.val + 1 = i.val ∧ 2 ≤ j.val)) then -1 else 0 := by
  simp only [CartanMatrix.D, Matrix.of_apply]
  split_ifs <;> omega

/-- The Gram matrix of the simple coroots of type `Dₙ` is the Cartan matrix itself, with its
indices reversed since the rows are in Bourbaki order while `CartanMatrix.D` numbers the fork
first: the family is simply laced, so it is its own symmetrisation. -/
private lemma simpleCorootsD_mul_conjTranspose (k : ℕ) :
    simpleCorootsD k * (simpleCorootsD k)ᴴ =
      ((CartanMatrix.D (k + 2)).submatrix Fin.rev Fin.rev).map (Int.cast : ℤ → ℚ) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have hir : (i.rev : ℕ) = k + 1 - i := by rw [Fin.val_rev]; omega
  have hjr : (j.rev : ℕ) = k + 1 - j := by rw [Fin.val_rev]; omega
  rw [simpleCorootsD, twoTermRows_mul_conjTranspose_apply, Matrix.map_apply,
    Matrix.submatrix_apply, cartanMatrixD_apply_eq_ite]
  simp only [Fin.ext_iff, hir, hjr, forkIndex_val, orderSucc_val]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- A relation among the rows of `simpleCorootsD k` has no fork term: the coordinate sum
annihilates every chain row and doubles the fork row. -/
private lemma simpleCorootsD_vecMul_eq_zero_last (k : ℕ) {x : Fin (k + 2) → ℚ}
    (hx' : x ᵥ* simpleCorootsD k = 0) : x (Fin.last (k + 1)) = 0 := by
  set M := simpleCorootsD k with hM
  have hrow : ∀ i : Fin (k + 2), ∑ j, M i j = if i.val + 1 < k + 2 then 0 else 2 := by
    intro i
    rw [hM, simpleCorootsD, sum_twoTermRows_apply]
    by_cases h : i.val + 1 < k + 2 <;> norm_num [h]
  have h0 : ∑ i, x i * ∑ j, M i j = 0 := by
    calc ∑ i, x i * ∑ j, M i j = ∑ i, ∑ j, x i * M i j := by simp [Finset.mul_sum]
      _ = ∑ j, ∑ i, x i * M i j := Finset.sum_comm
      _ = ∑ j, (x ᵥ* M) j := by simp [Matrix.vecMul, dotProduct]
      _ = 0 := by rw [hx']; simp
  rw [Fin.sum_univ_castSucc] at h0
  have hchain : ∀ i : Fin (k + 1), x i.castSucc * ∑ j, M i.castSucc j = 0 := by
    intro i
    have hi : (i.castSucc : Fin (k + 2)).val + 1 < k + 2 := by
      have := i.isLt; simp only [Fin.val_castSucc]; omega
    rw [hrow, ite_eq_left hi, mul_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hchain i] at h0
  simp only [Finset.sum_const_zero, zero_add] at h0
  rw [hrow, ite_eq_right (by simp only [Fin.val_last]; omega)] at h0
  linarith

/-- The chain rows of `simpleCorootsD k` are triangular on the first `k + 1` coordinates. -/
private lemma simpleCorootsD_submatrix_castSucc_vecMul_injective (k : ℕ) :
    Function.Injective ((simpleCorootsD k).submatrix Fin.castSucc Fin.castSucc).vecMul := by
  refine vecMul_injective_of_submatrix_isUpperTriangular id (fun i j hji ↦ ?_) fun i ↦ ?_
  · have _ : j.val < i.val := hji
    have _ : ((i.castSucc : Fin (k + 2)) : ℕ) = (i : ℕ) := rfl
    have hcj : ((j.castSucc : Fin (k + 2)) : ℕ) = (j : ℕ) := rfl
    have _ := i.isLt
    have _ := j.isLt
    simp only [Matrix.submatrix_apply, id_eq, simpleCorootsD, twoTermRows_apply,
      Fin.ext_iff, forkIndex_val, Fin.orderSucc_castSucc, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have _ : ((i.castSucc : Fin (k + 2)) : ℕ) = (i : ℕ) := rfl
    have _ := i.isLt
    simp only [Matrix.submatrix_apply, id_eq, simpleCorootsD, twoTermRows_apply,
      Fin.ext_iff, forkIndex_val, Fin.orderSucc_castSucc, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- **The simple coroots of type `Dₙ` are independent.** No coordinate makes the matrix
triangular, since the fork row shares both of its coordinates with earlier rows, so the argument
runs in two steps: the coordinate sum kills every chain row, so a relation has no fork term, and
the chain rows are then triangular on the coordinates below the top. -/
private lemma simpleCorootsD_vecMul_injective (k : ℕ) :
    Function.Injective (simpleCorootsD k).vecMul := by
  refine (injective_iff_map_eq_zero (simpleCorootsD k).vecMulLinear.toAddMonoidHom).2 fun x hx ↦ ?_
  set M := simpleCorootsD k
  have hx' : x ᵥ* M = 0 := by
    calc
      x ᵥ* M = M.vecMulLinear x := (Matrix.vecMulLinear_apply M x).symm
      _ = 0 := hx
  have hlast := simpleCorootsD_vecMul_eq_zero_last k hx'
  have hrestrict : (fun i : Fin (k + 1) ↦ x i.castSucc) ᵥ*
      M.submatrix Fin.castSucc Fin.castSucc = 0 := by
    funext j
    have e1 : ((fun i : Fin (k + 1) ↦ x i.castSucc) ᵥ*
        M.submatrix Fin.castSucc Fin.castSucc) j =
        ∑ i : Fin (k + 1), x i.castSucc * M i.castSucc j.castSucc := by
      simp [Matrix.vecMul, dotProduct]
    have e2 : (x ᵥ* M) j.castSucc =
        ∑ i : Fin (k + 1), x i.castSucc * M i.castSucc j.castSucc +
          x (Fin.last (k + 1)) * M (Fin.last (k + 1)) j.castSucc := by
      simp only [Matrix.vecMul, dotProduct]
      exact Fin.sum_univ_castSucc _
    have e3 : (x ᵥ* M) j.castSucc = 0 := by rw [hx']; simp
    rw [e3, hlast, zero_mul, add_zero] at e2
    rw [e1, ← e2]
    simp
  have hzero : (fun i : Fin (k + 1) ↦ x i.castSucc) = 0 := by
    refine simpleCorootsD_submatrix_castSucc_vecMul_injective k ?_
    have hzeroVecMul :
        (fun v ↦ v ᵥ* M.submatrix Fin.castSucc Fin.castSucc) (0 : Fin (k + 1) → ℚ) = 0 := by
      exact Matrix.zero_vecMul _
    exact hrestrict.trans hzeroVecMul.symm
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact hlast
  · exact congrFun hzero j

/-- **The Cartan matrix of type `Dₙ` is positive definite** over `ℚ`, at every rank: it is the
Gram matrix of the simple coroots, which are independent, up to the reversal of indices between
Bourbaki's order and `CartanMatrix.D`. The coordinate model needs two
coordinates for its fork, so the ranks `0` and `1` are handled apart: at rank `0` the matrix is
empty and positive definiteness is vacuous, and at rank `1` Mathlib's `CartanMatrix.D_one`
identifies the matrix with `A 1`. -/
theorem posDef_map_intCast_cartanMatrix_D :
    ∀ n : ℕ, ((CartanMatrix.D n).map (Int.cast : ℤ → ℚ)).PosDef
  | 0 => Matrix.PosDef.of_isEmpty _
  | 1 => by rw [CartanMatrix.D_one]; exact posDef_map_intCast_cartanMatrix_A 1
  | (k + 2) => by
      have h := (Matrix.PosDef.mul_conjTranspose_self _
        (simpleCorootsD_vecMul_injective k)).submatrix (Fin.rev_injective (n := k + 2))
      rw [simpleCorootsD_mul_conjTranspose] at h
      convert h using 1
      ext i j
      simp

/-- **The Cartan matrix of type `Dₙ` is positive definite** over `ℤ`, at every rank. -/
theorem posDef_cartanMatrix_D (n : ℕ) : (CartanMatrix.D n).PosDef :=
  Matrix.posDef_map_intCast_iff.mp (posDef_map_intCast_cartanMatrix_D n)

/-- **The Cartan matrix of type `Dₙ` is of finite type**, at every rank. The family is simply
laced, so the constant-one vector is a symmetriser and `TauCeti.posDef_map_intCast_cartanMatrix_D`
is the positive definiteness of its symmetrisation. -/
theorem isFiniteType_cartanMatrix_D (n : ℕ) : IsFiniteType (CartanMatrix.D n) :=
  isFiniteType_of_posDef_map_intCast (fun i ↦ CartanMatrix.D_diag n i)
    (fun i j hij ↦ CartanMatrix.D_off_diag_nonpos n i j hij) (posDef_map_intCast_cartanMatrix_D n)

end TauCeti
