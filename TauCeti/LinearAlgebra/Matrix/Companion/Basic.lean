/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# The companion matrix with a given last column or first row

For a vector `a` of length `n`, `Matrix.companion a` is the `n × n` matrix with ones on the
subdiagonal, last column `a`, and zeros elsewhere. The companion matrices of polynomials
(`Polynomial.companion`) and of skew polynomials (`SkewPolynomial.companion`) are the cases in which
`a` consists of the negatives of the coefficients. If `Φ` is a semilinear map and
`Φ ^ n w = ∑ aᵢ Φ ^ i w`, then `Matrix.companion a` describes the action of `Φ` on the linear
combinations of `w, Φ w, …, Φ ^ (n - 1) w` (`LinearMap.sum_companion_mulVec_smul`).

For a vector `q` of length `n`, `Matrix.rowCompanion q` is the `n × n` matrix with ones on the
subdiagonal, first row `q`, and zeros elsewhere.

For a vector `p` of length `n + 1`, `Matrix.equationCompanion p` is the matrix of the first-order
system attached to a linear equation `∑ j ≤ n, pⱼ yⱼ = 0` that need not be monic: it has `pₙ` on the
superdiagonal, last row `-p₀, …, -pₙ₋₁`, and zeros elsewhere.

## Main definitions

* `Matrix.companion`: the companion matrix with a given last column.
* `Matrix.rowCompanion`: the companion matrix with a given first row.
* `Matrix.equationCompanion`: the companion matrix of a linear equation that need not be monic.

## Main results

* `Matrix.companion_mulVec_apply_zero`, `Matrix.companion_mulVec_apply_succ`: the action on
  column vectors,
  `(x₀, …, xₙ) ↦ (a₀ xₙ, x₀ + a₁ xₙ, …, xₙ₋₁ + aₙ xₙ)`.
* `Matrix.equationCompanion_mulVec_apply`: the action of the companion matrix of an equation on
  column vectors.
* `Matrix.det_companion_succ`: the determinant is `(-1) ^ n * a₀` in size `n + 1`.
* `Matrix.exists_forall_castSucc_eq_commutator_companion`: every matrix agrees with a commutator
  with `Matrix.companion a` outside the last column.
-/

public section

namespace Matrix

section Entries

variable {R : Type*} [Zero R] [One R] {n : ℕ}

/-- **The companion matrix** with last column `a`: the square matrix with ones on the subdiagonal,
last column `a`, and zeros elsewhere. -/
def companion (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then a i else 0

/-- The entries of the companion matrix. The comparisons are between natural numbers, so no index
wraps around. -/
protected theorem companion_apply (a : Fin n → R) (i j : Fin n) :
    companion a i j = if (i : ℕ) = j + 1 then 1 else if (j : ℕ) + 1 = n then a i else 0 :=
  (rfl)

/-- Before the last column, the companion matrix sends a coordinate vector to the next one. -/
@[simp]
theorem companion_apply_castSucc (a : Fin (n + 1) → R) (i : Fin (n + 1)) (j : Fin n) :
    companion a i j.castSucc = if j.succ = i then 1 else 0 := by
  simp [Matrix.companion_apply, j.isLt.ne, Fin.ext_iff, eq_comm]

/-- The last column of the companion matrix of `a` is `a`. -/
@[simp]
theorem companion_apply_last (a : Fin (n + 1) → R) (i : Fin (n + 1)) :
    companion a i (Fin.last n) = a i := by
  simp [Matrix.companion_apply, i.isLt.ne]

/-- **The companion matrix with first row `q`**: the square matrix with ones on the subdiagonal,
first row `q`, and zeros elsewhere. It is the transpose of `Matrix.companion` with both orders of
the indices reversed (`Matrix.rowCompanion_eq_submatrix`). -/
def rowCompanion (q : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 then q j else 0

/-- The entries of the companion matrix with a given first row. The comparisons are between natural
numbers, so no index wraps around. -/
protected theorem rowCompanion_apply (q : Fin n → R) (i j : Fin n) :
    rowCompanion q i j = if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 then q j else 0 :=
  (rfl)

/-- The first row of the companion matrix with first row `q` is `q`. -/
@[simp]
theorem rowCompanion_apply_zero (q : Fin (n + 1) → R) (j : Fin (n + 1)) :
    rowCompanion q 0 j = q j := by
  simp [Matrix.rowCompanion_apply]

/-- Below the first row, the companion matrix with a given first row has ones on the subdiagonal
and zeros elsewhere. -/
@[simp]
theorem rowCompanion_apply_succ (q : Fin (n + 1) → R) (i : Fin n) (j : Fin (n + 1)) :
    rowCompanion q i.succ j = if i.castSucc = j then 1 else 0 := by
  simp [Matrix.rowCompanion_apply, Fin.ext_iff]

theorem rowCompanion_eq_submatrix (q : Fin n → R) :
    rowCompanion q = (companion (q ∘ Fin.rev))ᵀ.submatrix Fin.rev Fin.rev := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [Matrix.rowCompanion_apply, submatrix_apply, transpose_apply, Matrix.companion_apply,
    Function.comp_apply, Fin.rev_rev, Fin.val_rev]
  split_ifs <;> first | rfl | omega

@[simp]
theorem map_rowCompanion {S : Type*} [Zero S] [One S] (f : R → S) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (q : Fin n → R) : (rowCompanion q).map f = rowCompanion (f ∘ q) := by
  ext i j
  simp only [map_apply, Matrix.rowCompanion_apply, Function.comp_apply]
  split_ifs <;> simp [h₀, h₁]

theorem rowCompanion_injective : Function.Injective (rowCompanion : (Fin n → R) → _) := by
  cases n with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim _ _
  | succ n => exact fun q q' h ↦ funext fun j ↦ by simpa using congr($h 0 j)

end Entries

section MulVec

variable {R : Type*} [NonAssocSemiring R] {n : ℕ}

/-- The coordinate of index `0` of the product of a companion matrix and a column vector. -/
@[simp]
theorem companion_mulVec_apply_zero (a x : Fin (n + 1) → R) :
    (companion a *ᵥ x) 0 = a 0 * x (Fin.last n) := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- The coordinates of positive index of the product of a companion matrix and a column vector. -/
@[simp]
theorem companion_mulVec_apply_succ (a x : Fin (n + 1) → R) (i : Fin n) :
    (companion a *ᵥ x) i.succ = x i.castSucc + a i.succ * x (Fin.last n) := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

end MulVec

section Equation

variable {R : Type*} {n : ℕ}

section Entries

variable [Zero R] [Neg R]

/-- **The companion matrix of the equation `∑ j ≤ n, pⱼ yⱼ = 0`**, which need not be monic: the
square matrix with `pₙ` on the superdiagonal, last row `-p₀, …, -pₙ₋₁`, and zeros elsewhere. If
`pₙ = 1`, then it is the transpose of `Matrix.companion`
(`Matrix.equationCompanion_eq_transpose_companion`). -/
def equationCompanion (p : Fin (n + 1) → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦ if (i : ℕ) + 1 = n then -p j.castSucc
    else if (j : ℕ) = i + 1 then p (Fin.last n) else 0

/-- The entries of the companion matrix of an equation. The comparisons are between natural numbers,
so no index wraps around. -/
protected theorem equationCompanion_apply (p : Fin (n + 1) → R) (i j : Fin n) :
    equationCompanion p i j = if (i : ℕ) + 1 = n then -p j.castSucc
      else if (j : ℕ) = i + 1 then p (Fin.last n) else 0 :=
  (rfl)

/-- The last row of the companion matrix of an equation consists of the negatives of the
coefficients before the leading one. -/
@[simp]
theorem equationCompanion_apply_last (p : Fin (n + 2) → R) (j : Fin (n + 1)) :
    equationCompanion p (Fin.last n) j = -p j.castSucc := by
  simp [Matrix.equationCompanion_apply]

/-- Above the last row, the companion matrix of an equation has the leading coefficient on the
superdiagonal and zeros elsewhere. -/
@[simp]
theorem equationCompanion_apply_castSucc (p : Fin (n + 2) → R) (i : Fin n) (j : Fin (n + 1)) :
    equationCompanion p i.castSucc j = if i.succ = j then p (Fin.last (n + 1)) else 0 := by
  simp [Matrix.equationCompanion_apply, i.isLt.ne, Fin.ext_iff, eq_comm]

/-- The companion matrix of a monic equation is the transpose of the companion matrix whose last
column consists of the negatives of the other coefficients. -/
theorem equationCompanion_eq_transpose_companion [One R] {p : Fin (n + 1) → R}
    (hp : p (Fin.last n) = 1) :
    equationCompanion p = (companion fun i ↦ -p i.castSucc)ᵀ := by
  ext i j
  have := j.isLt
  simp only [Matrix.equationCompanion_apply, transpose_apply, Matrix.companion_apply, hp]
  split_ifs <;> first | rfl | omega

/-- A map that preserves zero and negation, such as a ring homomorphism, carries the companion
matrix of an equation to that of the image of the equation. -/
@[simp]
theorem map_equationCompanion {S : Type*} [Zero S] [Neg S] (f : R → S) (h₀ : f 0 = 0)
    (hneg : ∀ a, f (-a) = -f a) (p : Fin (n + 1) → R) :
    (equationCompanion p).map f = equationCompanion (f ∘ p) := by
  ext i j
  simp only [map_apply, Matrix.equationCompanion_apply, Function.comp_apply]
  split_ifs <;> simp [h₀, hneg]

end Entries

section MulVec

variable [NonUnitalNonAssocRing R]

/-- The coordinates before the last of the product of the companion matrix of an equation and a
column vector `x` are the products `pₙ xᵢ₊₁`. -/
@[simp]
theorem equationCompanion_mulVec_apply_castSucc (p : Fin (n + 2) → R) (x : Fin (n + 1) → R)
    (i : Fin n) : (equationCompanion p *ᵥ x) i.castSucc = p (Fin.last (n + 1)) * x i.succ := by
  simp [mulVec, dotProduct]

/-- The last coordinate of the product of the companion matrix of an equation and a column vector
`x` is `-∑ j < n, pⱼ xⱼ`. -/
@[simp]
theorem equationCompanion_mulVec_apply_last (p : Fin (n + 2) → R) (x : Fin (n + 1) → R) :
    (equationCompanion p *ᵥ x) (Fin.last n) = -∑ j, p j.castSucc * x j := by
  simp [mulVec, dotProduct]

/-- The product of the companion matrix of an equation and a column vector `x`: the coordinate of
index `i` is `pₙ xᵢ₊₁` if `i + 1 < n`, and the last coordinate is `-∑ j < n, pⱼ xⱼ`. -/
theorem equationCompanion_mulVec_apply (p : Fin (n + 1) → R) (x : Fin n → R) (i : Fin n) :
    (equationCompanion p *ᵥ x) i =
      if h : (i : ℕ) + 1 < n then p (Fin.last n) * x ⟨i + 1, h⟩
      else -∑ j : Fin n, p j.castSucc * x j := by
  obtain _ | n := n
  · exact i.elim0
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [← Fin.succ_mk]

end MulVec

end Equation

/-- The determinant of a companion matrix of positive size is, up to a sign determined by the size,
the first entry of its last column. -/
@[simp]
theorem det_companion_succ {R : Type*} [CommRing R] {n : ℕ} (a : Fin (n + 1) → R) :
    (companion a).det = (-1) ^ n * a 0 := by
  -- the first row has only its last entry, whose minor is the identity matrix
  have hminor : (companion a).submatrix Fin.succ Fin.castSucc = 1 := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  rw [det_succ_row_zero, Fin.sum_univ_castSucc]
  simp [hminor]

section Commutator

variable {R : Type*} [Ring R] {n : ℕ}

/-- **Transversality of the companion matrices to commutators.** Every matrix `Y` agrees, outside
the last column, with a commutator `C * x - x * C`, where `C` is a given companion matrix. -/
theorem exists_forall_castSucc_eq_commutator_companion (a : Fin (n + 1) → R)
    (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ∃ x : Matrix (Fin (n + 1)) (Fin (n + 1)) R, ∀ (i : Fin (n + 1)) (j : Fin n),
      Y i j.castSucc = (companion a * x - x * companion a) i j.castSucc := by
  -- The columns `xⱼ` of `x` are found from the recursion `x₀ = 0`, `xⱼ₊₁ = C xⱼ - Yⱼ`.
  let col : Fin (n + 1) → Fin (n + 1) → R :=
    Fin.induction 0 fun j v ↦ companion a *ᵥ v - Y.col j.castSucc
  refine ⟨of fun i j ↦ col j i, fun i j ↦ ?_⟩
  have h : (companion a * of fun i j ↦ col j i) i j.castSucc =
      (companion a *ᵥ col j.castSucc) i := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [Matrix.sub_apply, h, Matrix.mul_apply]
  simp [col]

end Commutator

end Matrix
