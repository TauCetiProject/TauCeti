/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Sum.Order
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence

/-!
# The Pfaffian of a bordered matrix

Let `A` be a square matrix over a commutative ring and border it by two new rows and columns in
front, with corner entry `c` and rows `u`, `v`:

`[[0, c, u], [-c, 0, v], [-uᵀ, -vᵀ, A]]`.

Its Pfaffian is `c * pf A + u ⬝ᵥ P *ᵥ v` for a matrix `P` that depends only on `A`, the Pfaffian
adjugate of `A`. This is the alternating counterpart of the expansion
`det [[A, b], [c, d]] = d * det A - c ⬝ᵥ adjugate A *ᵥ b`. The Pfaffians read only the entries of
`A` above the diagonal, so the formula needs no symmetry of `A`. If `A` is alternating, the
Pfaffian adjugate satisfies `P * A = A * P = pf A • 1` over every commutative ring, so
`P = pf A • A⁻¹` when `pf A` is invertible.

## Main definitions

* `Matrix.pfaffianBorder A c u v`: the bordered matrix, indexed by `Fin 2 ⊕ₗ α`.
* `Matrix.pfaffianAdjugate A`: the matrix of the Pfaffians of `A` bordered by two unit vectors.

## Main results

* `Matrix.pfaffian_pfaffianBorder`: the Pfaffian of the bordered matrix.
* `Matrix.pfaffianAdjugate_mul_self`, `Matrix.mul_pfaffianAdjugate_self`: the Pfaffian adjugate is
  the inverse of `A` up to the factor `pf A`.
* `Matrix.pfaffianAdjugate_transpose`: the Pfaffian adjugate is skew-symmetric.
-/

public section

open Finset

namespace Matrix

variable {α R : Type*} [CommRing R]

/-- The matrix `[[0, c, u], [-c, 0, v], [-uᵀ, -vᵀ, A]]`: the matrix `A` bordered in front by two
rows and columns, with corner entry `c` and rows `u` and `v`. -/
def pfaffianBorder (A : Matrix α α R) (c : R) (u v : α → R) :
    Matrix (Fin 2 ⊕ₗ α) (Fin 2 ⊕ₗ α) R :=
  (fromBlocks !![0, c; -c, 0] (of ![u, v]) (-(of ![u, v])ᵀ) A).submatrix ofLex ofLex

/-- The defining block form of the bordered matrix. -/
theorem pfaffianBorder_def (A : Matrix α α R) (c : R) (u v : α → R) :
    pfaffianBorder A c u v =
      (fromBlocks !![0, c; -c, 0] (of ![u, v]) (-(of ![u, v])ᵀ) A).submatrix ofLex ofLex :=
  (rfl)

section Apply

variable (A : Matrix α α R) (c : R) (u v : α → R)

/-- The corner block of the bordered matrix. -/
@[simp]
theorem pfaffianBorder_apply_inl_inl (i j : Fin 2) :
    pfaffianBorder A c u v (toLex (.inl i)) (toLex (.inl j)) = !![0, c; -c, 0] i j :=
  (rfl)

/-- The two bordering rows. -/
@[simp]
theorem pfaffianBorder_apply_inl_inr (i : Fin 2) (b : α) :
    pfaffianBorder A c u v (toLex (.inl i)) (toLex (.inr b)) = ![u b, v b] i := by
  fin_cases i <;> simp [pfaffianBorder_def]

/-- The two bordering columns. -/
@[simp]
theorem pfaffianBorder_apply_inr_inl (a : α) (j : Fin 2) :
    pfaffianBorder A c u v (toLex (.inr a)) (toLex (.inl j)) = -![u a, v a] j := by
  fin_cases j <;> simp [pfaffianBorder_def]

/-- The inner block of the bordered matrix is `A`. -/
@[simp]
theorem pfaffianBorder_apply_inr_inr (a b : α) :
    pfaffianBorder A c u v (toLex (.inr a)) (toLex (.inr b)) = A a b := by
  simp [pfaffianBorder_def]

end Apply

/-- Bordering an alternating matrix gives a skew-symmetric matrix. -/
theorem pfaffianBorder_transpose {A : Matrix α α R} (hA : Aᵀ = -A) (c : R) (u v : α → R) :
    (pfaffianBorder A c u v)ᵀ = -pfaffianBorder A c u v := by
  ext i j
  induction i using Lex.rec with | _ i
  induction j using Lex.rec with | _ j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp
  · simp
  · simp
  · simpa using congrFun₂ hA i j

/-- Bordering an alternating matrix gives a matrix with zero diagonal. -/
theorem pfaffianBorder_apply_self {A : Matrix α α R} (hA₀ : ∀ i, A i i = 0) (c : R) (u v : α → R)
    (i : Fin 2 ⊕ₗ α) : pfaffianBorder A c u v i i = 0 := by
  induction i using Lex.rec with | _ i
  rcases i with i | i
  · fin_cases i <;> simp
  · simp [hA₀]

/-- The first bordering row is not seen by submatrices that avoid its index. -/
private theorem pfaffianBorder_submatrix_eq {β : Type*} (A : Matrix α α R) (c : R) (u v : α → R)
    (f : β → Fin 2 ⊕ₗ α) (hf : ∀ x, f x ≠ toLex (.inl 0)) :
    (pfaffianBorder A c u v).submatrix f f = (pfaffianBorder A 0 0 v).submatrix f f := by
  have key (x y : Fin 2 ⊕ₗ α) (hx : x ≠ toLex (.inl 0)) (hy : y ≠ toLex (.inl 0)) :
      pfaffianBorder A c u v x y = pfaffianBorder A 0 0 v x y := by
    induction x using Lex.rec with | _ x
    induction y using Lex.rec with | _ y
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x <;> fin_cases y <;> simp_all
    · fin_cases x <;> simp_all
    · fin_cases y <;> simp_all
    · simp
  ext x y
  exact key _ _ (hf x) (hf y)

variable [Fintype α] [LinearOrder α]

/-- The Pfaffian of the bordered matrix is linear in the first bordering row `(c, u)`. -/
private theorem exists_pfaffian_pfaffianBorder_eq (A : Matrix α α R) (v : α → R) :
    ∃ (k : R) (m : α → R), ∀ c u, (pfaffianBorder A c u v).pfaffian = c * k + u ⬝ᵥ m := by
  let a : Fin 2 ⊕ₗ α := toLex (.inl 0)
  have ha : IsBot a := fun x ↦ by
    induction x using Lex.rec with | _ x
    rcases x with x | x
    · exact Sum.Lex.inl_le_inl_iff.2 (Fin.zero_le x)
    · exact (Sum.Lex.inl_lt_inr _ _).le
  -- The minors of the expansion along the first row do not see that row.
  let w (b : Fin 2 ⊕ₗ α) : R := (-1) ^ #{x | a < x ∧ x < b} *
    ((pfaffianBorder A 0 0 v).submatrix
      (Subtype.val : {x : Fin 2 ⊕ₗ α // x ≠ a ∧ x ≠ b} → Fin 2 ⊕ₗ α) Subtype.val).pfaffian
  refine ⟨w (toLex (.inl 1)), fun i ↦ w (toLex (.inr i)), fun c u ↦ ?_⟩
  have hsum : (pfaffianBorder A c u v).pfaffian =
      ∑ b : {b : Fin 2 ⊕ₗ α // b ≠ a}, pfaffianBorder A c u v a b * w b := by
    rw [pfaffian_eq_sum_mul_pfaffian_submatrix _ ha]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [pfaffianBorder_submatrix_eq A c u v _ fun x ↦ x.property.1,
      mul_comm _ (pfaffianBorder A c u v a b), mul_assoc]
    congr!
  have ha0 : pfaffianBorder A c u v a a * w a = 0 := by simp [a]
  have hall : ∑ b : {b : Fin 2 ⊕ₗ α // b ≠ a}, pfaffianBorder A c u v a b * w b =
      ∑ b, pfaffianBorder A c u v a b * w b := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ a) fun b ↦ pfaffianBorder A c u v a b * w b,
      left_eq_add]
    exact sum_eq_zero fun b _ ↦ by rw [not_ne_iff.1 b.property, ha0]
  rw [hsum, hall, ← Equiv.sum_comp toLex, Fintype.sum_sum_type, Fin.sum_univ_two, ha0]
  simp [a, dotProduct]

/-- Exchanging the two bordering rows changes the sign of the Pfaffian. -/
private theorem pfaffian_pfaffianBorder_swap (A : Matrix α α R) (c : R) (u v : α → R) :
    (pfaffianBorder A c u v).pfaffian = -(pfaffianBorder A (-c) v u).pfaffian := by
  wlog hA : Aᵀ = -A generalizing A with H
  · -- Only the entries of `A` above the diagonal matter, and these extend to a skew matrix.
    let B : Matrix α α R := ofStrictUpper fun p ↦ A p.val.1 p.val.2
    have hB (c : R) (u v : α → R) :
        (pfaffianBorder A c u v).pfaffian = (pfaffianBorder B c u v).pfaffian := by
      refine pfaffian_congr fun x y hxy ↦ ?_
      induction x using Lex.rec with | _ x
      induction y using Lex.rec with | _ y
      rcases x with a | a <;> rcases y with b | b <;> simp only [pfaffianBorder_apply_inl_inl,
        pfaffianBorder_apply_inl_inr, pfaffianBorder_apply_inr_inl, pfaffianBorder_apply_inr_inr]
      exact (ofStrictUpper_apply_of_lt (fun p ↦ A p.val.1 p.val.2)
        ⟨(a, b), Sum.Lex.inr_lt_inr_iff.1 hxy⟩).symm
    rw [hB, hB, H B (transpose_ofStrictUpper _)]
  let σ : Equiv.Perm (Fin 2 ⊕ₗ α) := Equiv.swap (toLex (.inl 0)) (toLex (.inl 1))
  have hσ : (pfaffianBorder A (-c) v u).submatrix σ σ = pfaffianBorder A c u v := by
    ext x y
    induction x using Lex.rec with | _ x
    induction y using Lex.rec with | _ y
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x <;> fin_cases y <;> simp [σ]
    · fin_cases x <;> simp [σ, Equiv.swap_apply_def]
    · fin_cases y <;> simp [σ, Equiv.swap_apply_def]
    · simp [σ, Equiv.swap_apply_def]
  have hsign (h : DecidableEq (Fin 2 ⊕ₗ α)) : @Equiv.Perm.sign _ h _ σ = -1 := by
    have hne : (toLex (.inl 0) : Fin 2 ⊕ₗ α) ≠ toLex (.inl 1) := by simp
    convert Equiv.Perm.sign_swap hne
  rw [← hσ, pfaffian_submatrix_perm _ σ fun i j _ ↦ ?_, hsign]
  · simp
  · simpa using congrFun₂ (pfaffianBorder_transpose hA (-c) v u) i j

/-- Bordering by a zero second row only sees the corner. -/
private theorem pfaffian_pfaffianBorder_zero_zero (A : Matrix α α R) (c : R) :
    (pfaffianBorder A c 0 0).pfaffian = c * A.pfaffian := by
  have h : (of ![(0 : α → R), 0]) = 0 := by ext i j; fin_cases i <;> rfl
  rw [pfaffianBorder_def, h, pfaffian_fromBlocks_zero₁₂, pfaffian_fin_two]
  simp

/-- The **Pfaffian adjugate** of a square matrix `A`: its `(a, b)` entry is the Pfaffian of
`A` bordered by the unit rows `Pi.single a 1` and `Pi.single b 1`, with corner entry `0`. -/
def pfaffianAdjugate (A : Matrix α α R) : Matrix α α R :=
  of fun a b ↦ (pfaffianBorder A 0 (Pi.single a 1) (Pi.single b 1)).pfaffian

/-- The defining formula for the Pfaffian adjugate. -/
theorem pfaffianAdjugate_apply (A : Matrix α α R) (a b : α) :
    A.pfaffianAdjugate a b = (pfaffianBorder A 0 (Pi.single a 1) (Pi.single b 1)).pfaffian :=
  (rfl)

/-- **The Pfaffian of a bordered matrix**: with corner entry `c` and rows `u`, `v` it is
`c * pf A + u ⬝ᵥ P *ᵥ v` for the Pfaffian adjugate `P` of `A`. -/
theorem pfaffian_pfaffianBorder (A : Matrix α α R) (c : R) (u v : α → R) :
    (pfaffianBorder A c u v).pfaffian = c * A.pfaffian + u ⬝ᵥ A.pfaffianAdjugate *ᵥ v := by
  -- The Pfaffian is linear in `(c, u)` and, after an exchange, in `(-c, v)`.
  choose k m hkm using exists_pfaffian_pfaffianBorder_eq A
  have hswap (c : R) (u v : α → R) : c * k v + u ⬝ᵥ m v = c * k u - v ⬝ᵥ m u := by
    rw [← hkm, pfaffian_pfaffianBorder_swap, hkm]
    ring
  have h0 (v : α → R) : v ⬝ᵥ m 0 = 0 := by simpa using (hswap 0 0 v).symm
  have hk (v : α → R) : k v = A.pfaffian := by
    have h1 := hswap 1 0 v
    have h2 := pfaffian_pfaffianBorder_zero_zero A 1
    rw [hkm] at h2
    simp only [one_mul, zero_dotProduct, add_zero, h0, sub_zero] at h1 h2
    rw [h1, h2]
  have hm (v : α → R) : m v = A.pfaffianAdjugate *ᵥ v := by
    ext a
    have h1 (w : α → R) : m w a = -(w ⬝ᵥ m (Pi.single a 1)) := by
      simpa using hswap 0 (Pi.single a 1) w
    rw [h1, mulVec, dotProduct, dotProduct, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [pfaffianAdjugate_apply, hkm, zero_mul, zero_add, single_one_dotProduct, h1,
      single_one_dotProduct]
    ring
  rw [hkm, hk, hm]

/-- The Pfaffian adjugate is skew-symmetric. -/
theorem pfaffianAdjugate_transpose (A : Matrix α α R) :
    A.pfaffianAdjugateᵀ = -A.pfaffianAdjugate := by
  ext a b
  rw [transpose_apply, Matrix.neg_apply, pfaffianAdjugate_apply, pfaffianAdjugate_apply,
    pfaffian_pfaffianBorder_swap, neg_zero]

/-- **The Pfaffian adjugate inverts an alternating matrix up to its Pfaffian**, on the left. -/
theorem pfaffianAdjugate_mul_self {A : Matrix α α R} (hA : Aᵀ = -A) (hA₀ : ∀ i, A i i = 0) :
    A.pfaffianAdjugate * A = A.pfaffian • 1 := by
  ext a b
  -- Adding row and column `b` of `A` to the second bordering row removes that row.
  let E : Matrix (Fin 2 ⊕ₗ α) (Fin 2 ⊕ₗ α) R :=
    transvection (toLex (.inl 1)) (toLex (.inr b)) (1 : R)
  have hE : E * pfaffianBorder A 0 (Pi.single a 1) (A.col b) * Eᵀ =
      pfaffianBorder A ((Pi.single a 1 : α → R) b) (Pi.single a 1) 0 := by
    have hA' (i : α) : A b i = -A i b := by simpa using congrFun₂ hA i b
    have hEt : Eᵀ = transvection (toLex (.inr b)) (toLex (.inl 1)) (1 : R) := by
      simp [E, transvection, transpose_add]
    rw [hEt]
    ext x y
    induction x using Lex.rec with | _ x
    induction y using Lex.rec with | _ y
    rcases x with x | x <;> rcases y with y | y
    · fin_cases x <;> fin_cases y <;>
        simp [E, hA₀]
    · fin_cases x <;> simp [E, hA']
    · fin_cases y <;> simp [E]
    · simp [E]
  have hdet (h : DecidableEq (Fin 2 ⊕ₗ α)) : @det _ h _ _ _ E = 1 := by
    have hne : (toLex (.inl 1) : Fin 2 ⊕ₗ α) ≠ toLex (.inr b) := by simp
    convert det_transvection_of_ne _ _ hne (1 : R)
  have h := pfaffian_mul_mul_transpose E _
    (pfaffianBorder_transpose hA 0 (Pi.single a 1) (A.col b))
    (pfaffianBorder_apply_self hA₀ _ _ _)
  rw [hE, hdet, one_mul, pfaffian_pfaffianBorder, pfaffian_pfaffianBorder] at h
  rw [mulVec_zero, dotProduct_zero, zero_mul, zero_add, add_zero, single_one_dotProduct] at h
  have hcol : (A.pfaffianAdjugate * A) a b = (A.pfaffianAdjugate *ᵥ A.col b) a :=
    congrFun (col_mul_eq_mulVec_col ..) a
  rw [hcol, ← h]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- **The Pfaffian adjugate inverts an alternating matrix up to its Pfaffian**, on the right. -/
theorem mul_pfaffianAdjugate_self {A : Matrix α α R} (hA : Aᵀ = -A) (hA₀ : ∀ i, A i i = 0) :
    A * A.pfaffianAdjugate = A.pfaffian • 1 := by
  have h := congrArg transpose (pfaffianAdjugate_mul_self hA hA₀)
  simpa [transpose_mul, hA, pfaffianAdjugate_transpose] using h

end Matrix
