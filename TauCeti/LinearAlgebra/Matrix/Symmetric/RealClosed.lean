/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection

/-!
# Orthogonal diagonalization of symmetric matrices over a real closed field

Over a real closed field `R`, every symmetric matrix `H` is orthogonally diagonalizable:
`H = P D Pᵀ` with `P` orthogonal and `D` diagonal. This is the spectral theorem for real
symmetric matrices, with `ℝ` replaced by an arbitrary real closed field.

The proof follows the classical route. The matrix has an eigenvalue `c` in the algebraically
closed field `R[i] = QuadraticAlgebra R (-1) 0`, with an eigenvector `w = x + i y`. Comparing real
and imaginary parts gives `H x = Re c • x - Im c • y` and `H y = Im c • x + Re c • y`, and the
symmetry `x ⬝ᵥ H y = y ⬝ᵥ H x` gives `Im c (x ⬝ᵥ x + y ⬝ᵥ y) = 0`, so `c` is real and `x` or
`y` is a real eigenvector `v`. A Householder reflection `A` carries `v` to `s` times the first
basis vector, where `s` is a square root of `v ⬝ᵥ v` in `R`. Then `A H Aᵀ` is block diagonal,
with the eigenvalue in the corner and a symmetric matrix of smaller size in the other block, to
which induction applies.

## Main results

* `Matrix.IsSymm.exists_mulVec_eq_smul`: a nonempty symmetric matrix over a real closed field has
  an eigenvector with an eigenvalue in the field.
* `Matrix.IsSymm.exists_mem_orthogonalGroup_eq_mul_diagonal_mul_transpose`: a symmetric matrix
  over a real closed field is `P * diagonal d * Pᵀ` for an orthogonal matrix `P`.

No order on `R` is assumed: the proofs choose one with `IsSemireal.exists_linearOrder`, which
for a real closed field is the unique order whose nonnegative elements are the squares.
-/

public section

namespace Matrix

open scoped TauCeti.RealClosure

variable {R n : Type*} [Field R] [IsRealClosed R] [Fintype n]

omit [IsRealClosed R] in
/-- The real part of `M *ᵥ w` for a matrix `M` over `R` acting on a vector over `R[i]`. -/
private theorem re_map_mulVec (M : Matrix n n R) (w : n → QuadraticAlgebra R (-1) 0) (i : n) :
    ((M.map (algebraMap R _) *ᵥ w) i).re = (M *ᵥ fun j ↦ (w j).re) i := by
  simp only [mulVec, dotProduct, map_apply]
  rw [← QuadraticAlgebra.reₗ_apply (-1 : R) 0, map_sum]
  simp [← Algebra.smul_def]

omit [IsRealClosed R] in
/-- The imaginary part of `M *ᵥ w` for a matrix `M` over `R` acting on a vector over `R[i]`. -/
private theorem im_map_mulVec (M : Matrix n n R) (w : n → QuadraticAlgebra R (-1) 0) (i : n) :
    ((M.map (algebraMap R _) *ᵥ w) i).im = (M *ᵥ fun j ↦ (w j).im) i := by
  simp only [mulVec, dotProduct, map_apply]
  rw [← QuadraticAlgebra.imₗ_apply (-1 : R) 0, map_sum]
  simp [← Algebra.smul_def]

omit [IsRealClosed R] in
/-- If a symmetric matrix over a linearly ordered field acts on a pair `(x, y) ≠ (0, 0)` as
multiplication by `a + i b` acts on `x + i y`, then `b = 0`. -/
private theorem IsSymm.eq_zero_of_mulVec_eq_sub_of_mulVec_eq_add [LinearOrder R]
    [IsStrictOrderedRing R] {H : Matrix n n R} (hH : H.IsSymm) {x y : n → R} {a b : R}
    (hxy : x ≠ 0 ∨ y ≠ 0) (hx : H *ᵥ x = a • x - b • y) (hy : H *ᵥ y = b • x + a • y) :
    b = 0 := by
  have hsymm : x ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm]
  have hpos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    have h₁ : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x j)
    have h₂ : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (y j)
    rcases hxy with h | h
    · have := lt_of_le_of_ne h₁ (Ne.symm (mt dotProduct_self_eq_zero.1 h))
      linarith
    · have := lt_of_le_of_ne h₂ (Ne.symm (mt dotProduct_self_eq_zero.1 h))
      linarith
  rw [hx, hy] at hsymm
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_comm y x] at hsymm
  have : b * (x ⬝ᵥ x + y ⬝ᵥ y) = 0 := by linear_combination hsymm
  exact (mul_eq_zero.1 this).resolve_right hpos.ne'

/-- **Real eigenvectors of symmetric matrices.** A symmetric matrix over a real closed field, of
positive size, has an eigenvector `v ≠ 0` with `H *ᵥ v = μ • v` for some `μ` in the field. -/
theorem IsSymm.exists_mulVec_eq_smul [Nonempty n] {H : Matrix n n R} (hH : H.IsSymm) :
    ∃ (μ : R) (v : n → R), v ≠ 0 ∧ H *ᵥ v = μ • v := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := R)
  -- An eigenvector `w = x + i y` over `R[i]`, with eigenvalue `c`.
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue
    (H.map (algebraMap R (QuadraticAlgebra R (-1) 0))).mulVecLin
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hHw : H.map (algebraMap R _) *ᵥ w = c • w := by
    rw [← mulVecLin_apply]
    exact hw.apply_eq_smul
  set x : n → R := fun j ↦ (w j).re
  set y : n → R := fun j ↦ (w j).im
  have hx : H *ᵥ x = c.re • x - c.im • y := by
    ext i
    rw [← re_map_mulVec, hHw]
    simp [x, y]
    ring
  have hy : H *ᵥ y = c.im • x + c.re • y := by
    ext i
    rw [← im_map_mulVec, hHw]
    simp [x, y]
    ring
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    exact hw.2 (funext fun j ↦ QuadraticAlgebra.ext (congrFun h.1 j) (congrFun h.2 j))
  -- The symmetry of `H` forces `Im c = 0`.
  have him := hH.eq_zero_of_mulVec_eq_sub_of_mulVec_eq_add hxy hx hy
  rw [him, zero_smul, sub_zero] at hx
  rw [him, zero_smul, zero_add] at hy
  rcases hxy with h | h
  · exact ⟨c.re, x, h, hx⟩
  · exact ⟨c.re, y, h, hy⟩

variable [DecidableEq n]

omit [IsRealClosed R] [DecidableEq n] in
/-- The entries of `X * diagonal e * Xᵀ`. -/
private theorem mul_diagonal_mul_transpose_apply {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m R) (e : m → R) (i j : m) :
    (X * diagonal e * Xᵀ : Matrix m m R) i j = ∑ k, X i k * e k * X j k := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

/-- **Deflation.** For a symmetric matrix `H` over a real closed field, some orthogonal `A` makes
the first column of `A H Aᵀ` a multiple of the first basis vector: `A` carries a unit eigenvector
of `H` to that basis vector. -/
private theorem IsSymm.exists_mem_orthogonalGroup_mul_mul_transpose_apply_zero {N : ℕ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) R} (hH : H.IsSymm) :
    ∃ A ∈ orthogonalGroup (Fin (N + 1)) R, ∃ μ : R,
      ∀ i, (A * H * Aᵀ) i 0 = μ * (Pi.single 0 1 : Fin (N + 1) → R) i := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := R)
  obtain ⟨μ, v, hv, hHv⟩ := hH.exists_mulVec_eq_smul
  obtain ⟨s, hs⟩ : IsSquare (v ⬝ᵥ v) :=
    IsRealClosed.nonneg_iff_isSquare.1 (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j))
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hv (dotProduct_self_eq_zero.1 (by simpa using hs))
  obtain ⟨A, hA, hAv⟩ :=
    TauCeti.exists_mem_orthogonalGroup_mulVec_eq_smul_single hs.symm (0 : Fin (N + 1))
  have hAe : Aᵀ *ᵥ Pi.single 0 1 = s⁻¹ • v := by
    have : Aᵀ *ᵥ (A *ᵥ v) = v := by
      rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).1 hA, one_mulVec]
    rw [hAv, mulVec_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have hMe : (A * H * Aᵀ) *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hAe, mulVec_smul, hHv, smul_comm, mulVec_smul,
      mulVec_smul, hAv, smul_smul, smul_smul, inv_mul_cancel_right₀ hs0]
  refine ⟨A, hA, μ, fun i ↦ ?_⟩
  have := congrFun hMe i
  rwa [mulVec_single_one] at this

omit [IsRealClosed R] in
/-- **Assembly.** If the first column of a symmetric matrix `M` is `μ` times the first basis
vector and its lower right block is `P' * diagonal d' * P'ᵀ` with `P'` orthogonal, then `M` is
`B * diagonal (Fin.cons μ d') * Bᵀ` for the orthogonal `B` with blocks `1` and `P'`. -/
private theorem IsSymm.exists_mem_orthogonalGroup_eq_of_submatrix_succ {N : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) R} (hM : M.IsSymm) {μ : R}
    (hMcol : ∀ i, M i 0 = μ * (Pi.single 0 1 : Fin (N + 1) → R) i)
    {P' : Matrix (Fin N) (Fin N) R} (hP' : P' ∈ orthogonalGroup (Fin N) R) {d' : Fin N → R}
    (hd' : M.submatrix Fin.succ Fin.succ = P' * diagonal d' * P'ᵀ) :
    ∃ B ∈ orthogonalGroup (Fin (N + 1)) R, M = B * diagonal (Fin.cons μ d') * Bᵀ := by
  have hMrow : ∀ j, M 0 j = μ * (Pi.single 0 1 : Fin (N + 1) → R) j := fun j ↦ by
    rw [← hMcol j, hM.apply]
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) R := of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i ↦ Fin.cases 0 (fun j ↦ P' i j) j) i
  have hB00 : B 0 0 = 1 := rfl
  have hB0s : ∀ j : Fin N, B 0 j.succ = 0 := fun _ ↦ rfl
  have hBs0 : ∀ i : Fin N, B i.succ 0 = 0 := fun _ ↦ rfl
  have hBss : ∀ i j : Fin N, B i.succ j.succ = P' i j := fun _ _ ↦ rfl
  clear_value B
  refine ⟨B, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
      simp only [transpose_apply, hB00, hB0s, hBs0, hBss, mul_zero, zero_mul, mul_one,
        Finset.sum_const_zero, add_zero, zero_add, one_apply_eq,
        one_apply_ne (Fin.succ_ne_zero _), one_apply_ne (Fin.succ_ne_zero _).symm]
    have := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).1 hP') i) j
    rw [Matrix.mul_apply] at this
    simp only [transpose_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp only [Fin.succ_inj]
  · ext i j
    rw [mul_diagonal_mul_transpose_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
      simp only [hB00, hB0s, hBs0, hBss, hMcol, hMrow, mul_zero, zero_mul, mul_one,
        Finset.sum_const_zero, add_zero, zero_add, Fin.cons_zero, Fin.cons_succ,
        Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _), one_mul]
    have := congrFun (congrFun hd' i) j
    rwa [submatrix_apply, mul_diagonal_mul_transpose_apply] at this

/-- The orthogonal diagonalization over `Fin N`, by induction on `N`. -/
private theorem IsSymm.exists_mem_orthogonalGroup_fin :
    ∀ {N : ℕ} {H : Matrix (Fin N) (Fin N) R}, H.IsSymm →
      ∃ P ∈ orthogonalGroup (Fin N) R, ∃ d : Fin N → R, H = P * diagonal d * Pᵀ
  | 0, H, _ => ⟨1, one_mem _, 0, Subsingleton.elim _ _⟩
  | N + 1, H, hH => by
    obtain ⟨A, hA, μ, hMcol⟩ := hH.exists_mem_orthogonalGroup_mul_mul_transpose_apply_zero
    have hAA : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' _ _).1 hA
    have hM : (A * H * Aᵀ).IsSymm := by
      simp only [IsSymm, transpose_mul, transpose_transpose, hH.eq, mul_assoc]
    obtain ⟨P', hP', d', hd'⟩ := IsSymm.exists_mem_orthogonalGroup_fin (hM.submatrix Fin.succ)
    obtain ⟨B, hB, hMB⟩ := hM.exists_mem_orthogonalGroup_eq_of_submatrix_succ hMcol hP' hd'
    -- Undo the change of basis: `H = Aᵀ (A H Aᵀ) A`.
    refine ⟨Aᵀ * B, ?_, Fin.cons μ d', ?_⟩
    · rw [mem_orthogonalGroup_iff, transpose_mul, transpose_transpose, mul_assoc,
        ← mul_assoc B, (mem_orthogonalGroup_iff _ _).1 hB, one_mul, hAA]
    · calc H = Aᵀ * (A * H * Aᵀ) * A := by
            rw [← mul_assoc, ← mul_assoc, hAA, one_mul, mul_assoc, hAA, mul_one]
        _ = _ := by rw [hMB, transpose_mul, transpose_transpose]; simp only [mul_assoc]

/-- **The spectral theorem over a real closed field.** A symmetric matrix over a real closed
field is `P * diagonal d * Pᵀ` for an orthogonal matrix `P`. -/
theorem IsSymm.exists_mem_orthogonalGroup_eq_mul_diagonal_mul_transpose {H : Matrix n n R}
    (hH : H.IsSymm) :
    ∃ P ∈ orthogonalGroup n R, ∃ d : n → R, H = P * diagonal d * Pᵀ := by
  let e := Fintype.equivFin n
  obtain ⟨P, hP, d, hd⟩ := IsSymm.exists_mem_orthogonalGroup_fin (hH.submatrix e.symm)
  refine ⟨P.submatrix e e, ?_, d ∘ e, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_submatrix, submatrix_mul_equiv,
      (mem_orthogonalGroup_iff _ _).1 hP, submatrix_one_equiv]
  · rw [← submatrix_diagonal_equiv, transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, ← hd, submatrix_submatrix]
    simp

end Matrix
