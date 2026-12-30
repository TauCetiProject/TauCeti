/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.TotallyPos

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Combinatorics.NonintersectingPaths.Binomial.Basic
import TauCeti.Data.Fin.StrictMono
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.DesnanotJacobi
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Cryer
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Fekete
import TauCeti.Order.Fin.Basic

/-!
# The initial-minor tests of Gasca and Peña

A minor on consecutive rows and consecutive columns is *initial* if its first row is the first row
of the matrix or its first column is the first column of the matrix. An `n × n` matrix has `n²`
nonempty initial minors, one for each entry, namely the minor whose last row and column are those
of the entry. Gasca and Peña proved that a matrix is totally positive as soon as its initial minors
are positive, and that it is totally nonnegative as soon as its minors on initial rows and on
initial columns are nonnegative and its leading principal minors are positive.

## Main results

* `Matrix.eq_of_forall_initialMinor_eq`: a rectangular matrix whose initial minors are nonzero is
  determined by them.
* `Matrix.forall_minor_pos_iff_forall_initialMinor_pos`: all minors of a rectangular matrix are
  positive if and only if its initial minors are.
* `Matrix.isTotallyPos_iff_forall_initialMinor_pos`: a square matrix is totally positive if and
  only if its initial minors are positive.
* `Matrix.det_submatrix_nonneg_of_initialRowsCols`: all minors of a rectangular matrix are
  nonnegative if its minors on the first `m` rows and on the first `m` columns are nonnegative and
  its leading principal minors are positive.
* `Matrix.isTotallyNonneg_of_initialRowsCols`: the same test for total nonnegativity of a square
  matrix.
* `Matrix.isTotallyNonneg_and_det_ne_zero_iff`: the test characterizes the totally nonnegative
  matrices with nonzero determinant.

## Implementation notes

The first test follows from Fekete's criterion. The Desnanot–Jacobi identity for the block on rows
`i, …, i + m + 1` and columns `j, …, j + m + 1` expresses the solid minor of order `m + 1` at
`(i + 1, j + 1)` through solid minors that are positive by induction.

For the second test let `P t` be the lower triangular matrix `(C(i, j) t ^ (i - j))`. By
Cauchy–Binet the initial minors of `P t * A * (P t)ᵀ` are positive for `t > 0`, so by the first test
all its minors are positive, and they tend to those of `A` as `t → 0`. The limit is taken in the
order topology of the field, so no topology appears in the statements.

A matrix is determined by its initial minors because the initial minor ending at an entry is, as a
function of this entry, affine with slope the initial minor of the previous order.

## References

* M. Gasca and J. M. Peña, *Total positivity and Neville elimination*, Linear Algebra Appl. **165**
  (1992), 25–44, Theorem 4.1.
* C. W. Cryer, *Some properties of totally positive matrices*, Linear Algebra Appl. **15** (1976),
  1–25.
* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  **22** (2000), 23–33, Lemma 7 and Theorems 9 and 29.
-/

public section

open Filter Topology

namespace Matrix

variable {p q : ℕ}

section Rigidity

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- **A matrix is determined by its initial minors** if these do not vanish: two rectangular
matrices with the same initial minors, all of them nonzero, are equal. -/
theorem eq_of_forall_initialMinor_eq {A B : Matrix (Fin p) (Fin q) R}
    (h : ∀ ⦃m : ℕ⦄ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ p) (hj : j₀ + m ≤ q), i₀ = 0 ∨ j₀ = 0 →
      (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det =
      (B.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det)
    (h0 : ∀ ⦃m : ℕ⦄ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ p) (hj : j₀ + m ≤ q), i₀ = 0 ∨ j₀ = 0 →
      (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det ≠ 0) : A = B := by
  -- By induction on `k + l`, the entries at `(k, l)` agree: that entry is the last one of the
  -- initial minor ending at `(k, l)`, whose other entries agree by induction.
  have key (N k l : ℕ) (hN : k + l = N) (hk : k < p) (hl : l < q) :
      A ⟨k, hk⟩ ⟨l, hl⟩ = B ⟨k, hk⟩ ⟨l, hl⟩ := by
    induction N using Nat.strong_induction_on generalizing k l with
    | _ N ih =>
      obtain ⟨m, i₀, j₀, rfl, rfl, hij⟩ : ∃ m i₀ j₀, k = i₀ + m ∧ l = j₀ + m ∧
          (i₀ = 0 ∨ j₀ = 0) := ⟨min k l, k - min k l, l - min k l, by omega, by omega, by omega⟩
      have hi₀ : i₀ + (m + 1) ≤ p := by omega
      have hj₀ : j₀ + (m + 1) ≤ q := by omega
      -- The submatrix of the initial minor of order `m + 1` whose last entry is `(i₀ + m, j₀ + m)`.
      let S (C : Matrix (Fin p) (Fin q) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
        C.submatrix (fun r ↦ Fin.castLE hi₀ (Fin.natAdd i₀ r))
          (fun r ↦ Fin.castLE hj₀ (Fin.natAdd j₀ r))
      have hS (C : Matrix (Fin p) (Fin q) R) (i j : Fin (m + 1)) :
          S C i j = C ⟨i₀ + i, by omega⟩ ⟨j₀ + j, by omega⟩ :=
        (submatrix_apply ..).trans (congrArg₂ C (Fin.ext (by simp)) (Fin.ext (by simp)))
      have hlast (C : Matrix (Fin p) (Fin q) R) :
          S C (Fin.last m) (Fin.last m) = C ⟨i₀ + m, hk⟩ ⟨j₀ + m, hl⟩ := by
        simp only [hS, Fin.val_last]
      have hinit : (S A).submatrix Fin.castSucc Fin.castSucc =
          A.submatrix (fun r ↦ Fin.castLE (by omega) (Fin.natAdd i₀ r))
            (fun r ↦ Fin.castLE (by omega) (Fin.natAdd j₀ r)) := by
        ext i j
        rw [submatrix_apply, submatrix_apply, hS]
        exact congrArg₂ A (Fin.ext (by simp)) (Fin.ext (by simp))
      -- The cofactor of the last entry is the initial minor of order `m`.
      have hcof : (S A).adjugate (Fin.last m) (Fin.last m) ∈ nonZeroDivisors R := by
        rw [adjugate_last_last_eq_det_submatrix_castSucc, hinit]
        exact mem_nonZeroDivisors_of_ne_zero (h0 i₀ j₀ (by omega) (by omega) hij)
      rw [← hlast A, ← hlast B]
      refine apply_eq_of_det_eq (fun i j hne ↦ ?_) (h i₀ j₀ hi₀ hj₀ hij) hcof
      have hne' : (i : ℕ) ≠ m ∨ (j : ℕ) ≠ m := by
        simpa [Fin.ext_iff, imp_iff_not_or] using hne
      rw [hS, hS]
      exact ih (i₀ + i + (j₀ + j)) (by omega) _ _ rfl _ _
  ext i j
  exact key _ i j rfl i.isLt j.isLt

end Rigidity

section Positive

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- If the initial minors of a matrix are positive, then so are its solid minors. -/
private theorem det_solid_pos_of_forall_initialMinor_pos {A : Matrix (Fin p) (Fin q) R}
    (h : ∀ ⦃m : ℕ⦄ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ p) (hj : j₀ + m ≤ q), i₀ = 0 ∨ j₀ = 0 →
      0 < (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det)
    {m : ℕ} (i₀ j₀ : ℕ) (hi : i₀ + m ≤ p) (hj : j₀ + m ≤ q) :
    0 < (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
      (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det := by
  induction i₀ generalizing j₀ m with
  | zero => exact h 0 j₀ hi hj (.inl rfl)
  | succ i ihi =>
    induction j₀ generalizing m with
    | zero => exact h (i + 1) 0 hi hj (.inr rfl)
    | succ j ihj =>
      induction m with
      | zero => simp
      | succ m ihm =>
        have hmul := mul_pos (ihi (m := m + 2) j (by omega) (by omega))
          (ihm (by omega) (by omega))
        rw [det_submatrix_castLE_natAdd_mul_det_eq_sub A (by omega) (by omega), sub_pos] at hmul
        exact pos_of_mul_pos_left
          ((mul_pos (ihj (by omega) (by omega)) (ihi (j + 1) (by omega) (by omega))).trans hmul)
          (ihi j (by omega) (by omega)).le

/-- **The initial-minor test of Gasca and Peña**, for rectangular matrices: every minor of a matrix
over a linearly ordered commutative ring is positive if and only if every *initial* minor is, that
is, every minor on consecutive rows `i₀, …, i₀ + m - 1` and consecutive columns
`j₀, …, j₀ + m - 1` with `i₀ = 0` or `j₀ = 0`. -/
theorem forall_minor_pos_iff_forall_initialMinor_pos (A : Matrix (Fin p) (Fin q) R) :
    (∀ ⦃m : ℕ⦄ ⦃rows : Fin m → Fin p⦄ ⦃cols : Fin m → Fin q⦄, StrictMono rows → StrictMono cols →
      0 < (A.submatrix rows cols).det) ↔
    ∀ ⦃m : ℕ⦄ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ p) (hj : j₀ + m ≤ q), i₀ = 0 ∨ j₀ = 0 →
      0 < (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det :=
  ⟨fun h _ i₀ j₀ hi hj _ ↦ h ((Fin.strictMono_castLE hi).comp (Fin.strictMono_natAdd i₀))
      ((Fin.strictMono_castLE hj).comp (Fin.strictMono_natAdd j₀)),
    fun h m _ _ hrows hcols ↦ (forall_minor_pos_iff_forall_solidMinor_pos A m).2
      (fun _ _ ↦ det_solid_pos_of_forall_initialMinor_pos h) le_rfl hrows hcols⟩

/-- **The initial-minor test of Gasca and Peña**: a square matrix is totally positive if and only
if its initial minors are positive, that is, its minors on consecutive rows and consecutive
columns that contain the first row or the first column. -/
theorem isTotallyPos_iff_forall_initialMinor_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.IsTotallyPos ↔
    ∀ ⦃m : ℕ⦄ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ n) (hj : j₀ + m ≤ n), i₀ = 0 ∨ j₀ = 0 →
      0 < (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det :=
  isTotallyPos_iff.trans (forall_minor_pos_iff_forall_initialMinor_pos A)

end Positive

section Nonnegative

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The lower triangular matrix `(C(i, j) t ^ (i - j))`. -/
private def scaledPascal (n : ℕ) (t : K) : Matrix (Fin n) (Fin n) K :=
  of fun i j ↦ ((i : ℕ).choose j : K) * t ^ ((i : ℕ) - j)

private theorem isLowerTriangular_scaledPascal (n : ℕ) (t : K) :
    (scaledPascal n t).IsLowerTriangular := fun i j hij ↦ by
  have hij : (i : ℕ) < j := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)
  simp [scaledPascal, Nat.choose_eq_zero_of_lt hij]

private theorem scaledPascal_zero (n : ℕ) : scaledPascal n (0 : K) = 1 := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [scaledPascal, Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h), h.ne]
  · simp [scaledPascal]
  · simp [scaledPascal, h.ne', zero_pow (Nat.sub_ne_zero_of_lt (Fin.lt_def.mp h))]

/-- The minors of `scaledPascal n t` are positive multiples of those of the Pascal matrix. -/
private theorem det_submatrix_scaledPascal {n m : ℕ} {t : K} (ht : 0 < t)
    (rows cols : Fin m → Fin n) :
    ∃ c : K, 0 < c ∧ ((scaledPascal n t).submatrix rows cols).det =
      c * ((of fun i j ↦ ((rows i : ℕ).choose (cols j) : ℤ)).det : ℤ) := by
  have h : (scaledPascal n t).submatrix rows cols =
      diagonal (fun i ↦ t ^ (rows i : ℕ)) *
        (of fun i j ↦ ((rows i : ℕ).choose (cols j) : ℤ)).map (Int.cast : ℤ → K) *
        diagonal (fun j ↦ (t ^ (cols j : ℕ))⁻¹) := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    simp only [scaledPascal, submatrix_apply, of_apply, map_apply, Int.cast_natCast]
    rcases le_or_gt (cols j : ℕ) (rows i) with hle | hlt
    · rw [pow_sub₀ t ht.ne' hle]
      ring
    · simp [Nat.choose_eq_zero_of_lt hlt]
  refine ⟨(∏ i, t ^ (rows i : ℕ)) * ∏ j, (t ^ (cols j : ℕ))⁻¹,
    mul_pos (Finset.prod_pos fun _ _ ↦ pow_pos ht _)
      (Finset.prod_pos fun _ _ ↦ inv_pos.2 (pow_pos ht _)), ?_⟩
  rw [h, det_mul, det_mul, det_diagonal, det_diagonal, Int.cast_det]
  ring

private theorem det_submatrix_scaledPascal_nonneg {n m : ℕ} {t : K} (ht : 0 < t)
    {rows cols : Fin m → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 ≤ ((scaledPascal n t).submatrix rows cols).det := by
  obtain ⟨c, hc, h⟩ := det_submatrix_scaledPascal ht rows cols
  rw [h]
  exact mul_nonneg hc.le (Int.cast_nonneg (TauCeti.isTotallyNonneg_choose
    (Fin.val_strictMono.comp hrows) (Fin.val_strictMono.comp hcols)))

/-- The minors of `scaledPascal n t` on its first columns are positive. -/
private theorem det_submatrix_scaledPascal_castLE_pos {n m : ℕ} {t : K} (ht : 0 < t)
    {rows : Fin m → Fin n} (hrows : StrictMono rows) (hm : m ≤ n) :
    0 < ((scaledPascal n t).submatrix rows (Fin.castLE hm)).det := by
  obtain ⟨c, hc, h⟩ := det_submatrix_scaledPascal ht rows (Fin.castLE hm)
  rw [h]
  exact mul_pos hc (Int.cast_pos.2 ((TauCeti.det_choose_pos_iff
    (Fin.val_strictMono.comp hrows) (Fin.val_strictMono.comp (Fin.strictMono_castLE hm))).2
    fun i ↦ hrows.val_le_val_apply i))

/-- If the minors of `A` on its first `m` rows are nonnegative and the leading one is positive,
then the minors of `P * A * Qᵀ` on its first `m` rows are positive, for scaled Pascal matrices
`P` and `Q`. -/
private theorem det_submatrix_scaledPascal_mul_mul_pos {A : Matrix (Fin p) (Fin q) K} {m : ℕ}
    (hp : m ≤ p) (hq : m ≤ q)
    (hrow : ∀ ⦃cols : Fin m → Fin q⦄, StrictMono cols →
      0 ≤ (A.submatrix (Fin.castLE hp) cols).det)
    (hlead : 0 < (A.submatrix (Fin.castLE hp) (Fin.castLE hq)).det) {t : K} (ht : 0 < t)
    {cols : Fin m → Fin q} (hcols : StrictMono cols) :
    0 < ((scaledPascal p t * A * (scaledPascal q t)ᵀ).submatrix (Fin.castLE hp) cols).det := by
  rw [Matrix.mul_assoc, (isLowerTriangular_scaledPascal p t).submatrix_mul _
    (Fin.castLE_injective hp) (Fin.isLowerSet_range_castLE hp), det_mul]
  refine mul_pos (det_submatrix_scaledPascal_castLE_pos ht (Fin.strictMono_castLE hp) hp) ?_
  refine det_submatrix_mul_pos hrow (fun mid hmid ↦ ?_) (Fin.strictMono_castLE hq) hlead ?_
  · rw [← transpose_submatrix, det_transpose]
    exact det_submatrix_scaledPascal_nonneg ht hcols hmid
  · rw [← transpose_submatrix, det_transpose]
    exact det_submatrix_scaledPascal_castLE_pos ht hcols hq

/-- **The test of Gasca and Peña for nonnegative minors**, for rectangular matrices: if every minor
on the first `m` rows and every minor on the first `m` columns is nonnegative, for all `m`, and
every leading principal minor is positive, then every minor is nonnegative. -/
theorem det_submatrix_nonneg_of_initialRowsCols {A : Matrix (Fin p) (Fin q) K}
    (hrow : ∀ ⦃m : ℕ⦄ (hm : m ≤ p) ⦃cols : Fin m → Fin q⦄, StrictMono cols →
      0 ≤ (A.submatrix (Fin.castLE hm) cols).det)
    (hcol : ∀ ⦃m : ℕ⦄ (hm : m ≤ q) ⦃rows : Fin m → Fin p⦄, StrictMono rows →
      0 ≤ (A.submatrix rows (Fin.castLE hm)).det)
    (hlead : ∀ ⦃m : ℕ⦄ (hp : m ≤ p) (hq : m ≤ q),
      0 < (A.submatrix (Fin.castLE hp) (Fin.castLE hq)).det)
    {k : ℕ} {rows : Fin k → Fin p} {cols : Fin k → Fin q} (hrows : StrictMono rows)
    (hcols : StrictMono cols) : 0 ≤ (A.submatrix rows cols).det := by
  let B : K → Matrix (Fin p) (Fin q) K := fun t ↦ scaledPascal p t * A * (scaledPascal q t)ᵀ
  have hB {t : K} (ht : 0 < t) : 0 < ((B t).submatrix rows cols).det := by
    refine (forall_minor_pos_iff_forall_initialMinor_pos (B t)).2 (fun m i₀ j₀ hi hj h₀ ↦ ?_)
      hrows hcols
    have hi' : StrictMono fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r) :=
      (Fin.strictMono_castLE hi).comp (Fin.strictMono_natAdd i₀)
    have hj' : StrictMono fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r) :=
      (Fin.strictMono_castLE hj).comp (Fin.strictMono_natAdd j₀)
    have hp : m ≤ p := by omega
    have hq : m ≤ q := by omega
    rcases h₀ with rfl | rfl
    · convert det_submatrix_scaledPascal_mul_mul_pos hp hq (hrow hp) (hlead hp hq) ht hj' using 3
      ext r
      simp
    · have h := det_submatrix_scaledPascal_mul_mul_pos (A := Aᵀ) hq hp
        (fun r hr ↦ by simpa [← transpose_submatrix] using hcol hq hr)
        (by simpa [← transpose_submatrix] using hlead hp hq) ht hi'
      rw [← det_transpose, transpose_submatrix]
      convert h using 3
      · simp [B, transpose_mul, Matrix.mul_assoc]
      · ext r
        simp
  let : TopologicalSpace K := Preorder.topology K
  have : OrderTopology K := ⟨rfl⟩
  have hP (n : ℕ) : Continuous (scaledPascal n : K → Matrix (Fin n) (Fin n) K) :=
    continuous_matrix fun i j ↦ continuous_const.mul (continuous_pow _)
  have hcont : Continuous fun t ↦ ((B t).submatrix rows cols).det :=
    ((((hP p).matrix_mul continuous_const).matrix_mul
      (hP q).matrix_transpose).matrix_submatrix _ _).matrix_det
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : B 0 = A := by simp [B, scaledPascal_zero]
  rw [h0] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht ↦ (hB ht).le)

/-- **The test of Gasca and Peña for total nonnegativity**: if every minor on the first `m` rows
and every minor on the first `m` columns is nonnegative, for all `m`, and every leading principal
minor is positive, then the matrix is totally nonnegative. Positivity of the leading principal
minors cannot be weakened to nonnegativity: the matrix `!![0, 0, 1; 0, 0, 0; 1, 0, 0]` satisfies
the other hypotheses, and its minor on the first and last rows and columns is `-1`. -/
theorem isTotallyNonneg_of_initialRowsCols {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hrow : ∀ ⦃m : ℕ⦄ (hm : m ≤ n) ⦃cols : Fin m → Fin n⦄, StrictMono cols →
      0 ≤ (A.submatrix (Fin.castLE hm) cols).det)
    (hcol : ∀ ⦃m : ℕ⦄ (hm : m ≤ n) ⦃rows : Fin m → Fin n⦄, StrictMono rows →
      0 ≤ (A.submatrix rows (Fin.castLE hm)).det)
    (hlead : ∀ ⦃m : ℕ⦄ (hm : m ≤ n), 0 < (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det) :
    A.IsTotallyNonneg :=
  fun _ _ _ hrows hcols ↦
    det_submatrix_nonneg_of_initialRowsCols hrow hcol (fun _ hm _ ↦ hlead hm) hrows hcols

/-- A square matrix is totally nonnegative with nonzero determinant if and only if its minors on
the first `m` rows and on the first `m` columns are nonnegative, for all `m`, and its leading
principal minors are positive. -/
theorem isTotallyNonneg_and_det_ne_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) K} :
    A.IsTotallyNonneg ∧ A.det ≠ 0 ↔
      (∀ ⦃m : ℕ⦄ (hm : m ≤ n) ⦃cols : Fin m → Fin n⦄, StrictMono cols →
        0 ≤ (A.submatrix (Fin.castLE hm) cols).det) ∧
      (∀ ⦃m : ℕ⦄ (hm : m ≤ n) ⦃rows : Fin m → Fin n⦄, StrictMono rows →
        0 ≤ (A.submatrix rows (Fin.castLE hm)).det) ∧
      ∀ ⦃m : ℕ⦄ (hm : m ≤ n), 0 < (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
  refine ⟨fun ⟨hA, hdet⟩ ↦ ⟨fun _ hm _ hcols ↦ hA (Fin.strictMono_castLE hm) hcols,
    fun _ hm _ hrows ↦ hA hrows (Fin.strictMono_castLE hm), fun m hm ↦ ?_⟩,
    fun ⟨hrow, hcol, hlead⟩ ↦ ⟨isTotallyNonneg_of_initialRowsCols hrow hcol hlead, ?_⟩⟩
  · simpa [leadingBlock_eq_submatrix] using leadingMinor_pos_of_isTotallyNonneg hA hdet hm
  · simpa using (hlead le_rfl).ne'

end Nonnegative

end Matrix
