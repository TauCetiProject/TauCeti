/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum
public import TauCeti.LinearAlgebra.Matrix.PseudoDet
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

/-!
# The first-order random walk

The **first-order random walk** on `n + 1` sites is the intrinsic Gaussian Markov random field whose
`n` increments `x_{r+1} - x_r` are independent centred Gaussians of precision `κ`. With the
difference matrix `D`, `(D x)_r = x_{r+1} - x_r`, its precision matrix is `κ Dᵀ D`.

The matrix `Dᵀ D` is the Laplacian of the path on `n + 1` vertices. So for `κ > 0` the precision
matrix is positive semidefinite, its kernel consists of the constants, and it has the `n + 1`
different eigenvalues `κ (2 - 2 cos (π k / (n + 1)))`, `k ≤ n`, with the eigenvectors
`j ↦ cos (π k (j + 1/2) / (n + 1))`. Its rank is `n` and its generalized determinant is
`κ ^ n (n + 1)`.

The rank and the generalized determinant come from the other product: `D Dᵀ` is the Cartan matrix of
type `A_n`, tridiagonal with entries `2` and `-1`, whose determinant is `n + 1`
(`CartanMatrix.A_det`). The products `Dᵀ D` and `D Dᵀ` have the same rank and the same generalized
determinant (`Matrix.pseudoDet_mul_comm`).

## Main definitions

* `TauCeti.rw1Difference`: the first-difference matrix `D`.
* `TauCeti.rw1Precision`: the precision matrix `κ Dᵀ D`.

## Main results

* `TauCeti.rw1Precision_spectrum`: positive semidefiniteness, kernel, rank, eigenvectors and
  generalized determinant of the precision matrix.
* `TauCeti.rw1Precision_eq_smul_lapMatrix`: the precision matrix is `κ` times the Laplacian of the
  path.
* `TauCeti.spectrum_rw1Precision`: the eigenvalues, for every real `κ`.
* `TauCeti.rw1Precision_mulVec_pathCosVec`, `TauCeti.rank_rw1Precision`,
  `TauCeti.pseudoDet_rw1Precision`: the parts of the first theorem that do not need `0 < κ`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Section 3.3.1, (3.20)–(3.23), pp. 95–96, for the precision matrix, its rank and
  its eigenvalues.
-/

public section

noncomputable section

open Finset Matrix Real

namespace TauCeti

/-- The first-difference matrix `D` of size `n × (n + 1)`, `(D x)_r = x_{r+1} - x_r`. -/
def rw1Difference (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun r c ↦ if (c : ℕ) = r + 1 then 1 else if (c : ℕ) = r then -1 else 0

/-- The precision `κ Dᵀ D` of the first-order random walk on `n + 1` sites. -/
def rw1Precision (n : ℕ) (κ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  κ • ((rw1Difference n)ᵀ * rw1Difference n)

variable {n : ℕ}

theorem rw1Difference_apply (r : Fin n) (c : Fin (n + 1)) :
    rw1Difference n r c = if (c : ℕ) = r + 1 then 1 else if (c : ℕ) = r then -1 else 0 :=
  (rfl)

theorem rw1Precision_def (n : ℕ) (κ : ℝ) :
    rw1Precision n κ = κ • ((rw1Difference n)ᵀ * rw1Difference n) :=
  (rfl)

private theorem rw1Difference_eq (r : Fin n) (c : Fin (n + 1)) :
    rw1Difference n r c = (if c = r.succ then 1 else 0) - if c = r.castSucc then 1 else 0 := by
  simp only [rw1Difference_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | norm_num

/-- The matrix `D` takes first differences: `(D x)_r = x_{r+1} - x_r`. -/
@[simp]
theorem rw1Difference_mulVec (x : Fin (n + 1) → ℝ) (r : Fin n) :
    (rw1Difference n *ᵥ x) r = x r.succ - x r.castSucc := by
  simp [mulVec, dotProduct, rw1Difference_eq, sub_mul, sum_sub_distrib]

/-- The matrix `Dᵀ D` is the Laplacian of the path on `n + 1` vertices. -/
theorem rw1Difference_transpose_mul (n : ℕ) :
    (rw1Difference n)ᵀ * rw1Difference n = (SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ := by
  refine mulVec_injective (funext fun x ↦ funext fun j ↦ ?_)
  -- The two sums over the edges have only the term of the edge below `j` and of the edge above it.
  have h1 : ∑ r : Fin n, (if j = r.succ then x r.succ - x r.castSucc else 0) =
      if h : 0 < (j : ℕ) then x j - x ⟨j - 1, by omega⟩ else 0 := by
    cases j using Fin.cases with
    | zero => simp [(Fin.succ_ne_zero _).symm]
    | succ i => simp [Fin.castSucc, Fin.castAdd, Fin.castLE]
  have h2 : ∑ r : Fin n, (if j = r.castSucc then x r.succ - x r.castSucc else 0) =
      if h : (j : ℕ) + 1 < n + 1 then x ⟨j + 1, h⟩ - x j else 0 := by
    cases j using Fin.lastCases with
    | last => simp [(Fin.castSucc_ne_last _).symm]
    | cast i => simp [Fin.succ]
  have h3 : ((rw1Difference n)ᵀ *ᵥ (rw1Difference n *ᵥ x)) j =
      ∑ r : Fin n, (if j = r.succ then x r.succ - x r.castSucc else 0) -
        ∑ r : Fin n, (if j = r.castSucc then x r.succ - x r.castSucc else 0) := by
    rw [mulVec, dotProduct, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [rw1Difference_mulVec, transpose_apply, rw1Difference_eq]
    split_ifs <;> ring
  rw [← mulVec_mulVec, h3, h1, h2, SimpleGraph.lapMatrix_mulVec_apply,
    SimpleGraph.degree_pathGraph, SimpleGraph.sum_neighborFinset_pathGraph]
  split_ifs <;> push_cast <;> ring

/-- **The precision matrix of the first-order random walk is `κ` times the Laplacian of the
path.** -/
theorem rw1Precision_eq_smul_lapMatrix (n : ℕ) (κ : ℝ) :
    rw1Precision n κ = κ • (SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ := by
  rw [rw1Precision_def, rw1Difference_transpose_mul]

/-- The matrix `D Dᵀ` is the Cartan matrix of type `A_n`: tridiagonal with diagonal entries `2` and
off-diagonal entries `-1`. -/
theorem rw1Difference_mul_transpose (n : ℕ) :
    rw1Difference n * (rw1Difference n)ᵀ = (CartanMatrix.A n).map ((↑) : ℤ → ℝ) := by
  ext r s
  rw [mul_apply_eq_vecMul, vecMul_transpose, rw1Difference_mulVec, rw1Difference_apply,
    rw1Difference_apply, map_apply, CartanMatrix.A]
  simp only [of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | omega | norm_num

private theorem det_rw1Difference_mul_transpose (n : ℕ) :
    (rw1Difference n * (rw1Difference n)ᵀ).det = n + 1 := by
  rw [rw1Difference_mul_transpose]
  have h := (Int.castRingHom ℝ).map_det (CartanMatrix.A n)
  rw [CartanMatrix.A_det] at h
  simpa using h.symm

/-- The precision matrix annihilates the constant vectors. -/
@[simp]
theorem rw1Precision_mulVec_const (n : ℕ) (κ a : ℝ) : rw1Precision n κ *ᵥ (fun _ ↦ a) = 0 := by
  rw [rw1Precision_eq_smul_lapMatrix, smul_mulVec,
    (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj _).2 fun _ _ _ ↦ rfl, smul_zero]

/-- For `κ ≠ 0` the kernel of the precision matrix consists of the constant vectors. -/
theorem rw1Precision_mulVec_eq_zero_iff {κ : ℝ} (hκ : κ ≠ 0) {x : Fin (n + 1) → ℝ} :
    rw1Precision n κ *ᵥ x = 0 ↔ ∀ i j, x i = x j := by
  rw [rw1Precision_eq_smul_lapMatrix, smul_mulVec, smul_eq_zero_iff_right hκ,
    SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
  exact forall₂_congr fun i j ↦ forall_prop_of_true (SimpleGraph.preconnected_pathGraph _ i j)

/-- For `κ ≥ 0` the precision matrix is positive semidefinite. -/
theorem posSemidef_rw1Precision (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : (rw1Precision n κ).PosSemidef := by
  rw [rw1Precision_eq_smul_lapMatrix]
  exact (SimpleGraph.posSemidef_lapMatrix ℝ _).smul hκ

/-- For `κ ≠ 0` the precision matrix of the first-order random walk on `n + 1` sites has rank
`n`. -/
theorem rank_rw1Precision (n : ℕ) {κ : ℝ} (hκ : κ ≠ 0) : (rw1Precision n κ).rank = n := by
  have hdet : (rw1Difference n * (rw1Difference n)ᵀ).det ≠ 0 := by
    rw [det_rw1Difference_mul_transpose]
    positivity
  rw [rw1Precision_def, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hκ),
    rank_transpose_mul_self, ← rank_self_mul_transpose, rank_of_det_ne_zero hdet, Fintype.card_fin]

/-- For `κ ≠ 0` the generalized determinant of the precision matrix is `κ ^ n (n + 1)`. -/
theorem pseudoDet_rw1Precision (n : ℕ) {κ : ℝ} (hκ : κ ≠ 0) :
    pseudoDet (rw1Precision n κ) = κ ^ n * (n + 1) := by
  have hdet : (rw1Difference n * κ • (rw1Difference n)ᵀ).det = κ ^ n * (n + 1) := by
    rw [Matrix.mul_smul, det_smul, Fintype.card_fin, det_rw1Difference_mul_transpose]
  rw [rw1Precision_def, ← Matrix.smul_mul, pseudoDet_mul_comm, pseudoDet_eq_det, hdet]
  rw [hdet]
  positivity

/-- **The eigenvectors of the first-order random walk**: for every `k` the cosine vector of the path
satisfies the eigenvalue equation of the precision matrix for `κ (2 - 2 cos (π k / (n + 1)))`. For
`k ≤ n` it is not zero (`TauCeti.pathCosVec_ne_zero`). -/
theorem rw1Precision_mulVec_pathCosVec (n : ℕ) (κ : ℝ) (k : ℕ) :
    rw1Precision n κ *ᵥ pathCosVec (n + 1) k =
      (κ * (2 - 2 * cos (π * k / (n + 1)))) • pathCosVec (n + 1) k := by
  rw [rw1Precision_eq_smul_lapMatrix, smul_mulVec,
    SimpleGraph.lapMatrix_pathGraph_mulVec_pathCosVec, smul_smul, Nat.cast_succ]

/-- **The eigenvalues of the first-order random walk** are the numbers
`κ (2 - 2 cos (π k / (n + 1)))` with `k ≤ n`. For `κ ≠ 0` they are different, see
`SimpleGraph.strictMonoOn_two_sub_two_mul_cos`. -/
theorem spectrum_rw1Precision (n : ℕ) (κ : ℝ) :
    spectrum ℝ (rw1Precision n κ) =
      (fun k : ℕ ↦ κ * (2 - 2 * cos (π * k / (n + 1)))) '' Set.Iic n := by
  have h : spectrum ℝ ((SimpleGraph.pathGraph (n + 1)).lapMatrix ℝ) =
      (fun k : ℕ ↦ 2 - 2 * cos (π * k / (n + 1))) '' Set.Iic n := by
    ext μ
    rw [← SimpleGraph.mem_lapSpectrum_iff, SimpleGraph.lapSpectrum_pathGraph, Multiset.mem_map]
    simp only [Multiset.mem_range, Nat.lt_succ_iff, Nat.cast_succ, Set.mem_image, Set.mem_Iic]
  rw [rw1Precision_eq_smul_lapMatrix, spectrum.smul_eq_smul _ _ (h ▸ ⟨_, 0, n.zero_le, rfl⟩), h,
    ← Set.image_smul, Set.image_image]
  simp only [smul_eq_mul]

/-- **The spectrum of the first-order random walk.** For `κ > 0` the precision `κ Dᵀ D` on `n + 1`
sites is positive semidefinite, its kernel consists of the constants, and it has rank `n`. For
`k ≤ n` the vector `j ↦ cos (π k (j + 1/2) / (n + 1))` is an eigenvector for the eigenvalue
`κ (2 - 2 cos (π k / (n + 1)))`. The generalized determinant is `κ ^ n (n + 1)`. -/
theorem rw1Precision_spectrum (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (rw1Precision n κ).PosSemidef ∧
      (∀ x : Fin (n + 1) → ℝ, rw1Precision n κ *ᵥ x = 0 ↔ ∀ i j, x i = x j) ∧
      (rw1Precision n κ).rank = n ∧
      (∀ k ≤ n, (fun j : Fin (n + 1) ↦ cos (π * k * (j + 1 / 2) / (n + 1))) ≠ 0 ∧
        rw1Precision n κ *ᵥ (fun j ↦ cos (π * k * (j + 1 / 2) / (n + 1))) =
          (κ * (2 - 2 * cos (π * k / (n + 1)))) •
            fun j : Fin (n + 1) ↦ cos (π * k * (j + 1 / 2) / (n + 1))) ∧
      pseudoDet (rw1Precision n κ) = κ ^ n * (n + 1) := by
  refine ⟨posSemidef_rw1Precision n hκ.le, fun _ ↦ rw1Precision_mulVec_eq_zero_iff hκ.ne',
    rank_rw1Precision n hκ.ne', fun k hk ↦ ?_, pseudoDet_rw1Precision n hκ.ne'⟩
  have h : (fun j : Fin (n + 1) ↦ cos (π * k * (j + 1 / 2) / (n + 1))) = pathCosVec (n + 1) k := by
    funext j
    rw [pathCosVec_apply]
    congr 1
    push_cast
    field_simp
  rw [h]
  exact ⟨pathCosVec_ne_zero (Nat.lt_succ_of_le hk), rw1Precision_mulVec_pathCosVec n κ k⟩

end TauCeti
