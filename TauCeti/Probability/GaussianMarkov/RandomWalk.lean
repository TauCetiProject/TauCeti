/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.LinearAlgebra.Matrix.PseudoDet
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.PseudoDet

/-!
# The first-order random walk

The first-order random walk on `n + 1` sites is the improper Gaussian Markov random field whose
increments `x_{r+1} - x_r` are independent centred Gaussian variables of precision `κ`. Its
precision matrix is `κ DᵀD`, with `D` the first-difference matrix, so its quadratic form is
`κ ∑ᵣ (x_{r+1} - x_r)²`.

The matrix `DᵀD` is the Laplacian of the path on `n + 1` vertices
(`TauCeti.transpose_mul_self_rw1Difference`). So the eigenvalues of the precision are
`κ (2 - 2 cos (πk / (n + 1)))` for `k = 0, …, n`, with the cosine vectors
`j ↦ cos (πk (j + 1/2) / (n + 1))` as eigenvectors. Only `k = 0` gives the eigenvalue `0`, hence the
rank is `n`, and the product of the other eigenvalues is `κⁿ (n + 1)`.

## Main definitions

* `TauCeti.rw1Difference n`: the `n × (n + 1)` matrix `D` with `(D x)ᵣ = x_{r+1} - x_r`.
* `TauCeti.rw1Precision n κ`: the precision matrix `κ DᵀD`.

## Main results

* `TauCeti.transpose_mul_self_rw1Difference`: `DᵀD` is the Laplacian of the path.
* `TauCeti.dotProduct_rw1Precision_mulVec`: the quadratic form `κ ∑ᵣ (x_{r+1} - x_r)²`.
* `TauCeti.posSemidef_rw1Precision`, `TauCeti.rw1Precision_mulVec_const`,
  `TauCeti.rank_rw1Precision`: for `κ > 0` the precision is positive semidefinite, annihilates
  the constants and has rank `n`.
* `TauCeti.rw1Precision_mulVec_cos`: the cosine vectors are eigenvectors.
* `TauCeti.pseudoDet_rw1Precision`: the generalized determinant is `κⁿ (n + 1)`.

## References

* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, (3.20)–(3.23), pp. 95–96.
-/

public section

noncomputable section

open Finset Matrix Real SimpleGraph

namespace TauCeti

/-! ### The difference matrix -/

/-- The **first-difference matrix** `D`, with `n` rows and `n + 1` columns: `(D x)ᵣ = x_{r+1} - x_r`
(`TauCeti.rw1Difference_mulVec_apply`). -/
def rw1Difference (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  fun r c ↦ if (c : ℕ) = r + 1 then 1 else if (c : ℕ) = r then -1 else 0

/-- The entries of the first-difference matrix. -/
theorem rw1Difference_apply {n : ℕ} (r : Fin n) (c : Fin (n + 1)) :
    rw1Difference n r c = if (c : ℕ) = r + 1 then 1 else if (c : ℕ) = r then -1 else 0 :=
  (rfl)

/-- The matrix `D` takes the first differences of a vector. -/
@[simp]
theorem rw1Difference_mulVec_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (r : Fin n) :
    (rw1Difference n *ᵥ x) r = x r.succ - x r.castSucc := by
  have h (c : Fin (n + 1)) : rw1Difference n r c * x c =
      (if c = r.succ then x c else 0) - if c = r.castSucc then x c else 0 := by
    rw [rw1Difference_apply]
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | omega | simp
  simp [mulVec, dotProduct, h]

/-- The transpose of the first-difference matrix takes `y` to `y_{j-1} - y_j`, the terms outside
the range of `y` being zero. -/
theorem transpose_rw1Difference_mulVec_apply {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 1)) :
    ((rw1Difference n)ᵀ *ᵥ y) j =
      (if h : 0 < (j : ℕ) then y ⟨j - 1, by omega⟩ else 0) -
        if h : (j : ℕ) < n then y ⟨j, h⟩ else 0 := by
  have h (r : Fin n) : (rw1Difference n)ᵀ j r * y r =
      (if (j : ℕ) = r + 1 then y r else 0) - if (j : ℕ) = r then y r else 0 := by
    rw [transpose_apply, rw1Difference_apply]
    split_ifs <;> first | omega | simp
  simp only [mulVec, dotProduct, h, sum_sub_distrib]
  congr 1
  · split_ifs with hj
    · rw [sum_eq_single ⟨j - 1, by omega⟩ (fun r _ hr ↦ ite_eq_right fun h ↦
        hr (Fin.ext (by simp; omega))) (by simp)]
      exact ite_eq_left (by simp; omega)
    · exact sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
  · split_ifs with hj
    · rw [sum_eq_single ⟨j, hj⟩ (fun r _ hr ↦ ite_eq_right fun h ↦ hr (Fin.ext h.symm)) (by simp)]
      simp
    · exact sum_eq_zero fun r _ ↦ ite_eq_right (by omega)

/-- **`DᵀD` is the Laplacian of the path**: the first-difference matrix is an oriented incidence
matrix of the path on `n + 1` vertices. -/
theorem transpose_mul_self_rw1Difference (n : ℕ) :
    (rw1Difference n)ᵀ * rw1Difference n = (pathGraph (n + 1)).lapMatrix ℝ := by
  refine ext_of_mulVec_single fun i ↦ ?_
  generalize (Pi.single i 1 : Fin (n + 1) → ℝ) = x
  ext j
  rw [← mulVec_mulVec, transpose_rw1Difference_mulVec_apply, lapMatrix_mulVec_apply,
    degree_pathGraph, sum_neighborFinset_pathGraph]
  obtain ⟨j, hj⟩ := j
  rcases j with - | j
  · by_cases h : 0 < n <;> simp [h]
  · by_cases h : j + 1 < n
    · simp [h]
      ring
    · simp [h]

/-! ### The precision matrix -/

/-- The precision matrix `κ DᵀD` of the **first-order random walk** on `n + 1` sites. -/
def rw1Precision (n : ℕ) (κ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  κ • ((rw1Difference n)ᵀ * rw1Difference n)

/-- Unfolding `rw1Precision`. -/
theorem rw1Precision_def (n : ℕ) (κ : ℝ) :
    rw1Precision n κ = κ • ((rw1Difference n)ᵀ * rw1Difference n) :=
  (rfl)

/-- The precision of the first-order random walk is `κ` times the Laplacian of the path. -/
theorem rw1Precision_eq_smul_lapMatrix_pathGraph (n : ℕ) (κ : ℝ) :
    rw1Precision n κ = κ • (pathGraph (n + 1)).lapMatrix ℝ := by
  rw [rw1Precision_def, transpose_mul_self_rw1Difference]

/-- **The quadratic form of the first-order random walk** is `κ ∑ᵣ (x_{r+1} - x_r)²`. -/
theorem dotProduct_rw1Precision_mulVec {n : ℕ} (κ : ℝ) (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ rw1Precision n κ *ᵥ x = κ * ∑ r : Fin n, (x r.succ - x r.castSucc) ^ 2 := by
  rw [rw1Precision_def, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, smul_eq_mul]
  simp [dotProduct, sq]

/-- The precision of the first-order random walk is positive semidefinite for `κ ≥ 0`. -/
theorem posSemidef_rw1Precision (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : (rw1Precision n κ).PosSemidef := by
  rw [rw1Precision_eq_smul_lapMatrix_pathGraph]
  exact (posSemidef_lapMatrix ℝ _).smul hκ

/-- The precision of the first-order random walk annihilates the constants, so the field is
invariant under the addition of a constant. -/
@[simp]
theorem rw1Precision_mulVec_const (n : ℕ) (κ c : ℝ) : rw1Precision n κ *ᵥ (fun _ ↦ c) = 0 := by
  have h : rw1Difference n *ᵥ (fun _ ↦ c) = 0 := by
    ext r
    simp
  rw [rw1Precision_def, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero]

/-- **The precision of the first-order random walk on `n + 1` sites has rank `n`.** -/
theorem rank_rw1Precision (n : ℕ) {κ : ℝ} (hκ : κ ≠ 0) : (rw1Precision n κ).rank = n := by
  have h := (pathGraph (n + 1)).rank_lapMatrix_add_card_connectedComponent
  have _ := (connected_pathGraph_add_one n).preconnected.subsingleton_connectedComponent
  have _ := (connected_pathGraph_add_one n).nonempty
  have hcard : Fintype.card (pathGraph (n + 1)).ConnectedComponent = 1 :=
    Fintype.card_eq_one_iff_nonempty_unique.2 ⟨Unique.mk' _⟩
  rw [hcard, Fintype.card_fin] at h
  rw [rw1Precision_eq_smul_lapMatrix_pathGraph,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hκ)]
  omega

/-- **The spectrum of the first-order random walk**: the cosine vector
`j ↦ cos (πk (j + 1/2) / (n + 1))` is an eigenvector of `κ DᵀD` with eigenvalue
`κ (2 - 2 cos (πk / (n + 1)))`, for every `k`. The eigenvalues for `k = 0, …, n` are all the
eigenvalues, by `SimpleGraph.lapSpectrum_pathGraph`. -/
theorem rw1Precision_mulVec_cos (n : ℕ) (κ : ℝ) (k : ℕ) :
    rw1Precision n κ *ᵥ (fun j : Fin (n + 1) ↦ cos (π * k * ((j : ℕ) + 1 / 2) / (n + 1))) =
      (κ * (2 - 2 * cos (π * k / (n + 1)))) •
        fun j : Fin (n + 1) ↦ cos (π * k * ((j : ℕ) + 1 / 2) / (n + 1)) := by
  have h : (fun j : Fin (n + 1) ↦ cos (π * k * ((j : ℕ) + 1 / 2) / (n + 1))) =
      pathCosVec (n + 1) k := by
    ext j
    rw [pathCosVec_apply]
    congr 1
    push_cast
    field_simp
  rw [h, rw1Precision_eq_smul_lapMatrix_pathGraph, smul_mulVec,
    lapMatrix_pathGraph_mulVec_pathCosVec, smul_smul]
  push_cast
  rfl

/-- **The generalized determinant of the first-order random walk** on `n + 1` sites is
`κⁿ (n + 1)`. -/
theorem pseudoDet_rw1Precision (n : ℕ) {κ : ℝ} (hκ : κ ≠ 0) :
    pseudoDet (rw1Precision n κ) = κ ^ n * (n + 1) := by
  have hr := rank_rw1Precision n (one_ne_zero (α := ℝ))
  rw [rw1Precision_eq_smul_lapMatrix_pathGraph, one_smul] at hr
  rw [rw1Precision_eq_smul_lapMatrix_pathGraph,
    ((pathGraph (n + 1)).isHermitian_lapMatrix ℝ).pseudoDet_smul hκ, hr,
    pseudoDet_lapMatrix_pathGraph n.succ_pos]
  push_cast
  rfl

end TauCeti
