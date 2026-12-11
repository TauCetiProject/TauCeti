/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree
import TauCeti.LinearAlgebra.Matrix.Charpoly.Derivative
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne

/-!
# Temperley's formula and the eigenvalue form of the matrix-tree theorem

Let `G` be a finite simple graph on `n` vertices with Laplacian `L` and `N` spanning trees. The
coefficient of `X` in the characteristic polynomial of `L` is `(-1)^(n-1)` times the sum of the
`n` principal minors of order `n - 1`, each equal to `N` by Kirchhoff's matrix-tree theorem; so
it is `(-1)^(n-1) n N`, over every commutative ring.

Two consequences follow.

* **Temperley's formula.** For `n ≥ 1` and every scalar `c`, `det (L + c J) = c n² N`, where `J`
  is the all-ones matrix; in particular `N = det (L + J / n²)` over `ℝ`. Since `L 𝟙 = 0`, adding
  the rank-one matrix `c J = 𝟙 (c 𝟙)ᵀ` replaces the factor `X` of the characteristic polynomial of
  `L` by `X - c n`, and the constant coefficient then gives the determinant.
* **The eigenvalue form.** For `n ≥ 1`, with the Laplacian eigenvalues `ν₁ ≥ ⋯ ≥ νₙ` (at indices
  `0, …, n - 1` of `SimpleGraph.lapEigenvalues`), `n N = ν₁ ⋯ ν_{n-1}`, the product of the
  `n - 1` largest ones (the empty product `1` for `n = 1`): the smallest eigenvalue `νₙ` is `0`,
  so the characteristic polynomial is `X ∏_{i=1}^{n-1} (X - νᵢ)`, whose coefficient of `X` is
  `(-1)^(n-1) ν₁ ⋯ ν_{n-1}`.

## Main results

* `SimpleGraph.coeff_charpoly_lapMatrix_one`: the coefficient of `X` in `χ_L` is
  `(-1)^(n-1) n N`.
* `SimpleGraph.det_lapMatrix_add_smul`: `det (L + c J) = c n² N` on a nonempty vertex type.
* `SimpleGraph.det_lapMatrix_add_smul_of_one`: Temperley's formula `N = det (L + J / n²)`.
* `SimpleGraph.charpoly_lapMatrix_eq_X_mul_prod`: `χ_L = X ∏_{i=1}^{n-1} (X - νᵢ)`.
* `SimpleGraph.card_mul_numSpanningTrees`: `n N = ν₁ ⋯ ν_{n-1}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 1.3.4, pp. 5–6.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993),
  Proposition 6.4, p. 39.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Corollary 7.2.3, pp. 190–191.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The coefficient of `X` in the characteristic polynomial of the Laplacian is `(-1)^(n-1) n N`,
for `n` vertices and `N` spanning trees, over every commutative ring: it is `(-1)^(n-1)` times
the sum of the `n` principal minors of order `n - 1`, each of them `N`. -/
theorem coeff_charpoly_lapMatrix_one (K : Type*) [CommRing K] :
    (G.lapMatrix K).charpoly.coeff 1 =
      (-1) ^ (Fintype.card V - 1) * (Fintype.card V * G.numSpanningTrees) := by
  -- Each principal characteristic polynomial of order `n - 1` has constant coefficient
  -- `(-1)^(n-1) N`, the signed principal minor.
  have hv (v : V) : ((G.lapMatrix K).submatrix (Subtype.val : {x // x ≠ v} → V)
      Subtype.val).charpoly.coeff 0 = (-1) ^ (Fintype.card V - 1) * G.numSpanningTrees := by
    have hcard : Fintype.card {x // x ≠ v} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hdet := det_eq_sign_charpoly_coeff ((G.lapMatrix K).submatrix
      (Subtype.val : {x // x ≠ v} → V) Subtype.val)
    rw [G.det_submatrix_lapMatrix_eq_numSpanningTrees K v, hcard] at hdet
    -- `(-1)^k (-1)^k = (-1)^(k + k) = 1`.
    rw [hdet, ← mul_assoc, ← pow_add, (Even.add_self _).neg_one_pow, one_mul]
  -- The coefficient of `X` is the constant coefficient of the derivative.
  have h := congrArg (fun p : K[X] ↦ p.coeff 0) (derivative_charpoly (G.lapMatrix K))
  simp only [coeff_derivative, zero_add, Nat.cast_zero, mul_one, finsetSum_coeff, hv, sum_const,
    card_univ, nsmul_eq_mul] at h
  rw [h]
  ring

/-- **Temperley's formula, general form.** On a nonempty vertex type with `n` elements, adding
`c` times the all-ones matrix to the Laplacian gives a matrix of determinant `c n² N`, over every
commutative ring, where `N` is the number of spanning trees. -/
theorem det_lapMatrix_add_smul (K : Type*) [CommRing K] [Nonempty V] (c : K) :
    (G.lapMatrix K + c • of (fun _ _ : V ↦ (1 : K))).det =
      c * Fintype.card V ^ 2 * G.numSpanningTrees := by
  have hJ : c • of (fun _ _ : V ↦ (1 : K)) = vecMulVec 1 (fun _ ↦ c) := by
    ext i j
    simp [vecMulVec_apply]
  have hu : G.lapMatrix K *ᵥ 1 = (0 : K) • 1 := by
    rw [lapMatrix_mulVec_one_eq_zero, zero_smul]
  have hc : (fun _ : V ↦ c) ⬝ᵥ (1 : V → K) = c * Fintype.card V := by
    simp [dotProduct, mul_comm]
  have h0 : (G.lapMatrix K).charpoly.coeff 0 = 0 := by
    have hdet := det_eq_sign_charpoly_coeff (G.lapMatrix K)
    rw [det_lapMatrix_eq_zero] at hdet
    exact neg_one_pow_mul_eq_zero_iff.mp hdet.symm
  -- `X χ_{L + cJ} = (X - c n) χ_L`; compare the coefficients of `X`.
  have h := congrArg (fun p : K[X] ↦ p.coeff 1)
    (charpoly_add_vecMulVec_of_mulVec_eq_smul hu (fun _ ↦ c))
  simp only [map_zero, sub_zero, zero_add, hc, coeff_X_mul, sub_mul, coeff_sub, coeff_C_mul,
    h0, coeff_charpoly_lapMatrix_one] at h
  rw [hJ, det_eq_sign_charpoly_coeff, h]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  -- `(-1)^m (-1)^m = (-1)^(m + m) = 1`.
  have hsq : (-1 : K) ^ m * (-1) ^ m = 1 := (pow_add _ m m).symm.trans (Even.add_self m).neg_one_pow
  rw [hm, Nat.add_sub_cancel]
  push_cast
  linear_combination (c * ((m : K) + 1) ^ 2 * G.numSpanningTrees) * hsq

/-- **Temperley's formula.** On a nonempty vertex type with `n` elements, the number of spanning
trees is `det (L + J / n²)`, where `J` is the all-ones matrix (Brouwer–Haemers, Proposition
1.3.4). -/
theorem det_lapMatrix_add_smul_of_one [Nonempty V] :
    (G.lapMatrix ℝ + (1 / (Fintype.card V : ℝ) ^ 2) • of (fun _ _ : V ↦ (1 : ℝ))).det =
      G.numSpanningTrees := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [det_lapMatrix_add_smul, one_div, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_mul]

/-- On a nonempty vertex type with `n` elements, the characteristic polynomial of the real
Laplacian is `X ∏_{i=1}^{n-1} (X - νᵢ)`, where `ν₁ ≥ ⋯ ≥ νₙ` are the Laplacian eigenvalues
(`νᵢ` at index `i - 1` of `SimpleGraph.lapEigenvalues`): the smallest one, `νₙ`, is `0`. -/
theorem charpoly_lapMatrix_eq_X_mul_prod [Nonempty V] :
    (G.lapMatrix ℝ).charpoly = X * ∏ i : Fin (Fintype.card V - 1),
      (X - C (G.lapEigenvalues ⟨i.val, by have := i.isLt; omega⟩)) := by
  have hn := Fintype.card_pos (α := V)
  -- Extend the eigenvalues by `0` to `ℕ` and compare products over ranges.
  let ν : ℕ → ℝ := fun k ↦ if h : k < Fintype.card V then G.lapEigenvalues ⟨k, h⟩ else 0
  have hν : ν (Fintype.card V - 1) = 0 := by
    simp only [ν, Nat.sub_lt hn one_pos, ↓reduceDIte]
    exact G.lapEigenvalues_eq_zero_of_add_one_eq (by simp; omega)
  rw [(G.isHermitian_lapMatrix ℝ).charpoly_eq_prod_eigenvalues₀, ← lapEigenvalues_def]
  simp only [RCLike.ofReal_real_eq_id, id]
  have h1 : ∏ i : Fin (Fintype.card V), (X - C (G.lapEigenvalues i)) =
      ∏ k ∈ range (Fintype.card V), (X - C (ν k)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp [ν]
  have h2 : ∏ i : Fin (Fintype.card V - 1),
      (X - C (G.lapEigenvalues ⟨i.val, by have := i.isLt; omega⟩)) =
      ∏ k ∈ range (Fintype.card V - 1), (X - C (ν k)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [ν, show (i : ℕ) < Fintype.card V by have := i.isLt; omega, ↓reduceDIte]
  rw [h1, h2, ← Nat.sub_add_cancel hn, prod_range_succ, Nat.add_sub_cancel, hν, map_zero,
    sub_zero, mul_comm]

/-- **The eigenvalue form of the matrix-tree theorem.** On a nonempty vertex type with `n`
elements, `n` times the number of spanning trees is the product `ν₁ ⋯ ν_{n-1}` of the `n - 1`
largest Laplacian eigenvalues; for `n = 1` the product is empty (Cvetković–Rowlinson–Simić,
Corollary 7.2.3). -/
theorem card_mul_numSpanningTrees [Nonempty V] :
    (Fintype.card V : ℝ) * G.numSpanningTrees =
      ∏ i : Fin (Fintype.card V - 1), G.lapEigenvalues ⟨i.val, by have := i.isLt; omega⟩ := by
  have h := G.coeff_charpoly_lapMatrix_one ℝ
  rw [G.charpoly_lapMatrix_eq_X_mul_prod, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod] at h
  simp only [eval_sub, eval_X, eval_C, zero_sub] at h
  rw [prod_neg, card_univ, Fintype.card_fin] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h).symm

end SimpleGraph
