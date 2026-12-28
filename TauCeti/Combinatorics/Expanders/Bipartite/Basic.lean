/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Second
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Regular bipartite multigraphs with ports and their second singular value

A `D`-regular bipartite multigraph with left vertices `U`, right vertices `V` and `D` ports `P`
at every vertex is given by a map `R : V × P → U × P`: the edge at port `j` of the right vertex
`v` is the edge at port `i` of the left vertex `u`, where `R (v, j) = (u, i)`. The edges are the
elements of `U × P`, so every left vertex has degree `D`, and every right vertex has degree `D`
by construction; when `R` is bijective, the edges seen from the two sides agree. Multiple edges
are allowed.

The biadjacency matrix `TauCeti.biadjMatrix R` counts, at `(u, v)`, the ports of `v` whose edge
ends at `u`, and the expansion of the graph is measured by its second singular value
`TauCeti.secondSingularValue R`. For bijective `R`, the constant vectors are singular vectors
for the largest singular value `D`, and the transposed biadjacency matrix stretches every vector
of coordinate sum zero by at most the second singular value; this is the spectral input of the
bipartite expander mixing lemma.

## Main definitions

* `TauCeti.biadjMatrix R`: the real `U × V` matrix counting the edges between `u` and `v`.
* `TauCeti.secondSingularValue R`: the singular value at index `1` of the biadjacency matrix.

## Main results

* `TauCeti.sum_col_biadjMatrix`, `TauCeti.sum_row_biadjMatrix`: every column sums to `D`, and
  for bijective `R` every row does.
* `TauCeti.biadjMatrix_mulVec_one`, `TauCeti.one_vecMul_biadjMatrix`: the all-ones vectors are
  mapped to `D` times the all-ones vectors, so `B Bᵀ 𝟙 = D² 𝟙`
  (`TauCeti.biadjMatrix_mulVec_one_vecMul_biadjMatrix`).
* `TauCeti.norm_toEuclideanLin_transpose_biadjMatrix_apply_le`,
  `TauCeti.norm_toEuclideanLin_biadjMatrix_apply_le`: for bijective `R`, the transposed and the
  original biadjacency matrix stretch every vector by at most `D`.
* `TauCeti.singularValues_toEuclideanLin_biadjMatrix_zero`: for bijective `R` and a nonempty
  left side, the largest singular value is `D`.
* `TauCeti.secondSingularValue_nonneg` and `TauCeti.secondSingularValue_eq_zero_of_card_le_one`.
* `TauCeti.biadjMatrix_prod_swap` and `TauCeti.secondSingularValue_prod_swap`: the complete
  bipartite graph has all-ones biadjacency matrix and second singular value zero.
* `TauCeti.norm_toEuclideanLin_transpose_biadjMatrix_apply_le_secondSingularValue_mul`: for
  bijective `R`, the transposed biadjacency matrix stretches every vector with coordinate sum
  zero by at most the second singular value.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, §29.1.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023, §3.2.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace TauCeti

variable {U V P : Type*} [DecidableEq U] [Fintype P]

/-- The **biadjacency matrix** of the bipartite multigraph `R : V × P → U × P`: the entry at
`(u, v)` is the number of ports `j` of the right vertex `v` whose edge `R (v, j)` has left end
`u`. -/
noncomputable def biadjMatrix (R : V × P → U × P) : Matrix U V ℝ :=
  Matrix.of fun u v ↦ (#{j : P | (R (v, j)).1 = u} : ℝ)

@[simp]
theorem biadjMatrix_apply (R : V × P → U × P) (u : U) (v : V) :
    biadjMatrix R u v = (#{j : P | (R (v, j)).1 = u} : ℝ) :=
  (rfl)

/-- Swapping vertex and port labels gives one edge between each pair of vertices. -/
@[simp↓]
theorem biadjMatrix_prod_swap_apply [DecidableEq P] (u v : P) :
    biadjMatrix (@Prod.swap P P) u v = 1 := by
  simp [Finset.card_filter]

/-- Swapping vertex and port labels gives the complete bipartite graph, whose
biadjacency matrix is the outer product of two all-ones vectors. -/
theorem biadjMatrix_prod_swap [DecidableEq P] :
    biadjMatrix (@Prod.swap P P) = vecMulVec (1 : P → ℝ) 1 := by
  ext
  simp [vecMulVec_apply]

variable [Fintype U] [Fintype V]

omit [Fintype V] in
/-- Multiplying by the biadjacency matrix from the left sums a function of the left vertices
over the left ends of the `D` edges at each right vertex. -/
@[simp]
theorem vecMul_biadjMatrix_apply (R : V × P → U × P) (y : U → ℝ) (v : V) :
    (y ᵥ* biadjMatrix R) v = ∑ j, y (R (v, j)).1 := by
  simpa only [vecMul, dotProduct, biadjMatrix_apply, mul_comm (y _), Finset.sum_const,
    nsmul_eq_mul] using Finset.sum_fiberwise' univ (fun j : P ↦ (R (v, j)).1) y

omit [Fintype V] in
/-- Every column of the biadjacency matrix sums to the number `D` of ports: each port of a right
vertex has exactly one left end. -/
theorem sum_col_biadjMatrix (R : V × P → U × P) (v : V) :
    ∑ u, biadjMatrix R u v = Fintype.card P := by
  simpa [vecMul, dotProduct] using vecMul_biadjMatrix_apply R 1 v

omit [Fintype U] in
/-- For bijective `R`, multiplying by the biadjacency matrix from the right sums a function of
the right vertices over the right ends of the `D` edges at each left vertex. -/
theorem biadjMatrix_mulVec_apply {R : V × P → U × P} (hR : Function.Bijective R) (x : V → ℝ)
    (u : U) :
    (biadjMatrix R *ᵥ x) u = ∑ i, x ((Equiv.ofBijective R hR).symm (u, i)).1 := by
  set e := Equiv.ofBijective R hR
  -- The ports whose edge ends at `u` are the preimages `e⁻¹ (u, i)` of the edges at `u`.
  have he : ∀ p : V × P, (R p).1 = u → e.symm (u, (R p).2) = p := fun p hp ↦
    e.symm_apply_eq.mpr (Prod.ext hp.symm rfl)
  calc (biadjMatrix R *ᵥ x) u = ∑ p : V × P with (R p).1 = u, x p.1 := by
        simp only [mulVec, dotProduct, biadjMatrix_apply, Finset.card_filter, Nat.cast_sum,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_filter, Fintype.sum_prod_type]
    _ = ∑ i, x (e.symm (u, i)).1 := by
        refine Finset.sum_nbij' (fun p ↦ (R p).2) (fun i ↦ e.symm (u, i)) (by simp)
          (fun i _ ↦ by simp [e, Equiv.ofBijective_apply_symm_apply])
          (fun p hp ↦ he p (by simpa using hp))
          (fun i _ ↦ by simp [e, Equiv.ofBijective_apply_symm_apply])
          (fun p hp ↦ by rw [he p (by simpa using hp)])

omit [Fintype U] in
/-- For bijective `R`, every row of the biadjacency matrix sums to the number `D` of ports: the
ports whose edge ends at a left vertex `u` correspond to the `D` edges at `u`. -/
theorem sum_row_biadjMatrix {R : V × P → U × P} (hR : Function.Bijective R) (u : U) :
    ∑ v, biadjMatrix R u v = Fintype.card P := by
  simpa [mulVec, dotProduct] using biadjMatrix_mulVec_apply hR 1 u

omit [Fintype V] in
/-- The all-ones vector on the left is mapped to `D` times the all-ones vector on the right. -/
@[simp]
theorem one_vecMul_biadjMatrix (R : V × P → U × P) :
    1 ᵥ* biadjMatrix R = (Fintype.card P : ℝ) • (1 : V → ℝ) := by
  ext v
  simp [vecMul_biadjMatrix_apply]

omit [Fintype U] in
/-- For bijective `R`, the all-ones vector on the right is mapped to `D` times the all-ones vector
on the left. -/
theorem biadjMatrix_mulVec_one {R : V × P → U × P} (hR : Function.Bijective R) :
    biadjMatrix R *ᵥ 1 = (Fintype.card P : ℝ) • (1 : U → ℝ) := by
  ext u
  simp [biadjMatrix_mulVec_apply hR]

/-- For bijective `R`, the all-ones vector on the left is mapped by `B Bᵀ` to `D²` times itself:
it is a top singular vector. -/
theorem biadjMatrix_mulVec_one_vecMul_biadjMatrix {R : V × P → U × P}
    (hR : Function.Bijective R) :
    biadjMatrix R *ᵥ (1 ᵥ* biadjMatrix R) = (Fintype.card P : ℝ) ^ 2 • (1 : U → ℝ) := by
  rw [one_vecMul_biadjMatrix, mulVec_smul, biadjMatrix_mulVec_one hR, smul_smul, sq]

variable [DecidableEq V]

/-- For bijective `R`, the biadjacency matrix stretches every vector by at most the number `D` of
ports, by the Schur test: its rows and columns all sum to `D`. -/
theorem norm_toEuclideanLin_biadjMatrix_apply_le {R : V × P → U × P}
    (hR : Function.Bijective R) (x : EuclideanSpace ℝ V) :
    ‖toEuclideanLin (biadjMatrix R) x‖ ≤ Fintype.card P * ‖x‖ := by
  have hn (u : U) (v : V) : ‖biadjMatrix R u v‖ = biadjMatrix R u v :=
    Real.norm_of_nonneg (by simp)
  have h := (biadjMatrix R).norm_toEuclideanLin_apply_le_sqrt_mul_of_row_col_sum_le
    (r := Fintype.card P) (c := Fintype.card P)
    (fun u ↦ (by simp only [hn, sum_row_biadjMatrix hR, le_refl]))
    (fun v ↦ (by simp only [hn, sum_col_biadjMatrix, le_refl])) x
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg _)] at h

omit [DecidableEq V] in
/-- For bijective `R`, the transposed biadjacency matrix stretches every vector by at most the
number `D` of ports, by the Schur test: its rows and columns all sum to `D`. -/
theorem norm_toEuclideanLin_transpose_biadjMatrix_apply_le {R : V × P → U × P}
    (hR : Function.Bijective R) (y : EuclideanSpace ℝ U) :
    ‖toEuclideanLin (biadjMatrix R)ᵀ y‖ ≤ Fintype.card P * ‖y‖ := by
  have hn (v : V) (u : U) : ‖(biadjMatrix R)ᵀ v u‖ = biadjMatrix R u v :=
    Real.norm_of_nonneg (by simp)
  have h := (biadjMatrix R)ᵀ.norm_toEuclideanLin_apply_le_sqrt_mul_of_row_col_sum_le
    (r := Fintype.card P) (c := Fintype.card P)
    (fun v ↦ (by simp only [hn, sum_col_biadjMatrix, le_refl]))
    (fun u ↦ (by simp only [hn, sum_row_biadjMatrix hR, le_refl])) y
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg _)] at h

/-- The **second singular value** `σ₂` of the bipartite multigraph `R`: the singular value at
index `1` of its biadjacency matrix, Mathlib's singular values being indexed from `0` in
nonincreasing order. It measures the expansion of the graph. -/
noncomputable def secondSingularValue (R : V × P → U × P) : ℝ :=
  (toEuclideanLin (biadjMatrix R)).singularValues 1

theorem secondSingularValue_def (R : V × P → U × P) :
    secondSingularValue R = (toEuclideanLin (biadjMatrix R)).singularValues 1 :=
  (rfl)

theorem secondSingularValue_nonneg (R : V × P → U × P) : 0 ≤ secondSingularValue R :=
  LinearMap.singularValues_nonneg _ 1

/-- With at most one right vertex, the biadjacency matrix has at most one nonzero singular value,
so the second singular value vanishes. -/
theorem secondSingularValue_eq_zero_of_card_le_one (R : V × P → U × P)
    (hV : Fintype.card V ≤ 1) : secondSingularValue R = 0 :=
  LinearMap.singularValues_of_finrank_le _ (by simpa using hV)

/-- The complete bipartite graph with both sides indexed by `P` has second singular value
zero, including when `P` is empty. -/
@[simp]
theorem secondSingularValue_prod_swap [DecidableEq P] :
    secondSingularValue (@Prod.swap P P) = 0 := by
  rw [secondSingularValue_def, biadjMatrix_prod_swap]
  exact singularValues_toEuclideanLin_eq_zero_of_rank_le (rank_vecMulVec_le _ _) le_rfl

/-- For bijective `R` with a nonempty left side, the largest singular value of the biadjacency
matrix is the number `D` of ports, attained by the constant vectors. -/
theorem singularValues_toEuclideanLin_biadjMatrix_zero [Nonempty U] {R : V × P → U × P}
    (hR : Function.Bijective R) :
    (toEuclideanLin (biadjMatrix R)).singularValues 0 = Fintype.card P := by
  refine le_antisymm (LinearMap.singularValues_le_of_norm_apply_le (Nat.cast_nonneg _)
    (norm_toEuclideanLin_biadjMatrix_apply_le hR) 0) ?_
  -- The transpose maps the all-ones vector `𝟙` on the left to `D 𝟙` on the right, and the two
  -- sides have the same size when there is a port.
  rcases Nat.eq_zero_or_pos (Fintype.card P) with hP | hP
  · simpa [hP] using LinearMap.singularValues_nonneg _ 0
  have hcard : Fintype.card V = Fintype.card U := by
    have := Fintype.card_congr (Equiv.ofBijective R hR)
    simp only [Fintype.card_prod] at this
    exact Nat.eq_of_mul_eq_mul_right hP this
  have h := (toEuclideanLin (biadjMatrix R)ᵀ).norm_apply_le_singularValues_mul_norm (n := 0)
    (x := WithLp.toLp 2 1) (by simp)
  have hn : ‖WithLp.toLp 2 (1 : V → ℝ)‖ = ‖WithLp.toLp 2 (1 : U → ℝ)‖ := by
    simp only [PiLp.norm_toLp_one (p := 2) (by simp), hcard]
  simpa [toLpLin_apply, mulVec_transpose, norm_smul, hn] using h

/-- For bijective `R`, the transposed biadjacency matrix stretches every vector of coordinate sum
zero, that is every vector orthogonal to the constants, by at most the second singular value:
`‖Bᵀ x‖ ≤ σ₂ ‖x‖`. -/
theorem norm_toEuclideanLin_transpose_biadjMatrix_apply_le_secondSingularValue_mul
    {R : V × P → U × P} (hR : Function.Bijective R) {x : EuclideanSpace ℝ U}
    (hx : ∑ u, x u = 0) :
    ‖toEuclideanLin (biadjMatrix R)ᵀ x‖ ≤ secondSingularValue R * ‖x‖ := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp [Subsingleton.elim x 0]
  -- The all-ones vector is a top right singular vector of the transpose: `B Bᵀ 𝟙 = D² 𝟙`.
  have hw : LinearMap.adjoint (toEuclideanLin (biadjMatrix R)ᵀ)
      (toEuclideanLin (biadjMatrix R)ᵀ (WithLp.toLp 2 1)) =
        ((Fintype.card P : ℝ) ^ 2) • WithLp.toLp 2 (1 : U → ℝ) := by
    simp only [adjoint_toEuclideanLin_eq_toEuclideanLin_transpose, transpose_transpose,
      toLpLin_apply, mulVec_transpose]
    rw [biadjMatrix_mulVec_one_vecMul_biadjMatrix hR, WithLp.toLp_smul]
  have h :=
    (toEuclideanLin (biadjMatrix R)ᵀ).norm_apply_le_singularValues_one_mul_norm_of_inner_eq_zero
      (norm_toEuclideanLin_transpose_biadjMatrix_apply_le hR) (by simp) hw
    (by simpa [PiLp.inner_apply] using hx)
  rwa [singularValues_toEuclideanLin_transpose] at h

end TauCeti
