/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Positive definiteness of conditional autoregressions

A Gaussian conditional autoregression on a finite set of sites `S` has full conditionals with
regression coefficients `C i j` (zero diagonal) and conditional variances `κ i > 0`. It defines a
joint law exactly when `C i j κ j = C j i κ i` for all sites and the precision matrix
`Q = M⁻¹ (I - C)`, with `M = diag(κ)`, is positive definite. This file gives criteria for the
second condition.

* Under the symmetry condition, `Q` is positive definite if and only if every real eigenvalue of
  `I - C` is positive: `I - C = M Q` is similar to the symmetric matrix `M^{1/2} Q M^{1/2}`,
  which is congruent to `Q`.
* For `C = φ N` with `N` the adjacency matrix of a simple graph and `φ ≠ 0`, the symmetry
  condition forces `κ` to be constant along every path, hence on each connected component.
* **Gershgorin's sufficient condition**: for `C = φ N` with `κ > 0` equal at adjacent sites and
  `|φ| deg(i) < 1` at every site, `Q` is positive definite, since every eigenvalue of `I - φ N`
  lies in a Gershgorin disc of centre `1` and radius `|φ| deg(i) < 1`. The condition is
  sufficient, not necessary: on the star `K_{1,3}` the matrix `I - φ N` is positive definite
  exactly for `|φ| < 1/√3`, while the condition asks `|φ| < 1/3`.

## Main results

* `TauCeti.posDef_iff_forall_hasEigenvalue_pos`: the eigenvalue criterion.
* `SimpleGraph.eq_of_reachable_of_adjMatrix`: `C = φ N` with `φ ≠ 0` forces `κ` to be constant
  on connected components.
* `SimpleGraph.posDef_of_abs_mul_degree_lt_one`: Gershgorin's sufficient condition.

## References

* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, CRC Press, 2019,
  Example 3.2, p. 50.
* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29.
-/

public section

open Matrix Finset

variable {S : Type*}

namespace TauCeti

variable [Fintype S] [DecidableEq S]

/-- **Eigenvalue criterion for conditional autoregressions.** Let `κ > 0` and let `C` satisfy the
symmetry condition `C i j κ j = C j i κ i`. Then `diag(κ)⁻¹ (I - C)` is positive definite if and
only if every real eigenvalue of `I - C` is positive. No condition on the diagonal of `C` is
needed. -/
theorem posDef_iff_forall_hasEigenvalue_pos {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, 0 < κ i) (hsymm : ∀ i j, C i j * κ j = C j i * κ i) :
    ((diagonal κ)⁻¹ * (1 - C)).PosDef ↔
      ∀ r : ℝ, Module.End.HasEigenvalue (toLin' (1 - C)) r → 0 < r := by
  have hH : ((diagonal κ)⁻¹ * (1 - C)).IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rw [inv_diagonal_of_ne_zero fun i ↦ (hκ i).ne', diagonal_mul, diagonal_mul, star_trivial]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [Matrix.sub_apply, Matrix.sub_apply, one_apply_ne hij, one_apply_ne hij.symm,
        Pi.inv_apply, Pi.inv_apply]
      field_simp [(hκ i).ne', (hκ j).ne']
      linarith [hsymm i j]
  simp only [Module.End.hasEigenvalue_iff_mem_spectrum, toLin'_apply', spectrum_mulVecLin]
  exact posDef_diagonal_inv_mul_iff_forall_mem_spectrum_pos hκ hH

end TauCeti

namespace SimpleGraph

/-- For `C = φ N`, with `N` the adjacency matrix of a simple graph `G` and `φ ≠ 0`, the symmetry
condition `C i j κ j = C j i κ i` forces `κ i = κ j` whenever `i` and `j` are joined by a path in
`G`: `κ` is constant on each connected component. The coefficients may lie in any semiring
without zero divisors on the left. -/
theorem eq_of_reachable_of_adjMatrix {R : Type*} [Semiring R] [IsLeftCancelMulZero R]
    (G : SimpleGraph S) [DecidableRel G.Adj] {φ : R} (hφ : φ ≠ 0) {κ : S → R}
    (hsymm : ∀ i j, (φ • G.adjMatrix R) i j * κ j = (φ • G.adjMatrix R) j i * κ i)
    {i j : S} (h : G.Reachable i j) : κ i = κ j := by
  have h' := (reachable_iff_reflTransGen i j).1 h
  clear h
  induction h' with
  | refl => rfl
  | @tail b c _ hadj ih =>
    refine ih.trans (mul_left_cancel₀ hφ ?_).symm
    simpa only [Matrix.smul_apply, smul_eq_mul, adjMatrix_apply, hadj, hadj.symm, ↓reduceIte,
      mul_one] using hsymm b c

variable [Fintype S] [DecidableEq S]

/-- **Gershgorin's sufficient condition for conditional autoregressions.** Let `N` be the
adjacency matrix of a simple graph `G`, let `κ > 0` be equal at adjacent sites, and let
`|φ| deg(i) < 1` at every site `i`. Then `diag(κ)⁻¹ (I - φ N)` is positive definite. -/
theorem posDef_of_abs_mul_degree_lt_one (G : SimpleGraph S) [DecidableRel G.Adj] {φ : ℝ}
    {κ : S → ℝ} (hκ : ∀ i, 0 < κ i) (hκG : ∀ i j, G.Adj i j → κ i = κ j)
    (hdeg : ∀ i, |φ| * G.degree i < 1) :
    ((diagonal κ)⁻¹ * (1 - φ • G.adjMatrix ℝ)).PosDef := by
  have hsymm : ∀ i j, (φ • G.adjMatrix ℝ) i j * κ j = (φ • G.adjMatrix ℝ) j i * κ i := by
    intro i j
    rw [Matrix.smul_apply, Matrix.smul_apply, G.isSymm_adjMatrix.apply j i]
    by_cases hij : G.Adj i j
    · rw [hκG i j hij]
    · simp only [adjMatrix_apply, G.adj_comm j i, hij, ↓reduceIte, smul_zero, zero_mul]
  have hrow : ∀ k, ∑ j ∈ univ.erase k, ‖(1 - φ • G.adjMatrix ℝ) k j‖ = |φ| * G.degree k := by
    intro k
    have hentry : ∀ j ∈ univ.erase k,
        ‖(1 - φ • G.adjMatrix ℝ) k j‖ = |φ| * G.adjMatrix ℝ k j := by
      intro j hj
      have h0 : 0 ≤ G.adjMatrix ℝ k j := by
        rw [adjMatrix_apply]
        split_ifs <;> norm_num
      rw [Matrix.sub_apply, one_apply_ne (ne_of_mem_erase hj).symm, zero_sub, norm_neg,
        Matrix.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg h0]
    rw [sum_congr rfl hentry, ← mul_sum, sum_erase _ (by simp)]
    simp [adjMatrix_apply, sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  refine (TauCeti.posDef_iff_forall_hasEigenvalue_pos hκ hsymm).2 fun r hr ↦ ?_
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball (toLin'_apply' (1 - φ • G.adjMatrix ℝ) ▸ hr)
  rw [Metric.mem_closedBall, hrow, Matrix.sub_apply, one_apply_eq, Matrix.smul_apply] at hk
  simp only [adjMatrix_apply, G.irrefl, ↓reduceIte, smul_zero, sub_zero, Real.dist_eq] at hk
  linarith [neg_abs_le (r - 1), hdeg k]

end SimpleGraph
