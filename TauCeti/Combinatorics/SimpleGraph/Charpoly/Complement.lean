/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Walk generating functions and the characteristic polynomial of the complement

Let `A` be the adjacency matrix of a finite simple graph. If `|tθ| < 1` for every adjacency
eigenvalue `θ`, the generating function for walks from `x` to `y` converges to the corresponding
entry of `(I - tA)⁻¹`. Summing over both endpoints gives the generating function for all walks,
including one walk of length zero per vertex.

The characteristic polynomials of the graph and its complement determine this sum. Indeed,
the negative of the characteristic matrix of the complement at `-z - 1` differs from `zI - A`
by the all-ones matrix. Mathlib's `Matrix.det_add_replicateCol_mul_replicateRow` therefore
recovers the sum of the entries of `(zI - A)⁻¹` off the spectrum. For nonzero `t`, taking
`z = 1/t` gives `SimpleGraph.hasSum_walkCount_mul_pow`. The convergence argument combines
`Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues` with Mathlib's `hasSum_geom_series_inverse`
and `SimpleGraph.adjMatrix_pow_apply_eq_card_walk`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), §2.1, pp. 28–29, equation (2.14).
-/

public section

open Matrix Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Off the spectrum, the characteristic polynomial of the complement at `-z - 1` is given
by the characteristic polynomial at `z` and the sum of the entries of the resolvent. -/
theorem neg_one_pow_mul_eval_charpoly_adjMatrix_compl {R : Type*} [CommRing R] {z : R}
    (hz : z ∉ spectrum R (G.adjMatrix R)) :
    (-1) ^ Fintype.card V * (Gᶜ.adjMatrix R).charpoly.eval (-z - 1) =
      (G.adjMatrix R).charpoly.eval z *
        (1 + ∑ x, ∑ y, (z • (1 : Matrix V V R) - G.adjMatrix R)⁻¹ x y) := by
  have hu : IsUnit (scalar V z - G.adjMatrix R).det := by
    simpa only [mem_spectrum_iff_not_isUnit_eval_charpoly, not_not, eval_charpoly] using hz
  have hshift : -(scalar V (-z - 1) - Gᶜ.adjMatrix R) =
      scalar V z - G.adjMatrix R + vecMulVec 1 1 := by
    have hJ : vecMulVec (1 : V → R) (1 : V → R) = of 1 := by
      ext
      simp [vecMulVec_apply]
    rw [adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix, map_sub, map_neg, map_one, hJ]
    abel
  rw [eval_charpoly, eval_charpoly, ← det_neg, hshift, vecMulVec_eq Unit,
    det_add_replicateCol_mul_replicateRow hu, Matrix.mul_assoc]
  -- The remaining determinant has size one, with the resolvent summed over both indices.
  simp [det_unique, Matrix.mul_apply, scalar_apply, smul_one_eq_diagonal]

open scoped Matrix.Norms.L2Operator in
/-- **Walk series between two vertices.** If `|tθ| < 1` for each adjacency eigenvalue `θ`,
the generating function for walks from `x` to `y` converges to the `(x,y)` entry of
`(I - tA)⁻¹`. -/
theorem hasSum_card_finsetWalkLength_mul_pow {t : ℝ}
    (hρ : ∀ θ ∈ G.adjSpectrum, |t * θ| < 1) (x y : V) :
    HasSum (fun h ↦ ((G.finsetWalkLength h x y).card : ℝ) * t ^ h)
      ((1 - t • G.adjMatrix ℝ)⁻¹ x y) := by
  have hA := G.isHermitian_adjMatrix ℝ
  have hnorm : ‖t • G.adjMatrix ℝ‖ < 1 := by
    rw [norm_smul, hA.l2_opNorm_eq_norm_eigenvalues, ← norm_smul, pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact hρ _ (G.mem_adjSpectrum_iff.mpr (hA.eigenvalues_mem_spectrum_real i))
  rw [nonsing_inv_eq_ringInverse]
  refine (Matrix.hasSum_iff.mp (hasSum_geom_series_inverse _ hnorm) x y).congr_fun fun h ↦ ?_
  simp only [smul_pow, Matrix.smul_apply, adjMatrix_pow_apply_eq_card_walk,
    card_set_walk_length_eq, smul_eq_mul, mul_comm]

/-- **The walk generating function.** The generating function of the total number of walks
of each length is a quotient of the characteristic polynomials of the complement and the
original graph, evaluated at `-(t+1)/t` and `1/t` respectively, then shifted and scaled. -/
theorem hasSum_walkCount_mul_pow {t : ℝ} (ht : t ≠ 0)
    (hρ : ∀ θ ∈ G.adjSpectrum, |t * θ| < 1) :
    HasSum (fun h ↦ ((∑ x, ∑ y, (G.finsetWalkLength h x y).card : ℕ) : ℝ) * t ^ h)
      (t⁻¹ * ((-1) ^ Fintype.card V * (Gᶜ.adjMatrix ℝ).charpoly.eval (-(t + 1) / t) /
        (G.adjMatrix ℝ).charpoly.eval t⁻¹ - 1)) := by
  have hz : t⁻¹ ∉ spectrum ℝ (G.adjMatrix ℝ) := by
    intro h
    simpa [ht] using hρ _ (G.mem_adjSpectrum_iff.mpr h)
  have hp : (G.adjMatrix ℝ).charpoly.eval t⁻¹ ≠ 0 := by
    simpa only [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] using hz
  have harg : -(t + 1) / t = -t⁻¹ - 1 := by field_simp; ring
  have hscale : t⁻¹ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ =
      t⁻¹ • (1 - t • G.adjMatrix ℝ) := by rw [smul_sub, inv_smul_smul₀ ht]
  rw [harg, G.neg_one_pow_mul_eval_charpoly_adjMatrix_compl hz, mul_div_cancel_left₀ _ hp,
    add_sub_cancel_left]
  -- Rescale the resolvent and collect the series for individual pairs of endpoints.
  simp only [hscale, nonsing_inv_smul, inv_inv, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    inv_mul_cancel_left₀ ht, Nat.cast_sum, Finset.sum_mul]
  exact hasSum_sum fun x _ ↦ hasSum_sum fun y _ ↦ G.hasSum_card_finsetWalkLength_mul_pow hρ x y

end SimpleGraph
