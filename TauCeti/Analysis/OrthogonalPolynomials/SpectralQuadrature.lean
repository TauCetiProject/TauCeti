/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
public import TauCeti.Analysis.OrthogonalPolynomials.Eigenvalues
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi

/-!
# Gauss quadrature as a spectral measure

For the symmetric Jacobi matrix of an orthogonality measure, the first coordinate of
a unit eigenvector determines the Christoffel number at its eigenvalue. Consequently the
Gauss measure is the scalar spectral measure at the first coordinate vector, scaled by
the total mass. This recovers moments through degree `2n - 1` from powers of the
`n × n` Jacobi matrix. At degree `2n`, the square of the monic orthogonal polynomial
vanishes at all nodes and accounts for the whole error in the moment formula.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Theorem 3.1.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Lemma 5.8.1
  (in the diagonally similar monic normalization).
-/

public section

open MeasureTheory Polynomial ProbabilityTheory
open scoped Matrix

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-- The squared length of the vector of orthonormal polynomial values at a Gauss node
is the reciprocal of its Christoffel number. -/
theorem sum_sq_eval_orthonormal_zeros (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, (eval (zeros μ n i) (orthonormal μ j)) ^ 2 =
      (christoffelNumber μ n i)⁻¹ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [christoffelNumber_eq hμ, inv_inv, cdKernel_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [orthonormal_def, eval_mul, eval_C, mul_pow, inv_pow,
      Real.sq_sqrt (normSq_nonneg _ _ _), div_eq_inv_mul]
    rw [sq]

/-- **Gautschi's eigenvector formula for the Christoffel numbers** (Theorem 3.1).
For any unit eigenvector at the `i`-th node, its first coordinate squared gives the
quadrature weight as a fraction of the total mass. -/
theorem christoffelNumber_eq_mul_sq_of_eigenvector (hμ : IsOrthogonalityMeasure μ)
    {n : ℕ} (i : Fin (n + 1)) {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : orthonormalJacobiMatrix μ (n + 1) *ᵥ ⇑v = zeros μ (n + 1) i • ⇑v)
    (hunit : ‖v‖ = 1) :
    christoffelNumber μ (n + 1) i = μ.real Set.univ * v 0 ^ 2 := by
  -- The evaluation vector spans the eigenspace.
  have he := hasEigenvector_orthonormalJacobiMatrix_zeros hμ i
  have hmem : ⇑v ∈ Module.End.eigenspace (orthonormalJacobiMatrix μ (n + 1)).mulVecLin
      (zeros μ (n + 1) i) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact hv
  have hspan := (Submodule.span_singleton_le_iff_mem ..).mpr he.1
  have heq := Submodule.eq_of_le_of_finrank_le hspan (by
    rw [finrank_span_singleton he.2, orthonormalJacobiMatrix_def]
    exact finrank_eigenspace_jacobiMatrix_le_one _ _ _ (fun k _ ↦
      (Real.sqrt_pos.2 (beta_pos hμ k)).ne') _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (heq.ge hmem)
  have hnorm := EuclideanSpace.real_norm_sq_eq v
  rw [hunit, one_pow, ← hc] at hnorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    sum_sq_eval_orthonormal_zeros hμ] at hnorm
  have hw := hμ.christoffelNumber_pos (n + 1) i
  have hc2 := (mul_inv_eq_one₀ hw.ne').mp hnorm.symm
  have hm : 0 < μ.real Set.univ := by
    rw [← normSq_monic_zero]
    exact hμ.normSq_pos (monic_ne_zero _ _)
  simp only [← hc, Pi.smul_apply, smul_eq_mul, Fin.val_zero, orthonormal_zero, eval_C, mul_pow,
    inv_pow, Real.sq_sqrt hm.le, hc2]
  field_simp

/-- The Gauss measure is the vector spectral measure of the symmetric Jacobi matrix
at the first coordinate vector, multiplied by the total mass of the original measure. -/
theorem gaussMeasure_eq_smul_vectorSpectralMeasure (hμ : IsOrthogonalityMeasure μ)
    {n : ℕ} (hn : 0 < n) :
    gaussMeasure μ n = μ Set.univ • (isHermitian_orthonormalJacobiMatrix μ n).vectorSpectralMeasure
      (Pi.single ⟨0, hn⟩ 1) := by
  cases n with
  | zero => omega
  | succ n =>
    have := hμ.isFiniteMeasure
    let hJ := isHermitian_orthonormalJacobiMatrix μ (n + 1)
    -- The nodes are increasing, whereas the sorted eigenvalues are decreasing.
    let e : Equiv.Perm (Fin (n + 1)) := Fin.revPerm.trans
      ((finCongr (Fintype.card_fin _).symm).trans
        (Fintype.equivOfCardEq (Fintype.card_fin _)))
    have he (i : Fin (n + 1)) : hJ.eigenvalues (e i) = zeros μ (n + 1) i := by
      simp [e, zeros_eq_eigenvalues₀_rev hμ]
    rw [gaussMeasure_def, Matrix.IsHermitian.vectorSpectralMeasure_eq_sum, Finset.smul_sum]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    have hv := hJ.mulVec_eigenvectorBasis (e i)
    rw [he] at hv
    rw [christoffelNumber_eq_mul_sq_of_eigenvector hμ i hv (hJ.eigenvectorBasis.orthonormal.1 _),
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, smul_smul]
    simp [hJ.eigenvectorBasis.repr_apply_apply, PiLp.toLp_single,
      EuclideanSpace.inner_single_right, he, Real.norm_eq_abs]

/-- All moments of the Gauss measure can be computed from the first diagonal entry
of a power of the symmetric Jacobi matrix. -/
theorem moment_gaussMeasure (hμ : IsOrthogonalityMeasure μ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    moment id k (gaussMeasure μ n) = moment id 0 μ *
      (orthonormalJacobiMatrix μ n ^ k) ⟨0, hn⟩ ⟨0, hn⟩ := by
  have hp := (isHermitian_orthonormalJacobiMatrix μ n).integral_pow_vectorSpectralMeasure
    (Pi.single ⟨0, hn⟩ 1) k
  simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial, single_one_dotProduct,
    Matrix.mulVec_single_one, Matrix.col_apply] at hp
  rw [gaussMeasure_eq_smul_vectorSpectralMeasure hμ hn]
  simp [moment_def, integral_smul_measure, hp, measureReal_def]

/-- **Moments from the Jacobi matrix** (Andrews–Askey–Roy, Lemma 5.8.1).
For `k < 2n`, the `k`-th moment is the total mass times the first diagonal entry
of the `k`-th power of the symmetric Jacobi matrix of size `n`. -/
theorem moment_eq_jacobiMatrix_pow (hμ : IsOrthogonalityMeasure μ) {n k : ℕ} (hk : k < 2 * n) :
    moment id k μ = moment id 0 μ *
      (orthonormalJacobiMatrix μ n ^ k) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rw [← moment_gaussMeasure hμ (by omega)]
  simpa [moment_def] using
    (hμ.integral_eval_gaussMeasure (n := n) (q := X ^ k) (by simpa using hk)).symm

/-- The Gauss rule strictly underestimates the integral of the squared monic polynomial
of degree `n`. Thus exactness on all polynomials cannot extend to degree `2n`. -/
theorem sum_christoffelNumber_mul_eval_monic_sq_lt_integral
    (hμ : IsOrthogonalityMeasure μ) (n : ℕ) :
    ∑ i, christoffelNumber μ n i * (monic μ n).eval (zeros μ n i) ^ 2 <
      ∫ x, (monic μ n).eval x ^ 2 ∂μ := by
  simp only [hμ.eval_monic_zeros, sq, mul_zero, Finset.sum_const_zero]
  rw [← pairing_def]
  exact hμ.pairing_self_pos (monic_ne_zero μ n)

/-- **The first missed moment.** At degree `2n` the Jacobi matrix formula
underestimates the moment by exactly the squared norm of the monic polynomial of
degree `n`, which is strictly positive for an orthogonality measure. -/
theorem moment_two_mul_sub_jacobiMatrix_pow (hμ : IsOrthogonalityMeasure μ)
    {n : ℕ} (hn : 0 < n) :
    moment id (2 * n) μ - moment id 0 μ *
      (orthonormalJacobiMatrix μ n ^ (2 * n)) ⟨0, hn⟩ ⟨0, hn⟩ = normSq μ (monic μ) n := by
  -- Subtracting the square cancels the leading term without changing the node values.
  have hp : IsMonicOfDegree (monic μ n) n := ⟨natDegree_monic μ n, monic_monic μ n⟩
  have hdeg : ((X : ℝ[X]) ^ (2 * n) - monic μ n ^ 2).natDegree < 2 * n := by
    exact IsMonicOfDegree.natDegree_sub_lt (by omega) (isMonicOfDegree_X_pow _ _)
      (by simpa [Nat.mul_comm] using hp.pow 2)
  have h := hμ.integral_eq_sum_christoffelNumber hdeg
  simp only [sq, eval_sub, eval_mul, eval_pow, eval_X, hμ.eval_monic_zeros, mul_zero, sub_zero] at h
  rw [integral_sub (hμ.integrable_pow _) (hμ.integrable_eval_mul_eval _ _)] at h
  rw [← moment_gaussMeasure hμ hn, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  simpa [moment_def, normSq_def, pairing_def, hμ.integral_gaussMeasure] using h

end TauCeti.OrthogonalPolynomials
