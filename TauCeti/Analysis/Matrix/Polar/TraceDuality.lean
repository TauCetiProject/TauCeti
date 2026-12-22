/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Nuclear
public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Maximizers
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The matrix polar factor in nuclear-norm trace duality

For a real or complex matrix `A : Matrix m n 𝕜`, write `‖A‖₁` for its nuclear norm, the nuclear
seminorm of `A.toEuclideanLin` (the convention of `TauCeti.Analysis.Matrix.Nuclear`), and `‖D‖`
for the `ℓ²` operator norm. The real trace pairing `re (tr (Dᴴ A))` puts the two norms in duality,
and this file identifies the maximizers on the operator-norm unit ball in terms of the canonical
polar factor `Matrix.polarFactor`:

* the polar factor `U` of `A` is a contraction, of norm one unless `A = 0`, and
  `tr (Uᴴ A) = tr (Aᴴ U) = ‖A‖₁`;
* `‖A‖₁` is the greatest value of `re (tr (Dᴴ A))` over `‖D‖ ≤ 1`, attained at `U`;
* a contraction `D` attains it exactly when it factors `A` through the modulus `Uᴴ A = √(Aᴴ A)`,
  `D (Uᴴ A) = A`;
* the maximizer is unique exactly when `A` is injective or surjective;
* every other maximizer has strictly greater Frobenius norm than `U`.

These are the linear-map statements of
`TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Maximizers`, transported
along `Matrix.toEuclideanLin`. The polar factor is the steepest-ascent direction of the operator
norm: the matrix form of the duality behind spectral steepest descent and the Muon optimizer.

## Main results

* `Matrix.l2_opNorm_polarFactor_le_one`, `Matrix.l2_opNorm_polarFactor_of_ne_zero`: the operator
  norm of the polar factor.
* `Matrix.trace_conjTranspose_polarFactor_mul`, `Matrix.trace_conjTranspose_mul_polarFactor`: the
  trace pairings of `A` with its polar factor are its nuclear norm.
* `Matrix.isGreatest_re_trace_conjTranspose_mul`: the nuclear norm is the greatest real trace
  pairing over the operator-norm unit ball.
* `Matrix.re_trace_conjTranspose_mul_eq_nuclear_iff`: the maximizing contractions.
* `Matrix.existsUnique_l2_opNorm_le_one_re_trace_conjTranspose_mul_eq_nuclear_iff`: uniqueness of
  the maximizer.
* `Matrix.sum_norm_sq_polarFactor_lt_of_re_trace_conjTranspose_mul_eq_nuclear`: the polar factor
  is the unique maximizer of least Frobenius norm.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Proposition 5.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
-/

public section

open scoped Matrix.Norms.L2Operator
open TauCeti.UnitarilyInvariantSeminorm

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The canonical polar factor of a matrix is a contraction for the `ℓ²` operator norm. -/
theorem l2_opNorm_polarFactor_le_one (A : Matrix m n 𝕜) : ‖A.polarFactor‖ ≤ 1 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_polarFactor]
  exact (toEuclideanLin A).opNorm_polarFactor_le_one

/-- The canonical polar factor of a nonzero matrix has `ℓ²` operator norm one. -/
theorem l2_opNorm_polarFactor_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ‖A.polarFactor‖ = 1 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_polarFactor]
  exact LinearMap.opNorm_polarFactor_of_ne_zero
    ((LinearEquiv.map_ne_zero_iff toEuclideanLin).2 hA)

/-- The trace pairing of the canonical polar factor of a matrix with the matrix is its nuclear
norm: `tr (Uᴴ A) = ‖A‖₁`. Here `Uᴴ A` is the modulus `√(Aᴴ A)` of `A`. -/
@[simp]
theorem trace_conjTranspose_polarFactor_mul (A : Matrix m n 𝕜) :
    (A.polarFactorᴴ * A).trace =
      (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin : 𝕜) := by
  rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin_polarFactor,
    LinearMap.adjoint_polarFactor_comp, LinearMap.trace_operatorAbs]

/-- The trace pairing of a matrix with its canonical polar factor is its nuclear norm:
`tr (Aᴴ U) = ‖A‖₁`. -/
@[simp]
theorem trace_conjTranspose_mul_polarFactor (A : Matrix m n 𝕜) :
    (Aᴴ * A.polarFactor).trace =
      (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin : 𝕜) := by
  rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin_polarFactor,
    LinearMap.trace_adjoint_comp_polarFactor]

/-- **Operator–nuclear trace duality for matrices**: the nuclear norm of `A` is the greatest real
trace pairing `re (tr (Dᴴ A))` over matrices `D` of `ℓ²` operator norm at most one, attained at the
canonical polar factor of `A`. -/
theorem isGreatest_re_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    IsGreatest {r : ℝ | ∃ D : Matrix m n 𝕜, ‖D‖ ≤ 1 ∧ RCLike.re (Dᴴ * A).trace = r}
      (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin) := by
  refine ⟨⟨A.polarFactor, A.l2_opNorm_polarFactor_le_one, by simp⟩, ?_⟩
  rintro r ⟨D, hD, rfl⟩
  calc
    _ ≤ ‖(Dᴴ * A).trace‖ := RCLike.re_le_norm _
    _ ≤ ‖D‖ * nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin :=
      norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear D A
    _ ≤ _ := mul_le_of_le_one_left (apply_nonneg _ _) hD

/-- A matrix `D` of `ℓ²` operator norm at most one attains the nuclear norm of `A` in the real
trace pairing exactly when it factors `A` through its modulus `Uᴴ A = √(Aᴴ A)`, where `U` is the
canonical polar factor of `A`: `D (Uᴴ A) = A`. -/
theorem re_trace_conjTranspose_mul_eq_nuclear_iff {D A : Matrix m n 𝕜} (hD : ‖D‖ ≤ 1) :
    RCLike.re (Dᴴ * A).trace =
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin ↔
      D * (A.polarFactorᴴ * A) = A := by
  rw [← trace_adjoint_comp_toEuclideanLin,
    re_trace_adjoint_comp_eq_nuclear_iff ((opNorm_toEuclideanLin D).trans_le hD),
    ← LinearMap.adjoint_polarFactor_comp, ← toEuclideanLin_polarFactor,
    ← toEuclideanLin_conjTranspose_mul, ← toLpLin_mul_same, EmbeddingLike.apply_eq_iff_eq]

/-- The maximizer of the real trace pairing with `A` over the `ℓ²` operator-norm unit ball is unique
exactly when `A` is injective or surjective. -/
theorem existsUnique_l2_opNorm_le_one_re_trace_conjTranspose_mul_eq_nuclear_iff
    (A : Matrix m n 𝕜) :
    (∃! D : Matrix m n 𝕜, ‖D‖ ≤ 1 ∧
      RCLike.re (Dᴴ * A).trace =
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin) ↔
      Function.Injective A.mulVec ∨ Function.Surjective A.mulVec := by
  rw [← injective_toEuclideanLin_iff, ← surjective_toEuclideanLin_iff,
    ← (toEuclideanLin A).existsUnique_opNorm_le_one_re_trace_adjoint_comp_eq_nuclear_iff,
    ← (toEuclideanLin (m := m) (n := n) (𝕜 := 𝕜)).toEquiv.existsUnique_congr_right]
  simp only [LinearEquiv.coe_toEquiv, opNorm_toEuclideanLin, trace_adjoint_comp_toEuclideanLin]

/-- The canonical polar factor is the unique maximizer of least Frobenius norm: every other matrix
`D` with `‖D‖ ≤ 1` and `re (tr (Dᴴ A)) = ‖A‖₁` has a strictly greater sum of squared entries. -/
theorem sum_norm_sq_polarFactor_lt_of_re_trace_conjTranspose_mul_eq_nuclear {D A : Matrix m n 𝕜}
    (hD : ‖D‖ ≤ 1)
    (ht : RCLike.re (Dᴴ * A).trace =
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin)
    (hDne : D ≠ A.polarFactor) :
    ∑ i, ∑ j, ‖A.polarFactor i j‖ ^ 2 < ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
  have h := frobenius_polarFactor_lt_of_re_trace_adjoint_comp_eq_nuclear
    ((opNorm_toEuclideanLin D).trans_le hD) (by rwa [trace_adjoint_comp_toEuclideanLin])
    (by rwa [← toEuclideanLin_polarFactor, Ne, EmbeddingLike.apply_eq_iff_eq])
  open scoped Matrix.Norms.Frobenius in
  rw [← toEuclideanLin_polarFactor, frobenius_toEuclideanLin, frobenius_toEuclideanLin] at h
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_norm_sq_eq_sum_norm_sq, ← frobenius_norm_sq_eq_sum_norm_sq]
  exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero

end Matrix
