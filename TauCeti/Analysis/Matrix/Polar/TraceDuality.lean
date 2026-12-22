/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Maximizers
public import TauCeti.Analysis.Matrix.Nuclear
public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Trace duality and the polar factor of a matrix

For a rectangular real or complex matrix `A`, the canonical polar factor `U_A = A.polarFactor`
maximizes the real trace pairing `re (trace (Dᴴ * A))` over the matrices `D` of `ℓ²` operator
norm at most one, and the maximum is the nuclear norm `‖A‖₁` of `A`. This file states the
operator-level duality of `TauCeti.UnitarilyInvariantSeminorm` in matrix coordinates: the bound,
its attainment, the description of the maximizers as the contractions that agree with `U_A` on the
row space of `A`, their uniqueness, and the minimality of `U_A` among them in Frobenius norm.

The nuclear norm of `A` is written, as in `TauCeti.Analysis.Matrix.Nuclear`, as the nuclear
seminorm of `A.toEuclideanLin`, and `‖D‖` is the `ℓ²` operator norm of
`Matrix.Norms.L2Operator`. The squared Frobenius norm of `D` appears as the pairing
`re (trace (Dᴴ * D))` of `D` with itself, since the Frobenius norm instance competes with the
`ℓ²` operator norm instance on `Matrix m n 𝕜`.

## Main results

* `Matrix.trace_conjTranspose_polarFactor_mul`, `Matrix.trace_conjTranspose_mul_polarFactor`:
  `trace (U_Aᴴ * A) = trace (Aᴴ * U_A) = ‖A‖₁`.
* `Matrix.l2_opNorm_polarFactor_le_one`, `Matrix.l2_opNorm_polarFactor_of_ne_zero`:
  `‖U_A‖ ≤ 1`, with equality for `A ≠ 0`.
* `Matrix.isGreatest_re_trace_conjTranspose_mul`: `‖A‖₁` is the greatest value of
  `re (trace (Dᴴ * A))` over `‖D‖ ≤ 1`, attained at `U_A`.
* `Matrix.re_trace_conjTranspose_mul_eq_nuclear_iff`: a contraction `D` attains it exactly when
  `D * Aᴴ = U_A * Aᴴ`.
* `Matrix.existsUnique_l2_opNorm_le_one_re_trace_conjTranspose_mul_eq_nuclear_iff`: the
  maximizer is unique exactly when `A` has full column rank or full row rank.
* `Matrix.re_trace_conjTranspose_polarFactor_mul_polarFactor_lt`: every other maximizer has
  strictly greater Frobenius norm than `U_A`, whose squared Frobenius norm and nuclear norm are
  the rank of `A` (`Matrix.trace_conjTranspose_polarFactor_mul_polarFactor`,
  `Matrix.nuclear_toEuclideanLin_polarFactor`).

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Proposition 5.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Section 7.4.
-/

public section

open TauCeti.UnitarilyInvariantSeminorm
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The trace pairing of the polar factor with the matrix is the nuclear norm:
`trace (U_Aᴴ * A) = ‖A‖₁`. -/
@[simp]
theorem trace_conjTranspose_polarFactor_mul (A : Matrix m n 𝕜) :
    (A.polarFactorᴴ * A).trace =
      (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin : 𝕜) := by
  rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin_polarFactor,
    LinearMap.adjoint_polarFactor_comp, LinearMap.trace_operatorAbs]

/-- The trace pairing of the matrix with its polar factor is the nuclear norm:
`trace (Aᴴ * U_A) = ‖A‖₁`. -/
@[simp]
theorem trace_conjTranspose_mul_polarFactor (A : Matrix m n 𝕜) :
    (Aᴴ * A.polarFactor).trace =
      (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin : 𝕜) := by
  rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin_polarFactor,
    LinearMap.trace_adjoint_comp_polarFactor]

/-- The polar factor of a matrix is a contraction for the `ℓ²` operator norm. -/
theorem l2_opNorm_polarFactor_le_one (A : Matrix m n 𝕜) : ‖A.polarFactor‖ ≤ 1 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_polarFactor]
  exact (toEuclideanLin A).opNorm_polarFactor_le_one

/-- The polar factor of a nonzero matrix has `ℓ²` operator norm one. -/
theorem l2_opNorm_polarFactor_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ‖A.polarFactor‖ = 1 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_polarFactor]
  exact LinearMap.opNorm_polarFactor_of_ne_zero
    ((LinearEquiv.map_ne_zero_iff toEuclideanLin).mpr hA)

/-- **Operator–nuclear duality for matrices**: the nuclear norm `‖A‖₁` is the greatest value of
the real trace pairing `re (trace (Dᴴ * A))` over the matrices `D` with `‖D‖ ≤ 1`, and the polar
factor of `A` attains it. -/
theorem isGreatest_re_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    IsGreatest {r : ℝ | ∃ D : Matrix m n 𝕜, ‖D‖ ≤ 1 ∧ RCLike.re (Dᴴ * A).trace = r}
      (nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin) := by
  refine ⟨⟨A.polarFactor, A.l2_opNorm_polarFactor_le_one, by simp⟩, ?_⟩
  rintro r ⟨D, hD, rfl⟩
  rw [← trace_adjoint_comp_toEuclideanLin]
  exact (A.toEuclideanLin.isGreatest_re_trace_adjoint_comp).2
    ⟨D.toEuclideanLin, by rwa [opNorm_toEuclideanLin], rfl⟩

/-- A matrix `D` with `‖D‖ ≤ 1` attains the nuclear norm of `A` in the real trace pairing exactly
when it agrees with the polar factor of `A` on the row space of `A`: `D * Aᴴ = U_A * Aᴴ`. -/
theorem re_trace_conjTranspose_mul_eq_nuclear_iff {D A : Matrix m n 𝕜} (hD : ‖D‖ ≤ 1) :
    RCLike.re (Dᴴ * A).trace =
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin ↔
      D * Aᴴ = A.polarFactor * Aᴴ := by
  classical
  rw [← trace_adjoint_comp_toEuclideanLin,
    re_trace_adjoint_comp_eq_nuclear_iff (by rwa [opNorm_toEuclideanLin]),
    LinearMap.comp_operatorAbs_eq_iff_comp_adjoint_eq, ← toEuclideanLin_polarFactor,
    ← toEuclideanLin_mul_conjTranspose, ← toEuclideanLin_mul_conjTranspose,
    toEuclideanLin.injective.eq_iff]

/-- The maximizer of the real trace pairing over the matrices of `ℓ²` operator norm at most one is
unique exactly when `A` has full column rank (`A.mulVec` is injective) or full row rank
(`A.mulVec` is surjective). -/
theorem existsUnique_l2_opNorm_le_one_re_trace_conjTranspose_mul_eq_nuclear_iff
    (A : Matrix m n 𝕜) :
    (∃! D : Matrix m n 𝕜, ‖D‖ ≤ 1 ∧ RCLike.re (Dᴴ * A).trace =
        nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin) ↔
      Function.Injective A.mulVec ∨ Function.Surjective A.mulVec := by
  have hsurj : Function.Surjective A.toEuclideanLin ↔ Function.Surjective A.mulVec := by
    refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
    · obtain ⟨x, hx⟩ := h (WithLp.toLp 2 y)
      exact ⟨x.ofLp, by simpa using congrArg WithLp.ofLp hx⟩
    · obtain ⟨x, hx⟩ := h y.ofLp
      exact ⟨WithLp.toLp 2 x, by simp [hx]⟩
  rw [← injective_toEuclideanLin_iff, ← hsurj,
    ← A.toEuclideanLin.existsUnique_opNorm_le_one_re_trace_adjoint_comp_eq_nuclear_iff]
  exact toEuclideanLin.toEquiv.existsUnique_congr fun D ↦ by
    simp only [LinearEquiv.coe_toEquiv, opNorm_toEuclideanLin, trace_adjoint_comp_toEuclideanLin]

/-- The squared Frobenius norm `re (trace (U_Aᴴ * U_A))` of the polar factor is the rank of the
matrix; the trace itself is real. -/
@[simp]
theorem trace_conjTranspose_polarFactor_mul_polarFactor (A : Matrix m n 𝕜) :
    (A.polarFactorᴴ * A.polarFactor).trace = A.rank := by
  rw [← trace_adjoint_comp_toEuclideanLin, toEuclideanLin_polarFactor, ← sq_frobenius_eq_trace,
    LinearMap.sq_frobenius_polarFactor, rank_eq_finrank_range_toEuclideanLin]
  norm_cast

/-- The nuclear norm of the polar factor is the rank of the matrix. -/
theorem nuclear_toEuclideanLin_polarFactor (A : Matrix m n 𝕜) :
    nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.polarFactor.toEuclideanLin = A.rank := by
  rw [toEuclideanLin_polarFactor, LinearMap.nuclear_polarFactor,
    rank_eq_finrank_range_toEuclideanLin]

/-- Among the matrices `D` with `‖D‖ ≤ 1` that attain the nuclear norm of `A` in the real trace
pairing, the polar factor has strictly least Frobenius norm: every other maximizer `D` has
`re (trace (U_Aᴴ * U_A)) < re (trace (Dᴴ * D))`. -/
theorem re_trace_conjTranspose_polarFactor_mul_polarFactor_lt {D A : Matrix m n 𝕜}
    (hD : ‖D‖ ≤ 1)
    (ht : RCLike.re (Dᴴ * A).trace =
      nuclear 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin)
    (hne : D ≠ A.polarFactor) :
    RCLike.re (A.polarFactorᴴ * A.polarFactor).trace < RCLike.re (Dᴴ * D).trace := by
  have h := frobenius_polarFactor_lt_of_re_trace_adjoint_comp_eq_nuclear
    (D := D.toEuclideanLin) (A := A.toEuclideanLin) (by rwa [opNorm_toEuclideanLin])
    (by rwa [trace_adjoint_comp_toEuclideanLin])
    (by rwa [ne_eq, ← toEuclideanLin_polarFactor, toEuclideanLin.injective.eq_iff])
  rw [← trace_adjoint_comp_toEuclideanLin, ← trace_adjoint_comp_toEuclideanLin,
    ← sq_frobenius_eq_re_trace, ← sq_frobenius_eq_re_trace, toEuclideanLin_polarFactor]
  exact pow_lt_pow_left₀ h (apply_nonneg _ _) two_ne_zero

end Matrix
