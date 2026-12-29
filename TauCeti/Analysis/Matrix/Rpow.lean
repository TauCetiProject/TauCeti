/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Real powers of positive semidefinite matrices

Over `𝕜 = ℝ` or `ℂ`, the real power `X ^ s` of a positive semidefinite matrix `X` is defined by
the continuous functional calculus. Diagonalizing `X`, its determinant is the real power of the
determinant of `X`. For positive definite `X`, the powers `X ^ s` depend continuously on the
exponent `s`, so `s ↦ X ^ s` is a path through the positive definite matrices from `1` to `X`.

## Main results

* `Matrix.posSemidef_rpow`, `Matrix.PosSemidef.rpow_mul_mul_rpow`: the matrices `X ^ s` and, for
  positive semidefinite `X`, the products `Y ^ s * X * Y ^ s` are positive semidefinite.
* `Matrix.PosSemidef.trace_rpow_half_mul_mul_rpow_half_pow`: for positive semidefinite `Y`, the
  powers of `Y^(1/2) X Y^(1/2)` and of `X Y` have the same traces.
* `Matrix.PosSemidef.det_rpow`: the determinant of a real power `X ^ s` of a positive
  semidefinite matrix is `(det X) ^ s`.
* `Matrix.PosDef.cfc_rpow`: a real power of a positive definite matrix is positive definite.
* `Matrix.PosDef.cfc_rpow_cfc_rpow`: `(X ^ s) ^ r = X ^ (s * r)` for positive definite `X`.
* `Matrix.PosDef.rpow_neg_one_half_eq_inv_sqrt`: `X ^ (-(1 / 2)) = (CFC.sqrt X)⁻¹` for positive
  definite `X`.
* `Matrix.PosDef.continuous_const_rpow`: for positive definite `X`, the map `s ↦ X ^ s` is
  continuous.
* `Matrix.IsHermitian.continuous_cfc_rpow_add_smul_one`: for Hermitian `A` and `p ≥ 0`, the map
  `ε ↦ (A + ε • 1) ^ p` is continuous.
-/

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A real power of a nonnegative matrix acts on an eigenvector by the corresponding real
power of its eigenvalue. -/
theorem toEuclideanLin_rpow_apply_of_apply_eq_smul {X : Matrix n n 𝕜} (hX : 0 ≤ X) {μ : ℝ}
    {v : EuclideanSpace 𝕜 n} (hv : toEuclideanLin X v = (μ : 𝕜) • v) (t : ℝ) :
    toEuclideanLin (X ^ t) v = ((μ ^ t : ℝ) : 𝕜) • v := by
  rw [CFC.rpow_eq_cfc_real hX]
  exact (nonneg_iff_posSemidef.mp hX).isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hv

/-- Every real power `X ^ s` of a matrix is positive semidefinite. When `X` itself is not, this
holds because `X ^ s = 0` by convention. -/
theorem posSemidef_rpow (X : Matrix n n 𝕜) (s : ℝ) : (X ^ s).PosSemidef :=
  nonneg_iff_posSemidef.1 CFC.rpow_nonneg

/-- The product `Y ^ s * X * Y ^ s` is positive semidefinite when `X` is, for every real `s`. -/
theorem PosSemidef.rpow_mul_mul_rpow {X : Matrix n n 𝕜} (hX : X.PosSemidef) (Y : Matrix n n 𝕜)
    (s : ℝ) : (Y ^ s * X * Y ^ s).PosSemidef := by
  simpa only [(posSemidef_rpow Y s).isHermitian.eq] using hX.conjTranspose_mul_mul_same (Y ^ s)

/-- For positive semidefinite `Y` and every matrix `X`, the traces of the `m`-th powers of
`Y^(1/2) X Y^(1/2)` and of `X Y` agree. -/
theorem PosSemidef.trace_rpow_half_mul_mul_rpow_half_pow {Y : Matrix n n 𝕜} (hY : Y.PosSemidef)
    (X : Matrix n n 𝕜) (m : ℕ) :
    ((Y ^ (1 / 2 : ℝ) * X * Y ^ (1 / 2 : ℝ)) ^ m).trace = ((X * Y) ^ m).trace := by
  have h : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
    rw [← CFC.rpow_add_of_nonneg Y (by positivity) (by positivity), add_halves,
      CFC.rpow_one Y hY.nonneg]
  rw [Matrix.mul_assoc, trace_mul_pow_comm, Matrix.mul_assoc, h]

/-- The determinant of a real power `X ^ s` of a positive semidefinite matrix is the real power
`(det X) ^ s` of its determinant, which is a nonnegative real number. -/
theorem PosSemidef.det_rpow {X : Matrix n n 𝕜} (hX : X.PosSemidef) (s : ℝ) :
    (X ^ s).det = ((RCLike.re X.det ^ s : ℝ) : 𝕜) := by
  rw [CFC.rpow_eq_cfc_real hX.nonneg, hX.isHermitian.cfc_eq, hX.isHermitian.det_eq_prod_eigenvalues]
  simp only [IsHermitian.cfc, det_map, det_diagonal, Function.comp_apply, ← RCLike.ofReal_prod,
    RCLike.ofReal_re, Real.finsetProd_rpow _ _ (fun i _ ↦ hX.eigenvalues_nonneg i) s]

/-- A real power of a positive definite matrix is positive definite. -/
theorem PosDef.cfc_rpow {X : Matrix n n 𝕜} (hX : X.PosDef) (s : ℝ) :
    (cfc (fun x : ℝ ↦ x ^ s) X).PosDef := by
  rw [← CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]
  exact isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow X s hX.isStrictlyPositive)

/-- Real powers of a positive definite matrix compose: `(X ^ s) ^ r = X ^ (s * r)`. -/
theorem PosDef.cfc_rpow_cfc_rpow {X : Matrix n n 𝕜} (hX : X.PosDef) (s r : ℝ) :
    cfc (fun x : ℝ ↦ x ^ r) (cfc (fun x : ℝ ↦ x ^ s) X) = cfc (fun x : ℝ ↦ x ^ (s * r)) X := by
  rw [← CFC.rpow_eq_cfc_real hX.posSemidef.nonneg, ← CFC.rpow_eq_cfc_real CFC.rpow_nonneg,
    CFC.rpow_rpow X s r hX.isStrictlyPositive, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]

/-- The power `X ^ (-(1 / 2))` of a positive definite matrix `X` is its inverse square root. -/
theorem PosDef.rpow_neg_one_half_eq_inv_sqrt {X : Matrix n n 𝕜} (hX : X.PosDef) :
    X ^ (-(1 / 2) : ℝ) = (CFC.sqrt X)⁻¹ := by
  rw [CFC.sqrt_eq_rpow, nonsing_inv_eq_ringInverse, CFC.inverse_rpow _ _ hX.isStrictlyPositive]

/-- For a positive definite matrix `X`, the real power `X ^ s` depends continuously on the
exponent `s`. Positive definiteness is needed: `0 ^ s` jumps at `s = 0`, so a singular positive
semidefinite `X` gives a discontinuous map. -/
theorem PosDef.continuous_const_rpow {X : Matrix n n 𝕜} (hX : X.PosDef) :
    Continuous fun s : ℝ ↦ X ^ s := by
  have hpos : ∀ t ∈ spectrum ℝ X, 0 < t :=
    fun t ht ↦ (isStrictlyPositive_iff_posDef.2 hX).spectrum_pos ht
  simp_rw [CFC.rpow_eq_cfc_real hX.posSemidef.nonneg]
  exact continuous_iff_continuousAt.2 fun s ↦ TauCeti.tendsto_cfc_fun_of_finite_spectrum
    finite_real_spectrum fun t ht ↦ (Real.continuousAt_const_rpow (hpos t ht).ne').tendsto

/-- Along `ε ↦ A + ε • 1`, the real powers of a Hermitian matrix with nonnegative exponent vary
continuously. -/
theorem IsHermitian.continuous_cfc_rpow_add_smul_one {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun ε : ℝ ↦ cfc (fun x : ℝ ↦ x ^ p) (A + ε • (1 : Matrix n n 𝕜)) :=
  (TauCeti.continuousOn_matrix_cfc (Real.continuous_rpow_const hp)).comp_continuous
    (by fun_prop) fun ε ↦ hA.add (isHermitian_one.smul (IsSelfAdjoint.all ε))

end Matrix
