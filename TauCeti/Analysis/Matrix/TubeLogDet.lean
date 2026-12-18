/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Complex.Basic
public import TauCeti.Analysis.Matrix.Accretive
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# The logarithm of the determinant on the tube over the positive definite cone

For `𝕜 = ℝ` or `ℂ`, a self-adjoint matrix `X` over `𝕜` is read as a complex matrix through the
entrywise embedding `z ↦ Re z + i Im z` (`TauCeti.SelfAdjointMatrix.toComplex`), and two
self-adjoint matrices `S`, `T` give the point `S + iT` of the complexification
(`TauCeti.SelfAdjointMatrix.tubePoint`). The tube over the cone of positive definite matrices
consists of the points `S + iT` with `S` positive definite.

The function `TauCeti.SelfAdjointMatrix.tubeLogDet` recovers `S = (Z + Zᴴ)/2` and
`T = (Z - Zᴴ)/(2i)` from a complex matrix `Z`, and is `log Δ(S) + Σ_τ log (1 + iτ)` over the
characteristic roots `τ` of `S⁻¹ T`, counted with multiplicity, with the real logarithm of the
real part of `det S` and the principal complex logarithm. On the tube it is a logarithm of the
determinant: `exp (tubeLogDet (S + iT)) = det (S + iT)`. Indeed `S + iT = S (1 + i S⁻¹ T)`, the
determinant of `1 + i S⁻¹ T` is the product of the `1 + iτ`, and these are nonzero because a tube
point is strictly accretive, hence invertible. At `T = 0` it is the real logarithm `log Δ(S)`.

## Main definitions

* `TauCeti.SelfAdjointMatrix.toComplex`: the entrywise embedding of `𝕜`-matrices into complex
  matrices.
* `TauCeti.SelfAdjointMatrix.tubePoint`: the point `S + iT`.
* `TauCeti.SelfAdjointMatrix.tubeLogDet`: `log Δ(S) + Σ_τ log (1 + iτ)`.

## Main results

* `TauCeti.SelfAdjointMatrix.posDef_toComplex`: the embedding preserves positive definiteness.
* `TauCeti.SelfAdjointMatrix.isStrictlyAccretive_tubePoint`,
  `TauCeti.SelfAdjointMatrix.det_tubePoint_ne_zero`: a tube point is strictly accretive, so its
  determinant does not vanish.
* `TauCeti.SelfAdjointMatrix.exp_tubeLogDet`: `exp (tubeLogDet (S + iT)) = det (S + iT)`.
* `TauCeti.SelfAdjointMatrix.tubeLogDet_tubePoint_zero`: `tubeLogDet (S + i0) = log Δ(S)`.

## References

* C. S. Herz, *Bessel functions of matrix argument*, Ann. of Math. 61 (1955), 474–523, p. 479.
* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994,
  Chapter VII.
-/

public section

noncomputable section

open Matrix Complex Polynomial
open scoped ComplexOrder MatrixOrder

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*}

/-- The entrywise embedding `z ↦ Re z + i Im z` of matrices over `𝕜` into complex matrices: the
inclusion for `𝕜 = ℝ` and the identity for `𝕜 = ℂ`. -/
def toComplex (X : Matrix n n 𝕜) : Matrix n n ℂ :=
  X.map (toComplexStarAlgHom 𝕜)

/-- The entries of `TauCeti.SelfAdjointMatrix.toComplex X` are `Re X i j + i Im X i j`. -/
@[simp]
theorem toComplex_apply (X : Matrix n n 𝕜) (i j : n) :
    toComplex X i j = (RCLike.re (X i j) : ℂ) + (RCLike.im (X i j) : ℂ) * I := by
  rw [toComplex, map_apply, toComplexStarAlgHom_apply]

/-- The embedding of the zero matrix is zero. -/
@[simp]
theorem toComplex_zero : toComplex (0 : Matrix n n 𝕜) = 0 :=
  Matrix.map_zero _ (map_zero _)

/-- The embedding commutes with the conjugate transpose. -/
theorem conjTranspose_toComplex (X : Matrix n n 𝕜) : (toComplex X)ᴴ = toComplex Xᴴ :=
  (conjTranspose_map _ fun a ↦ map_star (toComplexStarAlgHom 𝕜) a).symm

/-- The embedding is multiplicative. -/
theorem toComplex_mul [Fintype n] (X Y : Matrix n n 𝕜) :
    toComplex (X * Y) = toComplex X * toComplex Y :=
  Matrix.map_mul

/-- The determinant of the embedded matrix is the embedded determinant. -/
theorem det_toComplex [Fintype n] [DecidableEq n] (X : Matrix n n 𝕜) :
    (toComplex X).det = toComplexStarAlgHom 𝕜 X.det :=
  ((toComplexStarAlgHom 𝕜).toRingHom.map_det X).symm

/-- The embedding of a Hermitian matrix is Hermitian. -/
theorem isHermitian_toComplex {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    (toComplex X).IsHermitian := by
  rw [IsHermitian, conjTranspose_toComplex, hX.eq]

/-- **The embedding preserves positive definiteness**: if `X = R R` with `R = √X` Hermitian and
invertible, its embedding is `R'ᴴ R'` with `R'` the embedded square root, again invertible. -/
theorem posDef_toComplex [Finite n] {X : Matrix n n 𝕜} (hX : X.PosDef) :
    (toComplex X).PosDef := by
  classical
  have := Fintype.ofFinite n
  have hR : (CFC.sqrt X).IsHermitian := (CFC.sqrt_nonneg X).isSelfAdjoint
  have hX' : toComplex X = (toComplex (CFC.sqrt X))ᴴ * toComplex (CFC.sqrt X) := by
    rw [conjTranspose_toComplex, hR.eq, ← toComplex_mul,
      CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg]
  rw [hX']
  refine PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ?_)
  rw [isUnit_iff_isUnit_det, det_toComplex]
  exact hX.isUnit_det_sqrt.map _

/-- The point `S + iT` of the complexification of the self-adjoint matrices over `𝕜`. -/
def tubePoint (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) : Matrix n n ℂ :=
  toComplex (S : Matrix n n 𝕜) + I • toComplex (T : Matrix n n 𝕜)

/-- The defining formula of `TauCeti.SelfAdjointMatrix.tubePoint`. -/
theorem tubePoint_def (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubePoint S T = toComplex (S : Matrix n n 𝕜) + I • toComplex (T : Matrix n n 𝕜) :=
  (rfl)

/-- The conjugate transpose of `S + iT` is `S - iT`. -/
theorem conjTranspose_tubePoint (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (tubePoint S T)ᴴ = toComplex (S : Matrix n n 𝕜) - I • toComplex (T : Matrix n n 𝕜) := by
  rw [tubePoint_def, conjTranspose_add, conjTranspose_smul, star_def, conj_I, neg_smul,
    ← sub_eq_add_neg, (isHermitian_toComplex S.property).eq,
    (isHermitian_toComplex T.property).eq]

/-- **A tube point is strictly accretive**: `Z + Zᴴ = 2S` is positive definite when `S` is. -/
theorem isStrictlyAccretive_tubePoint [Finite n]
    {S : selfAdjoint.submodule ℝ (Matrix n n 𝕜)} (hS : (S : Matrix n n 𝕜).PosDef)
    (T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) : (tubePoint S T).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_posDef, conjTranspose_tubePoint, tubePoint_def,
    add_add_sub_cancel, ← two_smul ℝ]
  exact (posDef_toComplex hS).smul two_pos

/-- **The determinant has no zero on the tube.** -/
theorem det_tubePoint_ne_zero [Fintype n] [DecidableEq n]
    {S : selfAdjoint.submodule ℝ (Matrix n n 𝕜)} (hS : (S : Matrix n n 𝕜).PosDef)
    (T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) : (tubePoint S T).det ≠ 0 :=
  (isStrictlyAccretive_tubePoint hS T).det_ne_zero

/-- **The logarithm of the determinant on the tube**: for a complex matrix `Z`, with
`S = (Z + Zᴴ)/2` and `T = (Z - Zᴴ)/(2i)`, the sum of the real logarithm of `Re (det S)` and of
`log (1 + iτ)` over the characteristic roots `τ` of `S⁻¹ T`, counted with multiplicity. It is a
logarithm of `det Z` when `S` is positive definite (`TauCeti.SelfAdjointMatrix.exp_tubeLogDet`);
elsewhere its value is of no use. -/
def tubeLogDet [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) : ℂ :=
  let S : Matrix n n ℂ := (2 : ℂ)⁻¹ • (Z + Zᴴ)
  let T : Matrix n n ℂ := (2 * I)⁻¹ • (Z - Zᴴ)
  (Real.log S.det.re : ℂ) + ((S⁻¹ * T).charpoly.roots.map fun τ ↦ log (1 + I * τ)).sum

/-- The defining formula of `TauCeti.SelfAdjointMatrix.tubeLogDet`. -/
theorem tubeLogDet_def [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    tubeLogDet Z = (Real.log ((2 : ℂ)⁻¹ • (Z + Zᴴ)).det.re : ℂ) +
      ((((2 : ℂ)⁻¹ • (Z + Zᴴ))⁻¹ * ((2 * I)⁻¹ • (Z - Zᴴ))).charpoly.roots.map
        fun τ ↦ log (1 + I * τ)).sum :=
  (rfl)

/-- At a tube point `S + iT`, `tubeLogDet` is `log Δ(S) + Σ_τ log (1 + iτ)` over the
characteristic roots `τ` of `S⁻¹ T`, the matrices read as complex matrices. -/
theorem tubeLogDet_tubePoint [Fintype n] [DecidableEq n]
    (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubeLogDet (tubePoint S T) = (Real.log (RCLike.re (S : Matrix n n 𝕜).det) : ℂ) +
      (((toComplex (S : Matrix n n 𝕜))⁻¹ * toComplex (T : Matrix n n 𝕜)).charpoly.roots.map
        fun τ ↦ log (1 + I * τ)).sum := by
  have hS : (2 : ℂ)⁻¹ • (tubePoint S T + (tubePoint S T)ᴴ) = toComplex (S : Matrix n n 𝕜) := by
    rw [conjTranspose_tubePoint, tubePoint_def, add_add_sub_cancel, ← two_smul ℂ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hT : (2 * I)⁻¹ • (tubePoint S T - (tubePoint S T)ᴴ) = toComplex (T : Matrix n n 𝕜) := by
    rw [conjTranspose_tubePoint, tubePoint_def, add_sub_sub_cancel, ← two_smul ℂ, smul_smul,
      smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul]
  rw [tubeLogDet_def, hS, hT, det_toComplex, toComplexStarAlgHom_apply]
  simp

/-- **The determinant on the tube**: for `S` positive definite and every `T`,
`exp (tubeLogDet (S + iT)) = det (S + iT)`. -/
theorem exp_tubeLogDet [Fintype n] [DecidableEq n] {S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)}
    (hS : (S : Matrix n n 𝕜).PosDef) :
    exp (tubeLogDet (tubePoint S T)) = (tubePoint S T).det := by
  set S' := toComplex (S : Matrix n n 𝕜)
  set A := S'⁻¹ * toComplex (T : Matrix n n 𝕜)
  have hS' : S'.PosDef := posDef_toComplex hS
  have hdetS := RCLike.pos_iff.1 hS.det_pos
  have hp : aeval A (1 + C I * X) = 1 + I • A := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hZ : tubePoint S T = S' * aeval A (1 + C I * X) := by
    rw [hp, mul_add, mul_one, mul_smul_comm, ← mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS'.det_pos.ne'), one_mul, tubePoint_def]
  have hdet := det_tubePoint_ne_zero hS T
  rw [hZ, det_mul] at hdet
  have hroot (τ : ℂ) (hτ : τ ∈ A.charpoly.roots) : 1 + I * τ ≠ 0 := by
    simpa using eval_ne_zero_of_det_aeval_ne_zero A _ (right_ne_zero_of_mul hdet) hτ
  rw [tubeLogDet_tubePoint, exp_add, exp_multiset_sum, Multiset.map_map, Function.comp_def,
    Multiset.map_congr rfl fun τ hτ ↦ exp_log (hroot τ hτ), ← ofReal_exp, Real.exp_log hdetS.1,
    hZ, det_mul, Matrix.det_aeval_eq_prod_roots_charpoly A, det_toComplex,
    toComplexStarAlgHom_apply, hdetS.2]
  simp

/-- **At real points**: `tubeLogDet (S + i0) = log Δ(S)`, since `S⁻¹ 0 = 0` has only the root `0`
and `log 1 = 0`. -/
theorem tubeLogDet_tubePoint_zero [Fintype n] [DecidableEq n]
    (S : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubeLogDet (tubePoint S 0) = (Real.log (RCLike.re (S : Matrix n n 𝕜).det) : ℂ) := by
  rw [tubeLogDet_tubePoint]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]

end TauCeti.SelfAdjointMatrix
