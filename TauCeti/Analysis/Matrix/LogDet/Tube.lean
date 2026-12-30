/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.Analysis.Matrix.SelfAdjoint
public import TauCeti.Analysis.Matrix.ToComplex
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# The logarithm of the determinant on the tube over the positive definite cone

For `𝕜 = ℝ` or `ℂ`, a self-adjoint matrix `X` over `𝕜` is read as a complex matrix through the
entrywise embedding `z ↦ Re z + i Im z` (`Matrix.toComplex`, from
`TauCeti.Analysis.Matrix.ToComplex`), and two
self-adjoint matrices `S`, `T` give the point `S + iT` of the complexification
(`TauCeti.SelfAdjointMatrix.tubePoint`). The tube over the cone of positive definite matrices
consists of the points `S + iT` with `S` positive definite.

The function `Matrix.tubeLogDet` recovers `S = (Z + Zᴴ)/2` and
`T = (Z - Zᴴ)/(2i)` from a complex matrix `Z`, and is `log Δ(S) + Σ_τ log (1 + iτ)` over the
characteristic roots `τ` of `S⁻¹ T`, counted with multiplicity, with the real logarithm of the
real part of `det S` and the principal complex logarithm. On the tube it is a logarithm of the
determinant: `exp (tubeLogDet (S + iT)) = det (S + iT)`. Indeed `S + iT = S (1 + i S⁻¹ T)`, the
determinant of `1 + i S⁻¹ T` is the product of the `1 + iτ`, and these are nonzero because a tube
point is strictly accretive, hence invertible. At `T = 0` it is the real logarithm `log Δ(S)`.

## Main definitions

* `TauCeti.SelfAdjointMatrix.tubePoint`: the point `S + iT`.
* `Matrix.tubeLogDet`: `log Δ(S) + Σ_τ log (1 + iτ)`.

## Main results

* `TauCeti.SelfAdjointMatrix.trace_tubePoint_mul_toComplex` splits the trace pairing with
  `S + iT` into real Frobenius pairings with `S` and `T`.
* `TauCeti.SelfAdjointMatrix.isStrictlyAccretive_tubePoint`,
  `TauCeti.SelfAdjointMatrix.det_tubePoint_ne_zero`: a tube point is strictly accretive, so its
  determinant does not vanish.
* `Matrix.IsStrictlyAccretive.exp_tubeLogDet`: exponentiating the logarithm recovers the determinant
  of any strictly accretive matrix.
* `Matrix.IsHermitian.tubeLogDet_eq`: on Hermitian matrices it reduces to a real logarithm.
* `TauCeti.SelfAdjointMatrix.exp_tubeLogDet`: `exp (tubeLogDet (S + iT)) = det (S + iT)`.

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

/-- The point `S + iT` of the complexification of the self-adjoint matrices over `𝕜`. -/
def tubePoint (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) : Matrix n n ℂ :=
  toComplex (S : Matrix n n 𝕜) + I • toComplex (T : Matrix n n 𝕜)

/-- The defining formula of `TauCeti.SelfAdjointMatrix.tubePoint`. -/
theorem tubePoint_def (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubePoint S T = toComplex (S : Matrix n n 𝕜) + I • toComplex (T : Matrix n n 𝕜) :=
  (rfl)

open scoped Matrix.Norms.Frobenius in
/-- The trace pairing at a tube point splits into two real Frobenius pairings. -/
theorem trace_tubePoint_mul_toComplex [Fintype n]
    (S T X : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (tubePoint S T * (X : Matrix n n 𝕜).toComplex).trace =
      (inner ℝ X S : ℂ) + (inner ℝ X T : ℂ) * I := by
  have h (A : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
      ((A : Matrix n n 𝕜).toComplex *
        (X : Matrix n n 𝕜).toComplex).trace = (inner ℝ X A : ℂ) := by
    have him : RCLike.im ((A : Matrix n n 𝕜) * X).trace = 0 := by
      rw [RCLike.im_eq_zero_iff_isSelfAdjoint, IsSelfAdjoint, X.property.isHermitian.star_trace_mul,
        A.property.isHermitian.eq]
    rw [← Matrix.toComplex_mul, Matrix.toComplex_def, ← AddMonoidHom.map_trace,
      toComplexStarAlgHom_apply, him, ofReal_zero, zero_mul, add_zero]
    exact congrArg Complex.ofReal (selfAdjoint.inner_eq_rclike_re_trace_mul X A).symm
  rw [tubePoint_def, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    h, h, smul_eq_mul, mul_comm I]

/-- The conjugate transpose of `S + iT` is `S - iT`. -/
theorem conjTranspose_tubePoint (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    (tubePoint S T)ᴴ = toComplex (S : Matrix n n 𝕜) - I • toComplex (T : Matrix n n 𝕜) := by
  simp [tubePoint_def, (Matrix.IsHermitian.toComplex S.property).eq,
    (Matrix.IsHermitian.toComplex T.property).eq, sub_eq_add_neg]

/-- The tube point `S + i0` is `S`, read as a complex matrix. -/
@[simp]
theorem tubePoint_zero_right (S : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubePoint S 0 = toComplex (S : Matrix n n 𝕜) := by
  simp [tubePoint_def]

/-- The sum of a tube point and its adjoint is twice its Hermitian part. -/
theorem tubePoint_add_conjTranspose (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubePoint S T + (tubePoint S T)ᴴ = (2 : ℂ) • (S : Matrix n n 𝕜).toComplex := by
  rw [conjTranspose_tubePoint, tubePoint_def, add_add_sub_cancel, two_smul]

/-- The difference of a tube point and its adjoint is twice its skew-Hermitian part. -/
theorem tubePoint_sub_conjTranspose (S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubePoint S T - (tubePoint S T)ᴴ = (2 * I) • (T : Matrix n n 𝕜).toComplex := by
  rw [conjTranspose_tubePoint, tubePoint_def, add_sub_sub_cancel, mul_smul, two_smul]

/-- **A tube point is strictly accretive**: `Z + Zᴴ = 2S` is positive definite when `S` is. -/
theorem isStrictlyAccretive_tubePoint
    {S : selfAdjoint.submodule ℝ (Matrix n n 𝕜)} (hS : (S : Matrix n n 𝕜).PosDef)
    (T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) : (tubePoint S T).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff_posDef, tubePoint_add_conjTranspose, two_smul, ← two_smul ℝ]
  exact (hS.toComplex).smul two_pos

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
def _root_.Matrix.tubeLogDet [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) : ℂ :=
  let S : Matrix n n ℂ := (2 : ℂ)⁻¹ • (Z + Zᴴ)
  let T : Matrix n n ℂ := (2 * I)⁻¹ • (Z - Zᴴ)
  (Real.log S.det.re : ℂ) + ((S⁻¹ * T).charpoly.roots.map fun τ ↦ log (1 + I * τ)).sum

/-- The defining formula of `Matrix.tubeLogDet`. -/
theorem _root_.Matrix.tubeLogDet_def [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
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
  rw [tubeLogDet_def, tubePoint_add_conjTranspose, tubePoint_sub_conjTranspose,
    inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero),
    Matrix.IsHermitian.det_toComplex S.property, ofReal_re]

/-- The tube logarithm exponentiates to the determinant of any strictly accretive matrix. -/
theorem _root_.Matrix.IsStrictlyAccretive.exp_tubeLogDet [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsStrictlyAccretive) : exp (tubeLogDet Z) = Z.det := by
  let S := (2 : ℂ)⁻¹ • (Z + Zᴴ)
  let T := (2 * I)⁻¹ • (Z - Zᴴ)
  let A := S⁻¹ * T
  have hS : S.PosDef := (isStrictlyAccretive_iff_posDef.mp hZ).smul (by positivity)
  have hdetS := Complex.pos_iff.mp hS.det_pos
  have hST : S + I • T = Z := by
    unfold S T
    rw [_root_.mul_inv_rev, ← smul_smul, smul_inv_smul₀ I_ne_zero]
    module
  have hp : aeval A (1 + C I * X) = 1 + I • A := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hfactor : Z = S * aeval A (1 + C I * X) := by
    simp [hp, A, mul_add, ← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS.det_pos.ne'),
      hST]
  have hdet := hZ.det_ne_zero
  rw [hfactor, det_mul] at hdet
  have hroot (τ : ℂ) (hτ : τ ∈ A.charpoly.roots) : 1 + I * τ ≠ 0 := by
    simpa using eval_ne_zero_of_det_aeval_ne_zero A _ (right_ne_zero_of_mul hdet) hτ
  have hexp : exp (A.charpoly.roots.map fun τ ↦ log (1 + I * τ)).sum =
      (A.charpoly.roots.map fun τ ↦ 1 + I * τ).prod := by
    rw [exp_multiset_sum, Multiset.map_map, Function.comp_def,
      Multiset.map_congr rfl fun τ hτ ↦ exp_log (hroot τ hτ)]
  have hprod : (aeval A (1 + C I * X)).det =
      (A.charpoly.roots.map fun τ ↦ 1 + I * τ).prod := by
    rw [Matrix.det_aeval_eq_prod_roots_charpoly]
    simp
  have hre : (S.det.re : ℂ) = S.det := hS.isHermitian.ofReal_re_det
  rw [tubeLogDet_def, exp_add, hexp, ← ofReal_exp, Real.exp_log hdetS.1, hre, ← hprod, ← det_mul,
    ← hfactor]

/-- **The determinant on the tube**: for `S` positive definite and every `T`,
`exp (tubeLogDet (S + iT)) = det (S + iT)`. -/
theorem exp_tubeLogDet [Fintype n] [DecidableEq n] {S T : selfAdjoint.submodule ℝ (Matrix n n 𝕜)}
    (hS : (S : Matrix n n 𝕜).PosDef) :
    exp (tubeLogDet (tubePoint S T)) = (tubePoint S T).det :=
  (isStrictlyAccretive_tubePoint hS T).exp_tubeLogDet

/-- On a Hermitian matrix the tube logarithm is the real logarithm of the real determinant. -/
theorem _root_.Matrix.IsHermitian.tubeLogDet_eq [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) : tubeLogDet Z = (Real.log Z.det.re : ℂ) := by
  rw [tubeLogDet_def, hZ.eq, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]

/-- On a self-adjoint matrix `S`, read as a complex matrix, `tubeLogDet` is the real logarithm of
`Re (det S)`. Together with `tubePoint_zero_right`, this gives `tubeLogDet (S + i0) = log Δ(S)`
by `simp`. -/
@[simp]
theorem tubeLogDet_toComplex [Fintype n] [DecidableEq n]
    (S : selfAdjoint.submodule ℝ (Matrix n n 𝕜)) :
    tubeLogDet (toComplex (S : Matrix n n 𝕜)) =
      (Real.log (RCLike.re (S : Matrix n n 𝕜).det) : ℂ) := by
  rw [(Matrix.IsHermitian.toComplex S.property).tubeLogDet_eq,
    Matrix.IsHermitian.det_toComplex S.property, ofReal_re]

/-- The tube logarithm of a complex self-adjoint matrix is the real log of its determinant. -/
@[simp]
theorem tubeLogDet_coe [Fintype n] [DecidableEq n]
    (S : selfAdjoint.submodule ℝ (Matrix n n ℂ)) :
    tubeLogDet (S : Matrix n n ℂ) = (Real.log (S : Matrix n n ℂ).det.re : ℂ) :=
  Matrix.IsHermitian.tubeLogDet_eq S.property

/-- The tube logarithm of a real self-adjoint matrix embedded entrywise in ℂ is the real
logarithm of its determinant. -/
@[simp]
theorem tubeLogDet_map_ofReal [Fintype n] [DecidableEq n]
    (S : selfAdjoint.submodule ℝ (Matrix n n ℝ)) :
    tubeLogDet ((S : Matrix n n ℝ).map Complex.ofReal) =
      (Real.log (S : Matrix n n ℝ).det : ℂ) := by
  simpa using tubeLogDet_toComplex S

end TauCeti.SelfAdjointMatrix
