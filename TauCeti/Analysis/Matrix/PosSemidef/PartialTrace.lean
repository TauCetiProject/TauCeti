/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Matrix.MoorePenrose
import TauCeti.Analysis.Matrix.PosSemidef.Cone
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The kernel of a positive semidefinite matrix and its partial traces

Let `ρ` be a positive semidefinite matrix on a product index `m × n`, over `ℝ` or `ℂ`, with partial
traces `ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ`. A matrix `X` is annihilated by `ρ_A` exactly when
`X ⊗ₖ 1` is annihilated by `ρ`, and likewise for `ρ_B`. Consequently the kernel of `ρ_A ⊗ₖ ρ_B` is
contained in the kernel of `ρ`: the support of a bipartite state lies in the tensor product of the
supports of its two reduced states.

## Main results

* `Matrix.PosSemidef.mul_kronecker_one_eq_zero_iff`,
  `Matrix.PosSemidef.mul_one_kronecker_eq_zero_iff`: `ρ * (X ⊗ₖ 1) = 0 ↔ ρ_A * X = 0` and
  `ρ * (1 ⊗ₖ X) = 0 ↔ ρ_B * X = 0`.
* `Matrix.PosSemidef.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le`: the kernel of
  `ρ_A ⊗ₖ ρ_B` is contained in the kernel of `ρ`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  equations (5.108)–(5.109) (p. 270).
-/

public section

open scoped ComplexOrder Kronecker

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {ρ : Matrix (m × n) (m × n) 𝕜}

/-- A positive semidefinite `ρ` annihilates `X ⊗ₖ 1` exactly when its partial trace over the second
factor annihilates `X`. -/
theorem PosSemidef.mul_kronecker_one_eq_zero_iff [DecidableEq n] (hρ : ρ.PosSemidef)
    {p : Type*} {X : Matrix m p 𝕜} :
    ρ * (X ⊗ₖ (1 : Matrix n n 𝕜)) = 0 ↔ ρ.partialTraceRight * X = 0 := by
  have col (Z : Matrix m Unit 𝕜) :
      ρ * (Z ⊗ₖ (1 : Matrix n n 𝕜)) = 0 ↔ ρ.partialTraceRight * Z = 0 := by
    rw [← mul_self_mul_conjTranspose_eq_zero Z, ← mul_self_mul_conjTranspose_eq_zero _ ρ,
      ← hρ.re_trace_mul_eq_zero_iff (posSemidef_self_mul_conjTranspose _),
      ← hρ.partialTraceRight.re_trace_mul_eq_zero_iff (posSemidef_self_mul_conjTranspose _),
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      ← trace_partialTraceRight (ρ * _), partialTraceRight_mul_kronecker_one]
  constructor
  · intro h
    ext a j
    exact Matrix.ext_iff.mpr ((col (X.submatrix id (fun _ ↦ j))).mp
      (by ext a ⟨_, b⟩; exact Matrix.ext_iff.mpr h a (j, b))) a ()
  · intro h
    ext a ⟨j, b⟩
    exact Matrix.ext_iff.mpr ((col (X.submatrix id (fun _ ↦ j))).mpr
      (by ext a _; exact Matrix.ext_iff.mpr h a j)) a ((), b)

/-- A positive semidefinite `ρ` annihilates `1 ⊗ₖ X` exactly when its partial trace over the first
factor annihilates `X`. -/
theorem PosSemidef.mul_one_kronecker_eq_zero_iff [DecidableEq m] (hρ : ρ.PosSemidef)
    {p : Type*} {X : Matrix n p 𝕜} :
    ρ * ((1 : Matrix m m 𝕜) ⊗ₖ X) = 0 ↔ ρ.partialTraceLeft * X = 0 := by
  have col (Z : Matrix n Unit 𝕜) :
      ρ * ((1 : Matrix m m 𝕜) ⊗ₖ Z) = 0 ↔ ρ.partialTraceLeft * Z = 0 := by
    rw [← mul_self_mul_conjTranspose_eq_zero Z, ← mul_self_mul_conjTranspose_eq_zero _ ρ,
      ← hρ.re_trace_mul_eq_zero_iff (posSemidef_self_mul_conjTranspose _),
      ← hρ.partialTraceLeft.re_trace_mul_eq_zero_iff (posSemidef_self_mul_conjTranspose _),
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      ← trace_partialTraceLeft (ρ * _), partialTraceLeft_mul_one_kronecker]
  constructor
  · intro h
    ext a j
    exact Matrix.ext_iff.mpr ((col (X.submatrix id (fun _ ↦ j))).mp
      (by ext a ⟨b, _⟩; exact Matrix.ext_iff.mpr h a (b, j))) a ()
  · intro h
    ext a ⟨b, j⟩
    exact Matrix.ext_iff.mpr ((col (X.submatrix id (fun _ ↦ j))).mpr
      (by ext a _; exact Matrix.ext_iff.mpr h a j)) a (b, ())

/-- The kernel of the Kronecker product of the two partial traces of a positive semidefinite `ρ` is
contained in the kernel of `ρ`. -/
theorem PosSemidef.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le
    (hρ : ρ.PosSemidef) :
    LinearMap.ker (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).mulVecLin ≤
      LinearMap.ker ρ.mulVecLin := by
  classical
  set A := ρ.partialTraceRight
  set B := ρ.partialTraceLeft
  -- Since `A * A⁺ * A = A`, the factor `A⁺ * A` acts as the identity on the right of `ρ`.
  have hA : ρ * ((A.moorePenroseInverse * A) ⊗ₖ (1 : Matrix n n 𝕜)) = ρ := by
    have h := hρ.mul_kronecker_one_eq_zero_iff
      (X := 1 - A.moorePenroseInverse * A) |>.2
      (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_moorePenroseInverse_mul_self,
        Matrix.mul_one, sub_self])
    rw [← add_zero (ρ * _), ← h, ← Matrix.mul_add, ← add_kronecker, add_sub_cancel,
      one_kronecker_one, Matrix.mul_one]
  have hB : ρ * ((1 : Matrix m m 𝕜) ⊗ₖ (B.moorePenroseInverse * B)) = ρ := by
    have h := hρ.mul_one_kronecker_eq_zero_iff
      (X := 1 - B.moorePenroseInverse * B) |>.2
      (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, mul_moorePenroseInverse_mul_self,
        Matrix.mul_one, sub_self])
    rw [← add_zero (ρ * _), ← h, ← Matrix.mul_add, ← kronecker_add, add_sub_cancel,
      one_kronecker_one, Matrix.mul_one]
  have hAB : ρ * (A.moorePenroseInverse ⊗ₖ B.moorePenroseInverse) * (A ⊗ₖ B) = ρ := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, kronecker_eq_kronecker_one_mul_one_kronecker,
      ← Matrix.mul_assoc, hA, hB]
  rw [← hAB, mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp _ _

end Matrix
