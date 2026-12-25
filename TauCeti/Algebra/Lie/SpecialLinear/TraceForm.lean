/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The trace pairing of the special linear Lie algebra

Restricting the trace-of-product pairing to trace-zero matrices gives a symmetric bilinear form.
When multiplication by the matrix size is injective, the restriction is nondegenerate.
A scalar correction to each matrix multiplied by the size allows testing against all matrices.

More generally, a matrix `Y` over an `R`-algebra `B` defines a linear function `z ↦ tr (Y z)` on
`sl n R` with values in `B` (`LieAlgebra.SpecialLinear.tracePairing`). When the matrix size is
invertible in `R`, every function `algebraMap R B ∘ φ`, for `φ` in the dual of `sl n R`, arises in
this way from a matrix `Y` of trace zero.
-/

public section

namespace LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix TauCeti

section

variable (K : Type*) [CommRing K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The trace pairing on the special linear Lie algebra, the restriction of
`TauCeti.traceBilinForm`. -/
def traceForm : LinearMap.BilinForm K (sl ι K) :=
  (traceBilinForm K ι).restrict (sl ι K).toSubmodule

/-- Evaluation is the trace of the product. -/
@[simp]
theorem traceForm_apply (X Y : sl ι K) :
    traceForm K ι X Y = trace (X.val * Y.val) := by
  -- `traceBilinForm` is not exposed, so the restriction is not definitionally the trace.
  unfold traceForm
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, traceBilinForm_apply]

/-- The trace form on the special linear Lie algebra is symmetric. -/
theorem traceForm_isSymm : (traceForm K ι).IsSymm := by
  unfold traceForm
  exact (traceBilinForm_isSymm K ι).restrict (sl ι K).toSubmodule

/-- Exchanging the two trace-zero matrices leaves their trace pairing unchanged. -/
theorem traceForm_comm (X Y : sl ι K) :
    traceForm K ι X Y = traceForm K ι Y X :=
  (traceForm_isSymm K ι).eq X Y

end

section

variable (K : Type*) [CommRing K] (ι : Type*) [Fintype ι] [DecidableEq ι]

private theorem eq_zero_of_forall_trace_mul_eq_zero (hcard : IsLeftRegular (Fintype.card ι : K))
    (X : sl ι K)
    (h : ∀ Y : sl ι K, trace (X.val * Y.val) = 0) : X = 0 := by
  refine Subtype.ext (Matrix.ext_iff_trace_mul_right.mpr fun Z => ?_)
  -- The right-hand zero is the zero of `sl`, coerced into the matrices.
  simp only [Submodule.coe_zero, zero_mul, trace_zero]
  have hX : trace X.val = 0 := LieAlgebra.SpecialLinear.mem_sl_iff.mp X.property
  let d : K := Fintype.card ι
  let Y : sl ι K := ⟨d • Z - trace Z • 1, by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_sub, trace_smul, trace_smul, trace_one,
      smul_eq_mul, smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm _ _)⟩
  apply hcard.mul_left_eq_zero_iff.mp
  simpa only [Y, d, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub,
    trace_smul, hX, smul_zero, sub_zero, smul_eq_mul, mul_zero] using h Y

/-- Both radicals of the trace pairing vanish when multiplication by the matrix size is
injective. -/
theorem traceForm_nondegenerate (hcard : IsLeftRegular (Fintype.card ι : K)) :
    (traceForm K ι).Nondegenerate := by
  apply (traceForm_isSymm K ι).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro X h
  exact eq_zero_of_forall_trace_mul_eq_zero K ι hcard X fun Y => by
    simpa only [traceForm_apply] using h Y

end

section TracePairing

variable (R : Type*) {n B : Type*} [CommRing R] [Fintype n] [DecidableEq n] [CommRing B]
  [Algebra R B]

/-- The linear function `z ↦ tr (Y z)` on `sl n R`, with values in an `R`-algebra `B`, attached to a
matrix `Y` over `B`. -/
def tracePairing : Matrix n n B →ₗ[B] sl n R →ₗ[R] B where
  toFun Y :=
    { toFun z := (Y * (z : Matrix n n R).map (algebraMap R B)).trace
      map_add' z w := by simp [Matrix.map_add, mul_add]
      map_smul' r z := by
        simp [Matrix.map_smul' _ _ _ (map_mul (algebraMap R B)), Algebra.smul_def r (trace _)] }
  map_add' Y Z := by ext z; simp [add_mul]
  map_smul' b Y := by ext z; simp

@[simp]
theorem tracePairing_apply (Y : Matrix n n B) (z : sl n R) :
    tracePairing R Y z = (Y * (z : Matrix n n R).map (algebraMap R B)).trace := (rfl)

/-- On trace-zero matrices over `R`, the pairing is the trace form. -/
theorem tracePairing_coe (X : sl n R) : tracePairing R (X : Matrix n n R) = traceForm R n X := by
  ext z
  simp

variable {R}

/-- Pairing with a trace-zero matrix does not see scalar matrices. -/
theorem tracePairing_slProjection [Invertible (Fintype.card n : R)] {Y : Matrix n n B}
    (hY : Y.trace = 0) (A : Matrix n n R) :
    tracePairing R Y (slProjection R n A) = (Y * A.map (algebraMap R B)).trace := by
  simp [coe_slProjection, Matrix.map_sub, mul_sub, hY,
    Matrix.map_smul' _ _ _ (map_mul (algebraMap R B))]

/-- Every linear function on `sl n R`, with values extended to `B`, is the pairing with a trace-zero
matrix. -/
theorem exists_trace_eq_zero_and_tracePairing_eq [Invertible (Fintype.card n : R)]
    (φ : Module.Dual R (sl n R)) :
    ∃ Y : Matrix n n B, Y.trace = 0 ∧ tracePairing R Y = Algebra.linearMap R B ∘ₗ φ := by
  refine ⟨of fun i j ↦ algebraMap R B (φ (slProjection R n (Matrix.single j i 1))), ?_, ?_⟩
  · simp only [trace, diag_apply, of_apply, ← map_sum, sum_single_one, slProjection_one,
      map_zero]
  · ext z : 1
    have hz : z = ∑ a, ∑ b, z.val a b • slProjection R n (Matrix.single a b 1) := by
      conv_lhs => rw [← slProjection_coe z, matrix_eq_sum_single z.val]
      simp [map_sum, ← map_smul, smul_single]
    conv_rhs => rw [hz]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, map_sum, map_smul, Algebra.smul_def,
      tracePairing_apply, trace, diag_apply, Matrix.mul_apply, of_apply, map_apply]
    rw [Finset.sum_comm]
    simp only [mul_comm]

/-- The pairing with a commutator `C * A - A * C` is the derivative of the pairing with `C` in the
direction `A`. -/
theorem tracePairing_commutator (C : Matrix n n B) (A : Matrix n n R) (z : sl n R) :
    tracePairing R (C * A.map (algebraMap R B) - A.map (algebraMap R B) * C) z =
      (C * (⁅A, (z : Matrix n n R)⁆).map (algebraMap R B)).trace := by
  simp [Ring.lie_def, Matrix.map_sub, Matrix.map_mul, mul_sub, mul_assoc,
    trace_mul_comm (A.map (algebraMap R B))]

end TracePairing

end LieAlgebra.SpecialLinear
