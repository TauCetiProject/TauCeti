/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.Matrix.Trace.Duality
import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# The trace pairing of the special linear Lie algebra

Restricting the trace-of-product pairing to trace-zero matrices gives a symmetric bilinear form.
When multiplication by the matrix size is injective, the restriction is nondegenerate.
A scalar correction to each matrix multiplied by the size allows testing against all matrices.

More generally, a matrix `Y` over an `R`-algebra `B` defines a linear function `z ↦ tr (Y z)` on
`sl n R` with values in `B` (`LieAlgebra.SpecialLinear.tracePairing`). When the matrix size is
invertible in `R`, every such function arises in this way from a matrix `Y` of trace zero. For
`B = R` this makes the trace form an equivalence of Lie modules between `sl n R` and its dual
(`LieAlgebra.SpecialLinear.traceDuality`).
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

/-- The trace form on the special linear Lie algebra is invariant. -/
theorem traceForm_lieInvariant : (traceForm K ι).lieInvariant (sl ι K) := fun X Y Z ↦ by
  simpa [traceBilinForm_apply] using traceBilinForm_lieInvariant K ι X.val Y.val Z.val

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
matrix `Y` over `B`: the restriction of `Matrix.tracePairing` to trace-zero matrices. -/
def tracePairing : Matrix n n B →ₗ[B] sl n R →ₗ[R] B :=
  LinearMap.lcomp B B ((sl n R).incl : sl n R →ₗ[R] Matrix n n R) ∘ₗ Matrix.tracePairing R

@[simp]
theorem tracePairing_apply (Y : Matrix n n B) (z : sl n R) :
    tracePairing R Y z = (Y * (z : Matrix n n R).map (algebraMap R B)).trace := by
  simp [tracePairing]

/-- On trace-zero matrices over `R`, the pairing is the trace form. -/
theorem tracePairing_coe (X : sl n R) : tracePairing R (X : Matrix n n R) = traceForm R n X := by
  ext z
  simp

variable {R}

/-- Pairing with a trace-zero matrix does not see scalar matrices. -/
theorem tracePairing_slProjection [Invertible (Fintype.card n : R)] {Y : Matrix n n B}
    (hY : Y.trace = 0) (A : Matrix n n R) :
    tracePairing R Y (slProjection R n A) = (Y * A.map (algebraMap R B)).trace := by
  simp [Matrix.map_sub, mul_sub, hY,
    Matrix.map_smul' _ _ _ (map_mul (algebraMap R B))]

/-- Every linear function on `sl n R` with values in `B` is the pairing with a trace-zero matrix. -/
theorem exists_trace_eq_zero_and_tracePairing_eq [Invertible (Fintype.card n : R)]
    (ψ : sl n R →ₗ[R] B) : ∃ Y : Matrix n n B, Y.trace = 0 ∧ tracePairing R Y = ψ := by
  -- Extend `ψ` to all matrices by the projection to the trace-zero part.
  obtain ⟨Y, hY, -⟩ := (ψ ∘ₗ (slProjection R n).toLinearMap).existsUnique_tracePairing_eq
  refine ⟨Y, by simpa using LinearMap.congr_fun hY 1, LinearMap.ext fun z ↦ ?_⟩
  simpa using LinearMap.congr_fun hY z

/-- The pairing with a commutator `C * A - A * C` is the pairing with `C` precomposed with the
bracket by `A`: `tr ((C * A - A * C) * z) = tr (C * ⁅A, z⁆)`. -/
theorem tracePairing_commutator (C : Matrix n n B) (A : Matrix n n R) (z : sl n R) :
    tracePairing R (C * A.map (algebraMap R B) - A.map (algebraMap R B) * C) z =
      (C * (⁅A, (z : Matrix n n R)⁆).map (algebraMap R B)).trace := by
  simpa only [tracePairing_apply, Matrix.tracePairing_apply, Ring.lie_def] using
    Matrix.tracePairing_commutator C A z.val

end TracePairing

section TraceDuality

variable (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : R)]

/-- **The trace duality** of `sl n R`, for the matrix size invertible in `R`: the equivalence
`X ↦ (Y ↦ tr (X Y))` of the adjoint module with the coadjoint module. -/
noncomputable def traceDuality : sl n R ≃ₗ⁅R, sl n R⁆ Module.Dual R (sl n R) where
  __ := LinearEquiv.ofBijective (traceForm R n) <| by
    refine ⟨LinearMap.ker_eq_bot.1 <| LinearMap.separatingLeft_iff_ker_eq_bot.1
      (traceForm_nondegenerate R n (isUnit_of_invertible _).isRegular.left).1, fun ψ ↦ ?_⟩
    obtain ⟨Y, hY, hψ⟩ := exists_trace_eq_zero_and_tracePairing_eq ψ
    exact ⟨⟨Y, mem_sl_iff.2 hY⟩, by rw [← hψ, ← tracePairing_coe]⟩
  map_lie' {X Y} := LinearMap.BilinForm.map_lie_of_lieInvariant (traceForm_lieInvariant R n) X Y

variable {R n}

/-- The trace duality sends `X` to the linear form `Y ↦ tr (X Y)`. -/
@[simp]
theorem traceDuality_apply (X Y : sl n R) :
    traceDuality R n X Y = (X.val * Y.val).trace :=
  -- `traceDuality` is by definition the trace form as a linear map
  traceForm_apply R n X Y

/-- The inverse of the trace duality sends a linear form `φ` to the `X` with `tr (X Y) = φ Y` for
all `Y`. -/
@[simp]
theorem trace_traceDuality_symm_mul (φ : Module.Dual R (sl n R)) (Y : sl n R) :
    (((traceDuality R n).symm φ).val * Y.val).trace = φ Y := by
  rw [← traceDuality_apply, LieModuleEquiv.apply_symm_apply]

end TraceDuality

end LieAlgebra.SpecialLinear
