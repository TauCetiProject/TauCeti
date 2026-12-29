/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.Transfer.Basic
import Mathlib.RingTheory.Complex
import TauCeti.Analysis.Complex.Euclidean.DotProduct
import TauCeti.Analysis.Complex.Euclidean.Matrix
import all TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Matrix

/-!
# Trace transfer from `ℂ` to `ℝ` in real coordinates

The trace transfer to `ℝ` of a complex quadratic form `Q` is `2 Re ∘ Q`. Multiplication by `i`
negates it, so its two indices of inertia agree (`QuadraticMap.sigNeg_traceTransfer_complex`).

For a form on `ℂ^ι`, `QuadraticMap.realTraceTransfer` is the trace transfer read in the real and
imaginary coordinates `TauCeti.complexToRealPi`, a real quadratic form on `ℝ^(ι ⊕ ι)`. If `A` and
`B` are the Gram matrices of the polar forms of `Q` and of `Q.realTraceTransfer`, then `B` sends the
coordinates of `y` to those of `2 conj (A y)`, and `|det B|^{1/2} = 2 ^ n |det A|`.

## Main definitions

* `QuadraticMap.realTraceTransfer`: the trace transfer of a form on `ℂ^ι` in real coordinates.

## Main results

* `QuadraticMap.sigNeg_traceTransfer_complex`, `QuadraticMap.sigNeg_realTraceTransfer`: the two
  indices of inertia agree.
* `QuadraticMap.toMatrix'_realTraceTransfer_mulVec`, `QuadraticMap.toMatrix'_realTraceTransfer`: the
  Gram matrix of the polar form.
* `QuadraticMap.sqrt_abs_det_toMatrix'_realTraceTransfer`: its determinant.
* `QuadraticMap.nondegenerate_polarBilin_realTraceTransfer_iff`: the polar form is nondegenerate
  exactly when that of `Q` is.
-/

public section

open Matrix TauCeti

namespace QuadraticMap

/-- Multiplication by `i` negates the trace transfer to `ℝ` of a complex quadratic form, so its two
indices of inertia agree. -/
theorem sigNeg_traceTransfer_complex {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (Q : QuadraticForm ℂ V) :
    sigNeg (Q.traceTransfer ℝ) = sigPos (Q.traceTransfer ℝ) :=
  QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg _
    ((LinearEquiv.smulOfNeZero ℂ V Complex.I Complex.I_ne_zero).restrictScalars ℝ) fun v ↦ by
      simp [QuadraticMap.map_smul, Algebra.trace_complex_apply]

variable {ι : Type*}

/-- The trace transfer `Tr_{ℂ/ℝ} ∘ Q = 2 Re ∘ Q` of a complex quadratic form on `ℂ^ι`, in the real
and imaginary coordinates `TauCeti.complexToRealPi`. -/
noncomputable def realTraceTransfer (Q : QuadraticForm ℂ (ι → ℂ)) :
    QuadraticForm ℝ (ι ⊕ ι → ℝ) :=
  (Q.traceTransfer ℝ).comp (complexToRealPi ι).symm.toLinearMap

/-- Unfolding `QuadraticMap.realTraceTransfer`: it is the pullback of the trace transfer along the
inverse of `TauCeti.complexToRealPi`. -/
theorem realTraceTransfer_def (Q : QuadraticForm ℂ (ι → ℂ)) :
    Q.realTraceTransfer = (Q.traceTransfer ℝ).comp (complexToRealPi ι).symm.toLinearMap :=
  (rfl)

/-- The trace transfer in real coordinates is `2 Re ∘ Q` on the recombined complex vector. -/
theorem realTraceTransfer_apply (Q : QuadraticForm ℂ (ι → ℂ)) (v : ι ⊕ ι → ℝ) :
    Q.realTraceTransfer v = 2 * (Q ((complexToRealPi ι).symm v)).re := by
  simp [realTraceTransfer, Algebra.trace_complex_apply]

/-- The trace transfer in real coordinates, at the coordinates of `z`, is `2 Re (Q z)`. -/
@[simp]
theorem realTraceTransfer_complexToRealPi (Q : QuadraticForm ℂ (ι → ℂ)) (z : ι → ℂ) :
    Q.realTraceTransfer (complexToRealPi ι z) = 2 * (Q z).re := by
  rw [realTraceTransfer_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The real coordinates `TauCeti.complexToRealPi` are an isometry from the trace transfer to its
form in real coordinates. -/
theorem equivalent_traceTransfer_realTraceTransfer (Q : QuadraticForm ℂ (ι → ℂ)) :
    (Q.traceTransfer ℝ).Equivalent Q.realTraceTransfer :=
  ⟨isometryEquivOfCompLinearEquiv _ (complexToRealPi ι).symm.toLinearEquiv⟩

/-- The two indices of inertia of the trace transfer in real coordinates agree. -/
theorem sigNeg_realTraceTransfer (Q : QuadraticForm ℂ (ι → ℂ)) :
    sigNeg Q.realTraceTransfer = sigPos Q.realTraceTransfer := by
  have h := Q.equivalent_traceTransfer_realTraceTransfer
  rw [← h.sigNeg_eq, ← h.sigPos_eq, sigNeg_traceTransfer_complex]

/-- The polar form of the trace transfer in real coordinates is nondegenerate exactly when the polar
form of `Q` is. -/
@[simp]
theorem nondegenerate_polarBilin_realTraceTransfer_iff {Q : QuadraticForm ℂ (ι → ℂ)} :
    (polarBilin Q.realTraceTransfer).Nondegenerate ↔ (polarBilin Q).Nondegenerate := by
  rw [nondegenerate_polar_iff, nondegenerate_polar_iff,
    ← Q.nondegenerate_traceTransfer_iff (K := ℝ)]
  exact Q.equivalent_traceTransfer_realTraceTransfer.some.nondegenerate_iff.symm

variable [Fintype ι] [DecidableEq ι]

/-- The Gram matrix `B` of the polar form of the trace transfer in real coordinates satisfies
`B y = 2 conj (A y)`, for `A` the Gram matrix of the polar form of `Q`. -/
theorem toMatrix'_realTraceTransfer_mulVec (Q : QuadraticForm ℂ (ι → ℂ)) (y : ι → ℂ) :
    LinearMap.BilinForm.toMatrix' (polarBilin Q.realTraceTransfer) *ᵥ complexToRealPi ι y =
      (2 : ℝ) • complexToRealPi ι
        (star (LinearMap.BilinForm.toMatrix' (polarBilin Q) *ᵥ y)) := by
  refine dotProduct_eq _ _ fun x ↦ ?_
  obtain ⟨z, rfl⟩ := (complexToRealPi ι).surjective x
  have h : polar Q.realTraceTransfer (complexToRealPi ι z) (complexToRealPi ι y) =
      polar (Q.traceTransfer ℝ) z y :=
    (isometryEquivOfCompLinearEquiv (Q.traceTransfer ℝ)
      (complexToRealPi ι).symm.toLinearEquiv).polar_apply z y
  rw [dotProduct_comm, ← polar_eq_dotProduct_toMatrix'_mulVec, h, smul_dotProduct,
    complexToRealPi_dotProduct, star_star, dotProduct_comm _ z,
    ← polar_eq_dotProduct_toMatrix'_mulVec, traceTransfer_eq_scharlauTransfer,
    polar_scharlauTransfer, Algebra.trace_complex_apply, smul_eq_mul]

/-- The Gram matrix of the polar form of the trace transfer in real coordinates is twice the
realification of that of `Q`, with the signs of the imaginary rows reversed. -/
theorem toMatrix'_realTraceTransfer (Q : QuadraticForm ℂ (ι → ℂ)) :
    LinearMap.BilinForm.toMatrix' (polarBilin Q.realTraceTransfer) =
      (2 : ℝ) • (realifyReflection ι *
        (LinearMap.BilinForm.toMatrix' (polarBilin Q)).realify) := by
  refine Matrix.mulVec_injective (funext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := (complexToRealPi ι).surjective x
  rw [toMatrix'_realTraceTransfer_mulVec, smul_mulVec, ← mulVec_mulVec, ← complexToRealPi_mulVec,
    realifyReflection, fromBlocks_mulVec]
  congr 1
  ext (i | i) <;> simp [neg_mulVec]

/-- `|det B|^{1/2} = 2 ^ n |det A|` for the Gram matrices `B` of the polar form of the trace
transfer in real coordinates and `A` of the polar form of `Q`. -/
theorem sqrt_abs_det_toMatrix'_realTraceTransfer (Q : QuadraticForm ℂ (ι → ℂ)) :
    √|(LinearMap.BilinForm.toMatrix' (polarBilin Q.realTraceTransfer)).det| =
      2 ^ Fintype.card ι * ‖(LinearMap.BilinForm.toMatrix' (polarBilin Q)).det‖ := by
  have hJ : |(realifyReflection ι).det| = 1 := by
    simp [realifyReflection, det_fromBlocks_zero₂₁, det_neg]
  rw [toMatrix'_realTraceTransfer, det_smul, det_mul, det_realify, abs_mul, abs_mul, hJ, one_mul,
    Fintype.card_sum]
  rw [show |(2 : ℝ) ^ (Fintype.card ι + Fintype.card ι)| *
      |RCLike.normSq (LinearMap.BilinForm.toMatrix' (polarBilin Q)).det| =
      (2 ^ Fintype.card ι * ‖(LinearMap.BilinForm.toMatrix' (polarBilin Q)).det‖) ^ 2 by
    rw [RCLike.normSq_eq_def', abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring]
  exact Real.sqrt_sq (by positivity)

end QuadraticMap
