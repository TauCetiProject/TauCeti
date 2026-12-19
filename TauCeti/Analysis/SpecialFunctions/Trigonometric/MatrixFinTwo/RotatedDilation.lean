/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

/-!
# Rotated dilations and their commutators

The off-diagonal entries of the rotated dilation specialize
`Matrix.SpecialLinearGroup.trace_commutatorElement_dilation` to the
formula `Matrix.SpecialLinearGroup.trace_commutatorElement_dilation_rotation`. Right
multiplication by a dilation also leaves the conjugated dilation unchanged
(`Matrix.ProjectiveSpecialLinearGroup.conj_dilation_mul_dilation`).

These matrix calculations are used in PaperLib's CollarInequality.lean under Apache 2.0.
[Public adaptation](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/PaperLib/Geometry/Hyperbolic/CollarInequality.lean#L471-L512),
[original file](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/PaperLib/Geometry/Hyperbolic/CollarInequality.lean).
-/

public section

open scoped MatrixGroups commutatorElement

namespace Matrix.SpecialLinearGroup

/-- The trace of the commutator of a dilation with a rotated dilation is given by the
square of the product of the two half-shift hyperbolic sines and the sine of twice the
rotation parameter. -/
theorem trace_commutatorElement_dilation_rotation (s t φ : ℝ) :
    Matrix.trace (↑⁅dilation s, rotation φ * dilation t * (rotation φ)⁻¹⁆ :
      Matrix (Fin 2) (Fin 2) ℝ) =
      2 - 4 * (Real.sinh (s / 2) * Real.sinh (t / 2) * Real.sin (2 * φ)) ^ 2 := by
  rw [trace_commutatorElement_dilation, conj_dilation_apply_zero_one,
    conj_dilation_apply_one_zero, Real.sin_two_mul, Real.sinh_eq, Real.sinh_eq]
  simp only [coe_rotation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

open Matrix.SpecialLinearGroup (dilation dilation_add)

/-- Right multiplication of the frame by a dilation leaves the conjugate of any dilation
unchanged. -/
theorem conj_dilation_mul_dilation (p : PSL(2, ℝ)) (s t : ℝ) :
    (p * ↑(dilation t)) * ↑(dilation s) * (p * ↑(dilation t))⁻¹ =
      p * ↑(dilation s) * p⁻¹ := by
  have h : Commute (↑(dilation t) : PSL(2, ℝ)) ↑(dilation s) := by
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← dilation_add, ← dilation_add, add_comm t s]
  calc
    _ = p * ((↑(dilation t) : PSL(2, ℝ)) * ↑(dilation s) *
        (↑(dilation t) : PSL(2, ℝ))⁻¹) * p⁻¹ := by group
    _ = _ := by rw [h.eq]; group

end Matrix.ProjectiveSpecialLinearGroup
