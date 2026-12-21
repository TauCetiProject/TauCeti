/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Gradient.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quadratic energies of classical gradients

`ContinuousLinearMap.classicalGradMatrix_sin_smul_add_cos_smul_self` adds the energies of
a differentiable map modulated by the sine and cosine of a linear phase. The mixed terms
cancel, leaving the original energy and the energy of a matrix of rank at most one.
No symmetry is required.
-/

public section

open TauCeti

/-- For a map differentiable at `y`, adding the gradient energies of its sine and cosine
modulations by a linear phase `L` cancels the mixed terms for any continuous bilinear map. -/
theorem ContinuousLinearMap.classicalGradMatrix_sin_smul_add_cos_smul_self
    {ι κ E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℝ ι → κ → ℝ}
    (B : (κ × ι → ℝ) →L[ℝ] (κ × ι → ℝ) →L[ℝ] E)
    {y : EuclideanSpace ℝ ι} (hφ : DifferentiableAt ℝ φ y)
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    B (classicalGradMatrix ((fun z ↦ Real.sin (L z)) • φ) y)
        (classicalGradMatrix ((fun z ↦ Real.sin (L z)) • φ) y) +
      B (classicalGradMatrix ((fun z ↦ Real.cos (L z)) • φ) y)
        (classicalGradMatrix ((fun z ↦ Real.cos (L z)) • φ) y) =
      B (classicalGradMatrix φ y) (classicalGradMatrix φ y) +
        B (fun q ↦ φ y q.1 * L (EuclideanSpace.basisFun ι ℝ q.2))
          (fun q ↦ φ y q.1 * L (EuclideanSpace.basisFun ι ℝ q.2)) := by
  generalize hR : (fun q : κ × ι ↦ φ y q.1 * L (EuclideanSpace.basisFun ι ℝ q.2)) = R
  have grad {g : EuclideanSpace ℝ ι → ℝ} (hg : DifferentiableAt ℝ g y)
      {d : ℝ} (hd : fderiv ℝ g y = d • L) :
      classicalGradMatrix (g • φ) y = g y • classicalGradMatrix φ y + d • R := by
    rw [hg.classicalGradMatrix_smul hφ, hd, ← hR]
    ext
    simp only [Pi.add_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
    ring
  have ds := fderiv_sin (L.differentiableAt (x := y))
  have dc := fderiv_cos (L.differentiableAt (x := y))
  rw [L.fderiv] at ds dc
  rw [grad L.differentiableAt.sin ds, grad L.differentiableAt.cos dc]
  simp only [map_add, map_smul, add_apply, smul_apply]
  linear_combination (norm := module) Real.sin_sq_add_cos_sq (L y) •
    (B (classicalGradMatrix φ y) (classicalGradMatrix φ y) + B R R)
