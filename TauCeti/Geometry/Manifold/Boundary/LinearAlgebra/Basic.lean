/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# The coordinate-zero outward-first orientation

This module defines the outward-first orientation of the coordinate-zero hyperplane and
its elementary sign laws, including dimension zero. Both the general coordinate-face
calculations and their half-space specializations use this convention.
-/

public section

noncomputable section

namespace Orientation

open Classical in
/-- The outward-first orientation on the coordinate-zero boundary of an oriented half-space. -/
def halfSpaceBoundaryOrientation {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) :
    Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
  if o = (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation then
    -(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  else (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation

/-- The standard positive ambient basis induces the negative standard boundary orientation,
including in dimension zero. -/
@[simp]
theorem halfSpaceBoundaryOrientation_basisFun (n : ℕ) :
    halfSpaceBoundaryOrientation (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
      -(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation := by
  simp only [halfSpaceBoundaryOrientation, ↓reduceIte]

/-- Reversing the ambient model orientation reverses its boundary orientation. -/
@[simp]
theorem halfSpaceBoundaryOrientation_neg {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) :
    halfSpaceBoundaryOrientation (-o) = -halfSpaceBoundaryOrientation o := by
  classical
  let e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
  let f := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  have heq : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation = e := rfl
  have he : - -e = e := _root_.neg_neg e
  have hf : - -f = f := _root_.neg_neg f
  have hn : -e ≠ e := (Module.Ray.ne_neg_self e).symm
  rcases Orientation.eq_or_eq_neg o e (by simp) with h | h
  · simp only [halfSpaceBoundaryOrientation, h, heq,
      hn, ↓reduceIte]
    exact hf.symm
  · simp only [halfSpaceBoundaryOrientation, h, heq,
      he, hn, ↓reduceIte]

/-- The actual half-space boundary orientation changes the relative standard-basis sign by
minus one in every dimension, including dimension zero. -/
theorem signBasis_halfSpaceBoundaryOrientation {n : ℕ}
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) :
    Orientation.signBasis (halfSpaceBoundaryOrientation o)
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis =
      -Orientation.signBasis o (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis := by
  rcases (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation_eq_or_eq_neg o with h | h
  · rw [h]
    simp
  · rw [h]
    simp only [halfSpaceBoundaryOrientation_neg, halfSpaceBoundaryOrientation_basisFun,
      Orientation.signBasis_neg, Orientation.signBasis_orientation]

end Orientation
