/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values

/-!
# Quarter turns and translations in the plane

These examples fix the sign and order conventions in the polar product law of
Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.1 (4). A quarter turn in the first factor redirects the second translation,
whereas a quarter turn in the second factor leaves the combined translation unchanged.
-/

open TauCeti TauCeti.MotionGroup Matrix.SpecialOrthogonalGroup Complex
open Real

-- The positive quarter turn takes the first coordinate direction to the second.
example :
    (planeRotation (π / 2) : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (planePoint 0) =
      planePoint (π / 2) := by
  rw [planeRotation_toEuclideanLin_planePoint, zero_add]

example : orthonormalBasisOneI.repr.symm (planePoint (π / 2)) = I := by
  rw [orthonormalBasisOneI_repr_symm_planePoint, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]

-- The two perpendicular unit translations give the diagonal 1 + i.
example : planePolar 1 0 0 * planePolar 1 (π / 2) 0 = planePolar (Real.sqrt 2) (π / 4) 0 := by
  have diagonal : (√2 : ℂ) * cexp (π / 4 * I) = 1 + I := by
    rw [exp_mul_I, Complex.cos_pi_div_four, Complex.sin_pi_div_four]
    have hs : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt two_pos.le
    linear_combination (1 + I) / 2 * hs
  rw [eq_planePolar_iff, orthonormalBasisOneI_repr_symm_planePolar_mul_planePolar_left_toAdd,
    planePolar_mul_planePolar_right]
  simp [exp_pi_div_two_mul_I, diagonal]

-- In the two orders the rotations agree but the translations are 1 + i and 2.
example :
    orthonormalBasisOneI.repr.symm (planePolar 1 0 (π / 2) * planePolar 1 0 0).left.toAdd =
      1 + I ∧
    orthonormalBasisOneI.repr.symm (planePolar 1 0 0 * planePolar 1 0 (π / 2)).left.toAdd =
      2 ∧
    (planePolar 1 0 (π / 2) * planePolar 1 0 0).right = planeRotation (π / 2) ∧
    (planePolar 1 0 0 * planePolar 1 0 (π / 2)).right = planeRotation (π / 2) := by
  simp only [orthonormalBasisOneI_repr_symm_planePolar_mul_planePolar_left_toAdd,
    planePolar_mul_planePolar_right]
  norm_num [exp_pi_div_two_mul_I]

-- Adding translations without rotating the second one gives the wrong answer.
example :
    (planePolar 1 0 (π / 2) * planePolar 1 0 0).left.toAdd ≠
      (planePolar 1 0 (π / 2)).left.toAdd + (planePolar 1 0 0).left.toAdd := by
  intro h
  rw [planePolar_mul_planePolar_left_toAdd, planePolar_left_toAdd, planePolar_left_toAdd] at h
  have he := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
  simp at he
