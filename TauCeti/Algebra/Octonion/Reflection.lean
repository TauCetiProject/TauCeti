/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Reflections in imaginary octonions

Left multiplication lifts the negative of a reflection of the imaginary submodule to
the full octonion algebra. The reflection identity only requires that the reflecting
vector have invertible norm.
-/

public section

namespace TauCeti.Octonion

variable {R : Type*} [CommRing R]

/-- The polar form of the restricted norm is nondegenerate when two is invertible. -/
theorem nondegenerate_polarBilin_restrict_imaginary [Invertible (2 : R)] :
    ((normQuadraticForm R).restrict (imaginary R)).polarBilin.Nondegenerate := by
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isRefl_polarBilin _), QuadraticMap.polarBilin_restrict]
  exact separatingLeft_polarBilin_restrict_imaginary

/-- Left multiplication by an imaginary octonion of invertible norm intertwines
multiplication by `x` with multiplication by its negative reflection. -/
theorem mul_mul_eq_neg_reflection_mul (u x : imaginary R)
    [Invertible ((normQuadraticForm R).restrict (imaginary R) u)] (y : Octonion R) :
    (u : Octonion R) * (x * y) =
      (↑(-QuadraticMap.reflection ((normQuadraticForm R).restrict (imaginary R)) u x) :
        Octonion R) * (u * y) := by
  have h := conj_mul_mul_add_conj_mul_mul (u : Octonion R) x y
  have hu := mem_imaginary_iff_conj_eq_neg.mp u.property
  rw [hu, mem_imaginary_iff_conj_eq_neg.mp x.property, neg_mul, neg_mul] at h
  have hsq := conj_mul_mul (u : Octonion R) y
  rw [hu, neg_mul, neg_eq_iff_eq_neg] at hsq
  have hp : QuadraticMap.polar ((normQuadraticForm R).restrict (imaginary R)) u x =
      QuadraticMap.polar (normQuadraticForm R) u x := by simp [QuadraticMap.polar]
  have hc (a : R) : (⅟((normQuadraticForm R).restrict (imaginary R) u) * a) *
      norm (u : Octonion R) = a := by
    rw [← normQuadraticForm_apply, ← QuadraticMap.restrict_apply (normQuadraticForm R)
      (imaginary R) u, mul_right_comm, invOf_mul_self, one_mul]
  simp only [QuadraticMap.reflection_apply, Submodule.coe_neg, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, neg_mul, sub_mul, smul_mul_assoc, hsq, smul_neg, smul_smul,
    hc, hp]
  linear_combination (norm := module) -h

end TauCeti.Octonion
