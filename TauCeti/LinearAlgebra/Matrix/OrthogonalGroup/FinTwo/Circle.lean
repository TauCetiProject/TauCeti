/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo

/-!
# The rotations of `O(2)` as the circle group

The rotation `!![x, y; -y, x]` of phase `x + iy` is a continuous homomorphism from the circle
group `S¹` to `O(2)`, whose image is the group of rotations, the elements of determinant `1`.

## Main definitions

* `TauCeti.circleRotation`: the homomorphism `S¹ →* O(2)`, `z ↦ r_{arg z}`.

## Main results

* `TauCeti.coe_circleRotation`: the matrix of `circleRotation z` is `!![x, y; -y, x]`,
  `z = x + iy`.
* `TauCeti.continuous_circleRotation`: `circleRotation` is continuous.
* `TauCeti.exists_circleRotation_eq`: every rotation is `circleRotation z` for its phase `z`.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti

/-- The rotation `!![x, y; -y, x]` of phase `x + iy`, as a homomorphism `S¹ → O(2)`. -/
def circleRotation : Circle →* orthogonalGroup (Fin 2) ℝ where
  toFun z := orthogonalRotation (arg z)
  map_one' := by simp
  map_mul' z w := by
    rw [← orthogonalRotation_add]
    have h := Circle.exp_arg (z * w)
    have h' : Circle.exp (arg z + arg w) = z * w := by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans h'.symm)
    rw [hm]
    refine Subtype.ext ?_
    simp

/-- The rotation of phase `z` is the rotation by the angle `arg z`. -/
@[simp]
theorem circleRotation_apply (z : Circle) : circleRotation z = orthogonalRotation (arg z) := by
  rfl

/-- The matrix of the rotation of phase `z = x + iy` is `!![x, y; -y, x]`. -/
theorem coe_circleRotation (z : Circle) :
    (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] := by
  rw [circleRotation_apply, coe_orthogonalRotation]
  have hz := Circle.norm_coe z
  rw [Complex.cos_arg (Circle.coe_ne_zero z), Complex.sin_arg, hz, div_one, div_one]

/-- The rotation of phase `z` depends continuously on `z`. -/
theorem continuous_circleRotation : Continuous circleRotation := by
  refine continuous_induced_rng.2 ?_
  refine continuous_matrix fun i j ↦ ?_
  simp only [Function.comp_apply, coe_circleRotation]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one] <;> fun_prop

/-- Every rotation comes from the circle: it is the rotation of phase its phase. -/
theorem exists_circleRotation_eq {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) :
    ∃ z : Circle, (z : ℂ) = orthogonalPhase g ∧ circleRotation z = g := by
  obtain ⟨z, hzg⟩ : ∃ z : Circle, (z : ℂ) = orthogonalPhase g :=
    ⟨⟨orthogonalPhase g, mem_sphere_zero_iff_norm.2 (norm_orthogonalPhase g)⟩, rfl⟩
  refine ⟨z, hzg, Subtype.ext ?_⟩
  rw [coe_circleRotation, hzg]
  have h01 := apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg
  have h11 := apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orthogonalPhase_def, h01, h11]

end TauCeti
