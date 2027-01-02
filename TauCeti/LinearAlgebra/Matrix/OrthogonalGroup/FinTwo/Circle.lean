/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The rotations of `O(2)` as the circle group

The rotation `!![x, y; -y, x]` of phase `x + iy` is a continuous homomorphism from the circle
group `S¹` to `O(2)`, and to `SL(2, ℝ)`, whose image is the group of rotations, the elements of
determinant `1` of `O(2)`.

## Main definitions

* `TauCeti.circleRotation`: the homomorphism `S¹ →* O(2)`, `z ↦ r_{arg z}`.
* `TauCeti.circleRotationSL`: the same homomorphism with values in `SL(2, ℝ)`.

## Main results

* `TauCeti.coe_circleRotation`: the matrix of `circleRotation z` is `!![x, y; -y, x]`,
  `z = x + iy`.
* `TauCeti.continuous_circleRotation`: `circleRotation` is continuous.
* `TauCeti.circleRotation_exp`, `TauCeti.circleRotationSL_exp`: the image of `e^{iθ}` is the
  rotation by `θ`.
* `TauCeti.exists_circleRotation_eq`: every rotation is `circleRotation z` for its phase `z`.
* `TauCeti.exists_mapGL_rotation_eq`: an element of `O(2)` in `GL(2, ℝ)` of determinant one is the
  image of a rotation in `SL(2, ℝ)`.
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
theorem circleRotation_apply (z : Circle) : circleRotation z = orthogonalRotation (arg z) := by
  rfl

/-- The matrix of the rotation of phase `z = x + iy` is `!![x, y; -y, x]`. -/
@[simp]
theorem coe_circleRotation (z : Circle) :
    (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] := by
  rw [circleRotation_apply, coe_orthogonalRotation]
  have hz := Circle.norm_coe z
  rw [Complex.cos_arg (Circle.coe_ne_zero z), Complex.sin_arg, hz, div_one, div_one]

/-- The rotation of phase `e^{iθ}` is the rotation `r_θ`. -/
@[simp]
theorem circleRotation_exp (θ : ℝ) : circleRotation (Circle.exp θ) = orthogonalRotation θ :=
  Subtype.ext (by
    rw [coe_circleRotation, coe_orthogonalRotation]
    simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im])

/-- The rotation of phase `z` depends continuously on `z`. -/
theorem continuous_circleRotation : Continuous circleRotation := by
  refine continuous_induced_rng.2 (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_apply, coe_circleRotation]
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

/-- The matrix of `TauCeti.circleRotation` has determinant one. -/
theorem det_circleRotation (z : Circle) :
    (circleRotation z : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [circleRotation_apply, det_orthogonalRotation]

/-- The rotation `!![x, y; -y, x]` of phase `x + iy`, as a homomorphism `S¹ → SL(2, ℝ)`. -/
def circleRotationSL : Circle →* SpecialLinearGroup (Fin 2) ℝ where
  toFun z := .mk (circleRotation z) (det_circleRotation z)
  map_one' := Subtype.ext (by
    rw [SpecialLinearGroup.coe_mk, map_one, OneMemClass.coe_one, SpecialLinearGroup.coe_one])
  map_mul' z w := Subtype.ext (by
    simp only [SpecialLinearGroup.coe_mk, map_mul, Submonoid.coe_mul, SpecialLinearGroup.coe_mul])

/-- `TauCeti.circleRotationSL` and `TauCeti.circleRotation` have the same matrices. -/
@[simp]
theorem coe_circleRotationSL (z : Circle) :
    (circleRotationSL z : Matrix (Fin 2) (Fin 2) ℝ) = circleRotation z :=
  (rfl)

/-- The rotation of phase `e^{iθ}` is the rotation by the angle `θ`. -/
@[simp]
theorem circleRotationSL_exp (θ : ℝ) :
    circleRotationSL (Circle.exp θ) = SpecialLinearGroup.rotation θ :=
  Subtype.ext (by
    rw [coe_circleRotationSL, circleRotation_exp, coe_orthogonalRotation,
      SpecialLinearGroup.coe_rotation])

/-- `TauCeti.circleRotationSL` is continuous. -/
theorem continuous_circleRotationSL : Continuous circleRotationSL :=
  continuous_induced_rng.2
    ((continuous_subtypeVal.comp continuous_circleRotation).congr coe_circleRotationSL)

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

/-- An element of `O(2)`, as the unitary subgroup of `GL(2, ℝ)`, of determinant one is the image of
a rotation in `SL(2, ℝ)`. -/
theorem exists_mapGL_rotation_eq {g : GL (Fin 2) ℝ}
    (hg : g ∈ unitarySubgroup (GL (Fin 2) ℝ)) (hdet : GeneralLinearGroup.det g = 1) :
    ∃ θ : ℝ, SpecialLinearGroup.mapGL ℝ (SpecialLinearGroup.rotation θ) = g := by
  have hdet' : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, hdet, Units.val_one]
  obtain ⟨z, -, hz⟩ := exists_circleRotation_eq
    (g := ⟨g, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg⟩) hdet'
  refine ⟨arg z, Units.ext ?_⟩
  have := congrArg Subtype.val hz
  rw [circleRotation_apply, coe_orthogonalRotation] at this
  simpa [SpecialLinearGroup.mapGL_coe_matrix] using this

end TauCeti
