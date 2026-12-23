/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

/-!
# Rotations about `I` in `SL(2, ℝ)`

The one-parameter family `Matrix.SpecialLinearGroup.rotation θ = !![cos θ, sin θ; -sin θ, cos θ]`
in `SL(2, ℝ)` consists of the rotations about `I`: each fixes `I` (`rotation_smul_I`), and
`rotation (π/2)` is, in `PSL(2, ℝ)`, the involution `pslS` acting as `z ↦ -1/z`
(`Matrix.SpecialLinearGroup.pslMk_rotation_pi_div_two`). Rotating a point from `θ = 0` to
`θ = π/2` therefore reverses the sign of its real part, so by the intermediate value theorem some
rotation moves any point onto the imaginary axis (`exists_rotation_smul_re_eq_zero`). This is the
ingredient that turns transitivity of `PSL(2, ℝ)` on `ℍ` into two-point transitivity on geodesic
lines (`Geodesic.lean`).

The file also describes the stabiliser of `I` in `SL(2, ℝ)` in coordinates: its elements are
exactly the matrices `!![a, b; -b, a]` with `a² + b² = 1` (`smul_I_eq_I_iff` and
`sq_add_sq_eq_one_of_smul_I_eq_I`). Their parametrization by an angle `θ` as `rotation θ` is not
set up here, and no rotation angle is computed explicitly.

In coordinates, `rotation θ` has automorphy factor `j(k_θ, i) = e^{-iθ}` at `I`
(`denom_rotation_I`), its inverse acts by `k_θ⁻¹ • z = (cos θ z - sin θ) / (sin θ z + cos θ)`
(`coe_rotation_inv_smul`), and `k_θ⁻¹ • z + i = e^{iθ} (z + i) / j(k_θ⁻¹, z)`
(`coe_rotation_inv_smul_add_I`). In the Cayley coordinate `(z - i) / (z + i)` it is multiplication
by `e^{-2iθ}` (`UpperHalfPlane.sub_I_div_add_I_rotation_inv_smul`), and conjugation by
`J = diag(-1, 1)` inverts the rotations (`inv_J_mul_rotation_mul_J`). The infinitesimal
rotation is `z ↦ -(1 + z ^ 2)` (`hasDerivAt_rotation_inv_smul_zero`).

## Main declarations

* `TauCeti.UpperHalfPlane.rotation_smul_I` — every rotation fixes `I`.
* `Matrix.SpecialLinearGroup.smul_I_eq_I_iff` — the elements of `SL(2, ℝ)` fixing `I` are the
  matrices `!![a, b; -b, a]`, and `Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_I_eq_I`
  — these have `a² + b² = 1`.
* `TauCeti.UpperHalfPlane.exists_rotation_smul_re_eq_zero` — some rotation about `I` moves any
  point onto the imaginary axis.
* `TauCeti.UpperHalfPlane.denom_rotation_inv`, `TauCeti.UpperHalfPlane.denom_rotation_I`,
  `TauCeti.UpperHalfPlane.sin_mul_add_cos_ne_zero`,
  `TauCeti.UpperHalfPlane.coe_rotation_inv_smul`,
  `TauCeti.UpperHalfPlane.coe_rotation_inv_smul_add_I`,
  `UpperHalfPlane.coe_rotation_inv_smul_sub_I`,
  `UpperHalfPlane.sub_I_div_add_I_rotation_inv_smul` and
  `TauCeti.UpperHalfPlane.hasDerivAt_rotation_inv_smul_zero` — the action of the rotations in
  coordinates.
* `TauCeti.UpperHalfPlane.inv_J_mul_rotation_mul_J` — `J⁻¹ k_θ J = k_{-θ}`.
-/

public section

noncomputable section

open UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (rotation rotation_inv rotation_zero pslMk_rotation_pi_div_two mapGL
  mapGL_coe_matrix mapGL_smul val_det_mapGL_pos)
open Complex (exp exp_mul_I ofReal_cos ofReal_sin ofReal_neg ofReal_zero ofReal_one I_sq)

/-- The rotations fix `I`. -/
@[simp]
theorem rotation_smul_I (θ : ℝ) : rotation θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [MulAction.compHom_smul_def, gl_smul_I_eq_I_iff_of_pos (by simp)]
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- An element of `SL(2, ℝ)` fixes `I` exactly when it has the form `!![a, b; -b, a]`. This is the
`SL(2, ℝ)` form of Mathlib's `UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos`. -/
theorem _root_.Matrix.SpecialLinearGroup.smul_I_eq_I_iff (k : SL(2, ℝ)) :
    k • UpperHalfPlane.I = UpperHalfPlane.I ↔ k 1 1 = k 0 0 ∧ k 1 0 = -k 0 1 := by
  rw [MulAction.compHom_smul_def, gl_smul_I_eq_I_iff_of_pos (by simp)]
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, Algebra.algebraMap_self_apply]
  constructor
  · rintro ⟨h₀, h₁⟩
    exact ⟨h₀.symm, by linear_combination h₁⟩
  · rintro ⟨h₀, h₁⟩
    exact ⟨h₀.symm, by linear_combination h₁⟩

/-- The first row `(a, b)` of an element `!![a, b; -b, a]` of `SL(2, ℝ)` fixing `I` is a unit
vector: `a² + b² = 1`. -/
theorem _root_.Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_I_eq_I {k : SL(2, ℝ)}
    (hk : k • UpperHalfPlane.I = UpperHalfPlane.I) : k 0 0 ^ 2 + k 0 1 ^ 2 = 1 := by
  obtain ⟨h₁₁, h₁₀⟩ := (Matrix.SpecialLinearGroup.smul_I_eq_I_iff k).1 hk
  have hdet := k.det_coe
  rw [Matrix.det_fin_two, h₁₁, h₁₀] at hdet
  linear_combination hdet

/-- Some rotation about `I` moves any point onto the imaginary axis. -/
theorem exists_rotation_smul_re_eq_zero (w : ℍ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), (rotation θ • w).re = 0 := by
  have hcont : Continuous fun θ => (rotation θ • w).re :=
    UpperHalfPlane.continuous_re.comp
      (Matrix.SpecialLinearGroup.continuous_rotation.smul continuous_const)
  have h0 : (rotation 0 • w).re = w.re := by
    rw [rotation_zero, one_smul]
  have hpi : (rotation (Real.pi / 2) • w).re = -w.re / Complex.normSq w := by
    rw [← pslMk_smul, pslMk_rotation_pi_div_two, re_pslS_smul]
  have hpos : 0 < Complex.normSq w := Complex.normSq_pos.2 (ne_zero w)
  have hab : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rcases le_or_gt 0 w.re with hre | hre
  · have hpi' : (rotation (Real.pi / 2) • w).re ≤ 0 := by
      rw [hpi]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hre) hpos.le
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hpi', h0 ▸ hre⟩
    exact ⟨θ, hθ, hθ0⟩
  · have hpi' : 0 ≤ (rotation (Real.pi / 2) • w).re := by
      rw [hpi]
      exact div_nonneg (neg_nonneg.2 hre.le) hpos.le
    obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨h0 ▸ hre.le, hpi'⟩
    exact ⟨θ, hθ, hθ0⟩

/-- The automorphy factor of the inverse rotation: `j(k_θ⁻¹, z) = sin θ z + cos θ`. -/
theorem denom_rotation_inv (θ : ℝ) (z : ℂ) :
    denom (mapGL ℝ (rotation θ)⁻¹) z = Real.sin θ * z + Real.cos θ := by
  simp [denom, rotation_inv, mapGL_coe_matrix]

/-- The automorphy factor `sin θ τ + cos θ` of the inverse rotation does not vanish on `ℍ`. -/
theorem sin_mul_add_cos_ne_zero (θ : ℝ) (τ : ℍ) : Real.sin θ * (τ : ℂ) + Real.cos θ ≠ 0 := by
  rw [← denom_rotation_inv]
  exact denom_ne_zero _ τ

/-- The automorphy factor of a rotation at `i` is `j(k_θ, i) = e^{-iθ}`. -/
@[simp]
theorem denom_rotation_I (θ : ℝ) :
    denom (mapGL ℝ (rotation θ)) Complex.I = exp (-(θ * Complex.I)) := by
  -- Put `cos (-θ) + sin (-θ) * I` in the shape `c * I + d` of `denom`.
  rw [← neg_mul, exp_mul_I, add_comm]
  simp [denom, mapGL_coe_matrix]

/-- The inverse rotation acts by `k_θ⁻¹ • z = (cos θ z - sin θ) / (sin θ z + cos θ)`. -/
theorem coe_rotation_inv_smul (θ : ℝ) (τ : ℍ) :
    (((rotation θ)⁻¹ • τ : ℍ) : ℂ) =
      (Real.cos θ * τ - Real.sin θ) / (Real.sin θ * τ + Real.cos θ) := by
  rw [← mapGL_smul, coe_smul_of_det_pos (val_det_mapGL_pos ℝ _)]
  simp [num, denom, rotation_inv, mapGL_coe_matrix, sub_eq_add_neg]

/-- `k_θ⁻¹ • z + i = e^{iθ} (z + i) / j(k_θ⁻¹, z)`. -/
theorem coe_rotation_inv_smul_add_I (θ : ℝ) (τ : ℍ) :
    (((rotation θ)⁻¹ • τ : ℍ) : ℂ) + Complex.I =
      exp (θ * Complex.I) * (τ + Complex.I) / (Real.sin θ * τ + Real.cos θ) := by
  rw [coe_rotation_inv_smul, div_add' _ _ _ (sin_mul_add_cos_ne_zero θ τ), exp_mul_I,
    ← ofReal_cos, ← ofReal_sin]
  congr 1
  linear_combination (-(Real.sin θ : ℂ)) * I_sq

/-- `k_θ⁻¹ • z - i = e^{-iθ} (z - i) / j(k_θ⁻¹, z)`. -/
theorem _root_.UpperHalfPlane.coe_rotation_inv_smul_sub_I (θ : ℝ) (τ : ℍ) :
    (((rotation θ)⁻¹ • τ : ℍ) : ℂ) - Complex.I =
      exp (-(θ * Complex.I)) * (τ - Complex.I) / (Real.sin θ * τ + Real.cos θ) := by
  rw [coe_rotation_inv_smul, div_sub' (sin_mul_add_cos_ne_zero θ τ), ← neg_mul, exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin]
  congr 1
  linear_combination (-(Real.sin θ : ℂ)) * I_sq

/-- In the Cayley coordinate `ζ = (z - i) / (z + i)` the inverse rotation `k_θ⁻¹` is
multiplication by `e^{-2iθ}`. -/
theorem _root_.UpperHalfPlane.sub_I_div_add_I_rotation_inv_smul (θ : ℝ) (τ : ℍ) :
    ((((rotation θ)⁻¹ • τ : ℍ) : ℂ) - Complex.I) /
        ((((rotation θ)⁻¹ • τ : ℍ) : ℂ) + Complex.I) =
      exp (-2 * θ * Complex.I) * ((τ - Complex.I) / (τ + Complex.I)) := by
  have hexp : exp (-(θ * Complex.I)) = exp (-2 * θ * Complex.I) * exp (θ * Complex.I) := by
    rw [← Complex.exp_add]
    ring_nf
  have hD := sin_mul_add_cos_ne_zero θ τ
  have hτ : (τ : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg τ.im_pos.le
  rw [coe_rotation_inv_smul_sub_I, coe_rotation_inv_smul_add_I, div_div_div_cancel_right₀ hD, hexp]
  field_simp

/-- Conjugation by `J = diag(-1, 1)` inverts the rotations. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.conjJ_rotation (θ : ℝ) :
    Matrix.SpecialLinearGroup.conjJ (rotation θ) = rotation (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugation by `J = diag(-1, 1)` inverts the rotations: `J⁻¹ k_θ J = k_{-θ}`. -/
theorem inv_J_mul_rotation_mul_J (θ : ℝ) :
    J⁻¹ * mapGL ℝ (rotation θ) * J = mapGL ℝ (rotation (-θ)) := by
  rw [inv_eq_of_mul_eq_one_left (by rw [← sq, J_sq] : J * J = 1),
    Matrix.SpecialLinearGroup.J_mul_mapGL_mul_J, Matrix.SpecialLinearGroup.conjJ_rotation]

/-- The derivative of `θ ↦ k_θ⁻¹ • z = (cos θ z - sin θ) / (sin θ z + cos θ)` at `θ = 0` is
`-(1 + z ^ 2)`. -/
theorem hasDerivAt_rotation_inv_smul_zero (z : ℂ) :
    HasDerivAt (fun θ : ℝ ↦ (Real.cos θ * z - Real.sin θ) / (Real.sin θ * z + Real.cos θ))
      (-(1 + z ^ 2)) 0 := by
  have hc : HasDerivAt (fun θ : ℝ ↦ (Real.cos θ : ℂ)) (-Real.sin 0 : ℝ) 0 :=
    (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (Real.cos 0 : ℝ) 0 :=
    (Real.hasDerivAt_sin 0).ofReal_comp
  have h := ((hc.mul_const z).sub hs).div ((hs.mul_const z).add hc) (by simp)
  convert h using 1
  simp only [Pi.sub_apply, Pi.add_apply, Real.sin_zero, Real.cos_zero, ofReal_zero, ofReal_one,
    neg_zero, zero_mul, zero_add, sub_zero, mul_one, one_pow, div_one]
  ring

end TauCeti.UpperHalfPlane
