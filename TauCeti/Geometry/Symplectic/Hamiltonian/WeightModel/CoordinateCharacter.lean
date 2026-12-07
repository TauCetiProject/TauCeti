/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Algebra.AddCircle

/-!
# The coordinate characters of the rotation torus

The torus `(ℝ / 2πℤ)^ι` acts on `ℂ^ι` by the rotations `z_j ↦ exp(-i θ_j) z_j`
(`TauCeti.torusRotation`). It therefore acts on the complex coordinate `z_j = q_j + i p_j`
(`TauCeti.complexCoordinate`) through the **coordinate character** `θ ↦ exp(-i θ_j)`
(`TauCeti.torusCoordinateCharacter`, `TauCeti.complexCoordinate_torusRotation`).

## Main definitions

* `TauCeti.complexCoordinate j`: the complex coordinate `z_j` of a point of `ℂ^ι`.
* `TauCeti.torusCoordinateCharacter j`: the character `θ ↦ exp(-i θ_j)` of `(ℝ / 2πℤ)^ι`.

## Main results

* `TauCeti.complexCoordinate_torusRotation`: `(exp(-i θ) z)_j = exp(-i θ_j) z_j`.
-/

public section

noncomputable section

open Real

namespace TauCeti

variable {ι : Type*}

/-- The complex coordinate `z_j = q_j + i p_j` of a point of `ℂ^ι`, written in the real
coordinates `(q, p)`. -/
def complexCoordinate (j : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℂ :=
  ⟨x.1 j, x.2 j⟩

@[simp]
theorem re_complexCoordinate (j : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (complexCoordinate j x).re = x.1 j :=
  (rfl)

@[simp]
theorem im_complexCoordinate (j : ι) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (complexCoordinate j x).im = x.2 j :=
  (rfl)

@[simp]
theorem complexCoordinate_eq_zero_iff {j : ι} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    complexCoordinate j x = 0 ↔ x.1 j = 0 ∧ x.2 j = 0 := by
  simp [Complex.ext_iff]

theorem continuous_complexCoordinate (j : ι) :
    Continuous (complexCoordinate (ι := ι) j) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj j).continuous.comp continuous_fst).prodMk
      ((EuclideanSpace.proj j).continuous.comp continuous_snd))

/-- The **coordinate character** `θ ↦ exp(-i θ_j)` of the torus `(ℝ / 2πℤ)^ι`, in its
multiplicative copy: the character through which the rotation `z ↦ exp(-i θ) z` acts on the
coordinate `z_j` (`TauCeti.complexCoordinate_torusRotation`). -/
def torusCoordinateCharacter (j : ι) : Multiplicative (ι → AddCircle (2 * π)) →ₜ* Circle where
  toFun θ := (AddCircle.toCircle (θ.toAdd j))⁻¹
  map_one' := by simp
  map_mul' θ θ' := by simp [AddCircle.toCircle_add, mul_comm]
  continuous_toFun :=
    (AddCircle.continuous_toCircle.comp ((continuous_apply j).comp continuous_toAdd)).inv

theorem torusCoordinateCharacter_apply (j : ι) (θ : Multiplicative (ι → AddCircle (2 * π))) :
    torusCoordinateCharacter j θ = (AddCircle.toCircle (θ.toAdd j))⁻¹ :=
  (rfl)

/-- On representatives `t` of the angles, the coordinate character is `exp(-i t_j)`. -/
@[simp]
theorem torusCoordinateCharacter_ofAdd_coe (j : ι) (t : ι → ℝ) :
    torusCoordinateCharacter j (Multiplicative.ofAdd fun k ↦ (t k : AddCircle (2 * π))) =
      Circle.exp (-t j) := by
  rw [torusCoordinateCharacter_apply, toAdd_ofAdd, AddCircle.toCircle_apply_mk,
    div_self two_pi_pos.ne', one_mul, Circle.exp_neg]

/-- **The rotation torus acts on `z_j` through the `j`-th coordinate character**:
`(exp(-i θ) z)_j = exp(-i θ_j) z_j`. -/
theorem complexCoordinate_torusRotation [Fintype ι] (j : ι) (θ : ι → AddCircle (2 * π))
    (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    complexCoordinate j (torusRotation θ x) =
      torusCoordinateCharacter j (Multiplicative.ofAdd θ) * complexCoordinate j x := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  rw [torusCoordinateCharacter_ofAdd_coe, Circle.coe_exp]
  apply Complex.ext
  · simp only [re_complexCoordinate, torusRotation_apply_fst, Function.Periodic.lift_coe,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      im_complexCoordinate, cos_neg, sin_neg]
    ring
  · simp only [im_complexCoordinate, torusRotation_apply_snd, Function.Periodic.lift_coe,
      Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      re_complexCoordinate, cos_neg, sin_neg]
    ring

end TauCeti
