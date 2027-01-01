/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal

/-!
# The rotations in `GL₂(ℝ)`

The group `SO(2)`, which is `TauCeti.GLSpecialOrthogonal (Fin 2) ℝ`, consists of the rotations, the
images of the circle under `TauCeti.circleRotation`. A function of a real `2 × 2` matrix that is
invariant under conjugation by rotations depends only on the trace, the determinant and the
*skew coordinate* `M₁₀ - M₀₁`.

## Main definitions

* `Matrix.skewCoord`: the skew coordinate `M₁₀ - M₀₁`.

## Main results

* `TauCeti.GLSpecialOrthogonal.mem_iff_exists_circleRotation`: the elements of `SO(2)` are the
  rotations.
* `Matrix.skewCoord_rotation_conj'`: the skew coordinate is invariant under conjugation by
  rotations.
-/

public section

open Matrix

namespace TauCeti

/-- The group `SO(2)` in `GL₂(ℝ)` is the image of the circle under `TauCeti.circleRotation`. -/
theorem GLSpecialOrthogonal.mem_iff_exists_circleRotation {g : GL (Fin 2) ℝ} :
    g ∈ GLSpecialOrthogonal (Fin 2) ℝ ↔
      ∃ z : Circle, orthogonalGroupToGL ℝ 2 (circleRotation z) = g := by
  rw [mem_iff, GLOrthogonal.mem_iff_mem_orthogonalGroup]
  constructor
  · rintro ⟨hg, hd⟩
    obtain ⟨z, -, hz⟩ := exists_circleRotation_eq (g := ⟨g, hg⟩) hd
    exact ⟨z, Units.ext (by rw [orthogonalGroupToGL_coe, hz])⟩
  · rintro ⟨z, rfl⟩
    rw [orthogonalGroupToGL_coe]
    exact ⟨(circleRotation z).property, det_circleRotation z⟩

namespace GL2

/-- The matrix of the inverse of the rotation by `z` in `GL₂(ℝ)`. -/
theorem coe_inv_orthogonalGroupToGL_circleRotation (z : Circle) :
    ((orthogonalGroupToGL ℝ 2 (circleRotation z))⁻¹ : GL (Fin 2) ℝ).val =
      !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] := by
  rw [← map_inv, ← map_inv, orthogonalGroupToGL_coe, coe_circleRotation, Circle.coe_inv_eq_conj,
    Complex.conj_re, Complex.conj_im, neg_neg]

end GL2

end TauCeti

namespace Matrix

open TauCeti TauCeti.GL2

/-! ### The skew coordinate -/

/-- The **skew coordinate** `M₁₀ - M₀₁` of a real `2 × 2` matrix. It is invariant under conjugation
by rotations. -/
def skewCoord (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 1 0 - M 0 1

theorem skewCoord_def (M : Matrix (Fin 2) (Fin 2) ℝ) : skewCoord M = M 1 0 - M 0 1 := (rfl)

@[simp]
theorem skewCoord_of (a b c d : ℝ) : skewCoord !![a, b; c, d] = c - b := by
  simp [skewCoord_def]

@[simp]
theorem skewCoord_zero : skewCoord 0 = 0 := by
  simp [skewCoord_def]

@[simp]
theorem skewCoord_one : skewCoord 1 = 0 := by
  simp [skewCoord_def]

@[simp]
theorem skewCoord_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    skewCoord (M + N) = skewCoord M + skewCoord N := by
  simp only [skewCoord_def, Matrix.add_apply]
  ring

@[simp]
theorem skewCoord_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : skewCoord (-M) = -skewCoord M := by
  simp only [skewCoord_def, Matrix.neg_apply]
  ring

@[simp]
theorem skewCoord_sub (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    skewCoord (M - N) = skewCoord M - skewCoord N := by
  rw [sub_eq_add_neg, skewCoord_add, skewCoord_neg, sub_eq_add_neg]

@[simp]
theorem skewCoord_transpose (M : Matrix (Fin 2) (Fin 2) ℝ) : skewCoord Mᵀ = -skewCoord M := by
  simp [skewCoord_def]

@[simp]
theorem skewCoord_smul (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    skewCoord (r • M) = r * skewCoord M := by
  simp [skewCoord_def, mul_sub]

@[simp]
theorem skewCoord_diagonal (d : Fin 2 → ℝ) : skewCoord (diagonal d) = 0 := by
  simp [skewCoord_def]

/-- The skew coordinate is continuous. -/
@[fun_prop]
theorem continuous_skewCoord : Continuous skewCoord := by
  simp only [funext skewCoord_def]
  fun_prop

/-- The skew coordinate is measurable. -/
@[fun_prop]
theorem measurable_skewCoord : Measurable skewCoord := by
  simp only [funext skewCoord_def]
  fun_prop

/-- The skew coordinate is measurable on `GL₂(ℝ)`. -/
@[fun_prop]
theorem measurable_skewCoord_coe_units : Measurable fun g : GL (Fin 2) ℝ ↦ skewCoord g :=
  measurable_skewCoord.comp (comap_measurable Units.val)

/-- The skew coordinate is invariant under conjugation by rotations. -/
@[simp]
theorem skewCoord_rotation_conj' (k : GLSpecialOrthogonal (Fin 2) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    skewCoord ((k : GL (Fin 2) ℝ).val⁻¹ * M * (k : GL (Fin 2) ℝ).val) = skewCoord M := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨z, rfl⟩ := GLSpecialOrthogonal.mem_iff_exists_circleRotation.1 hk
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    rw [← Circle.normSq_coe z, Complex.normSq_apply]
    ring
  rw [← coe_units_inv, coe_inv_orthogonalGroupToGL_circleRotation, orthogonalGroupToGL_coe,
    coe_circleRotation, eta_fin_two M, mul_fin_two, mul_fin_two, skewCoord_of, skewCoord_of]
  linear_combination (M 1 0 - M 0 1) * hz

/-- On `diag(d₀, d₁) n(x)` the skew coordinate is `- d₀ x`. -/
@[simp]
theorem skewCoord_diagonal_mul_unipotent (d : Fin 2 → ℝ) (x : ℝ) :
    skewCoord (diagonal d * !![1, x; 0, 1]) = -(d 0 * x) := by
  simp [skewCoord_def]

end Matrix
