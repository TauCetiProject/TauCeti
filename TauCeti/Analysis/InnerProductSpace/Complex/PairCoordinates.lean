/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complex coordinates in a pair of vectors

The inner products against a pair give the real and imaginary coordinates of a vector.
A spanning orthonormal pair identifies unoriented angles with the angles in these coordinates.
-/

public section

noncomputable section

open InnerProductGeometry

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The complex number whose components are the inner products with two vectors. -/
def innerPairCoordinates (s : Fin 2 → V) (v : V) : ℂ :=
  ⟨inner ℝ (s 0) v, inner ℝ (s 1) v⟩

/-- The complex coordinate is the real component plus the imaginary component times `I`. -/
theorem innerPairCoordinates_eq_inner_add_mul_I (s : Fin 2 → V) (v : V) :
    innerPairCoordinates s v = (inner ℝ (s 0) v : ℂ) +
      (inner ℝ (s 1) v : ℂ) * Complex.I :=
  (Complex.re_add_im (innerPairCoordinates s v)).symm

/-- The real coordinate is the inner product with the first vector. -/
@[simp]
theorem innerPairCoordinates_re (s : Fin 2 → V) (v : V) :
    (innerPairCoordinates s v).re = inner ℝ (s 0) v :=
  (rfl)

/-- The imaginary coordinate is the inner product with the second vector. -/
@[simp]
theorem innerPairCoordinates_im (s : Fin 2 → V) (v : V) :
    (innerPairCoordinates s v).im = inner ℝ (s 1) v :=
  (rfl)

/-- The zero vector has zero complex coordinates. -/
@[simp]
theorem innerPairCoordinates_zero (s : Fin 2 → V) :
    innerPairCoordinates s 0 = 0 := by
  apply Complex.ext <;> simp

/-- Real scalar multiplication scales both coordinates. -/
@[simp]
theorem innerPairCoordinates_smul (s : Fin 2 → V) (c : ℝ) (v : V) :
    innerPairCoordinates s (c • v) = c • innerPairCoordinates s v := by
  apply Complex.ext <;> simp [inner_smul_right]

/-- Negating a vector negates its two coordinates. -/
@[simp]
theorem innerPairCoordinates_neg (s : Fin 2 → V) (v : V) :
    innerPairCoordinates s (-v) = -innerPairCoordinates s v := by
  apply Complex.ext <;> simp [innerPairCoordinates]

/-- The coordinates of a sum are the sum of the coordinates. -/
@[simp]
theorem innerPairCoordinates_add (s : Fin 2 → V) (v w : V) :
    innerPairCoordinates s (v + w) = innerPairCoordinates s v + innerPairCoordinates s w := by
  apply Complex.ext <;> simp [innerPairCoordinates, inner_add_right]

/-- The coordinates of a difference are the difference of the coordinates. -/
@[simp]
theorem innerPairCoordinates_sub (s : Fin 2 → V) (v w : V) :
    innerPairCoordinates s (v - w) = innerPairCoordinates s v - innerPairCoordinates s w := by
  apply Complex.ext <;> simp [innerPairCoordinates, inner_sub_right]

/-- The two complex coordinates of vectors in a spanning orthonormal pair preserve their
unoriented angle. -/
theorem angle_innerPairCoordinates
    {s : Fin 2 → V} (ho : Orthonormal ℝ s) (hsp : ⊤ ≤ Submodule.span ℝ (Set.range s))
    (v w : V) :
    angle (innerPairCoordinates s v) (innerPairCoordinates s w) = angle v w := by
  let b := OrthonormalBasis.mk ho hsp
  let f := b.repr.trans Complex.orthonormalBasisOneI.repr.symm
  have h (u : V) : f u = innerPairCoordinates s u := by
    rw [innerPairCoordinates_eq_inner_add_mul_I]
    simp only [f, LinearIsometryEquiv.trans_apply, Complex.orthonormalBasisOneI_repr_symm_apply,
      OrthonormalBasis.repr_apply_apply, b, OrthonormalBasis.coe_mk]
  simpa only [LinearIsometryEquiv.coe_toLinearIsometry, h] using f.toLinearIsometry.angle_map v w

end TauCeti
