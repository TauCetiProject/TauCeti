/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine independence in the complex plane

The points `0`, `1` and `z` of the complex plane are the vertices of a nondegenerate triangle
exactly when `z` is not real.

## Main results

* `Complex.affineIndependent_zero_of_im_eq_zero_of_im_ne_zero` allows any nonzero real
  second vertex and a nonreal third vertex.
* `Complex.affineIndependent_zero_one_iff`: `0`, `1`, `z` are affinely independent over `ℝ` if and
  only if `z.im ≠ 0`.
-/

public section

namespace Complex

/-- A nonzero point on the real axis and a point off it form a triangle with the origin. -/
theorem affineIndependent_zero_of_im_eq_zero_of_im_ne_zero {x z : ℂ} (hx : x ≠ 0)
    (hr : x.im = 0) (hz : z.im ≠ 0) : AffineIndependent ℝ ![0, x, z] := by
  apply affineIndependent_of_ne_of_mem_of_mem_of_notMem (s := imLm.ker.toAffineSubspace) hx.symm
    <;> simp [LinearMap.mem_ker, hr, hz]

/-- The points `0`, `1` and `z` of the complex plane are affinely independent over `ℝ` if and only
if `z` is not real. -/
theorem affineIndependent_zero_one_iff {z : ℂ} :
    AffineIndependent ℝ ![0, 1, z] ↔ z.im ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, not_iff_not,
    collinear_iff_of_mem (Set.mem_insert 0 _)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv 1 (by simp)
    obtain ⟨r', hr'⟩ := hv z (by simp)
    simp only [vadd_eq_add, add_zero, real_smul] at hr hr'
    have hr₁ : r * v.im = 0 := by simpa using (congrArg im hr).symm
    have hr₀ : r ≠ 0 := by
      rintro rfl
      simp at hr
    rw [hr', im_ofReal_mul, (mul_eq_zero.1 hr₁).resolve_left hr₀, mul_zero]
  · intro hz
    refine ⟨1, ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨p.re, Complex.ext (by simp) (by simp [hz])⟩

end Complex
