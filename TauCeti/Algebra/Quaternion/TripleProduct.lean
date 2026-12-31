/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The triple product of quaternions as a determinant

The real part of `x (y z - z y)` is a multiple of the determinant of the imaginary parts of the
quaternions `x`, `y`, `z`. When `x = a (star q)`, `y = b (star q)` and `z = c (star q)`, it is
`-2 |q|²` times the `4 × 4` determinant of the coordinates of `q`, `a`, `b`, `c`
(`Quaternion.re_mul_star_mul_sub`). For real quaternions with `|q| = 1` and `a`, `b`, `c` tangent at
`q` to the unit sphere, `x`, `y`, `z` are their right translates to the identity, and the
determinant is the volume form of the sphere. For the cubic form `trd ((x y - y x) z)` of a general
quaternion algebra, see `QuaternionAlgebra.cubicForm_eq_det`.
-/

public section

open scoped Quaternion

namespace Quaternion

/-- **The triple product of quaternions as a determinant**: for `x = a * star q`, `y = b * star q`
and `z = c * star q`, the real part of `x * (y * z - z * y)` is `-2 |q|² det(q, a, b, c)`, with the
determinant of the coordinates of the four quaternions. -/
theorem re_mul_star_mul_sub {R : Type*} [CommRing R] (q a b c : ℍ[R]) :
    (a * star q * (b * star q * (c * star q) - c * star q * (b * star q))).re =
      -2 * normSq q * Matrix.det !![q.re, q.imI, q.imJ, q.imK; a.re, a.imI, a.imJ, a.imK;
        b.re, b.imI, b.imJ, b.imK; c.re, c.imI, c.imJ, c.imK] := by
  rw [normSq_def']
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply, re_mul, imI_mul,
    imJ_mul, imK_mul, re_sub, imI_sub, imJ_sub, imK_sub, re_star, imI_star, imJ_star, imK_star]
  simp [Fin.succAbove, Fin.succ_one_eq_two]
  ring

end Quaternion
