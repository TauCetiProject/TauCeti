/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Constructions

/-!
# The cross product of two points of the projective plane

For two distinct points `v` and `w` of the projective plane `ℙ F (Fin 3 → F)`, the cross product
`Projectivization.cross v w` is orthogonal to both of them
(`Projectivization.cross_orthogonal_left`, `Projectivization.cross_orthogonal_right`). This file
proves that it is the only such point (`Projectivization.eq_cross_of_orthogonal`): a point
orthogonal to two distinct points is their cross product. Dually, two distinct lines of the plane
meet in exactly one point, spanned by the cross product of their defining linear forms.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {F : Type*} [Field F] [DecidableEq F]

/-- **A point orthogonal to two distinct points is their cross product.** If `u` is orthogonal to
two distinct points `v` and `w` of the projective plane, then `u = cross v w`. -/
theorem eq_cross_of_orthogonal {u v w : ℙ F (Fin 3 → F)} (hvw : v ≠ w) (hv : u.orthogonal v)
    (hw : u.orthogonal w) : u = cross v w := by
  induction u with | h u hu =>
  induction v with | h v hv' =>
  induction w with | h w hw' =>
  rw [orthogonal_mk] at hv hw
  -- The vector triple product `u × (v × w) = (u ⬝ w) v - (v ⬝ u) w` vanishes.
  rw [cross_mk_of_ne hv' hw' hvw, mk_eq_mk_iff_crossProduct_eq_zero,
    cross_cross_eq_smul_sub_smul', hw, dotProduct_comm, hv, zero_smul, zero_smul, sub_zero]

end Projectivization
