/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.Projectivization.Independence
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# The cross product of two points of the projective plane

For two distinct points `v` and `w` of the projective plane `ℙ F (Fin 3 → F)`, the cross product
`Projectivization.cross v w` is orthogonal to both of them
(`Projectivization.cross_orthogonal_left`, `Projectivization.cross_orthogonal_right`). This file
proves that it is the only such point (`Projectivization.eq_cross_of_orthogonal`): a point
orthogonal to two distinct points is their cross product. Dually, two distinct lines of the plane
meet in exactly one point, spanned by the cross product of their defining linear forms.

For points `a ≠ b` and `c ≠ d` such that the four points are not collinear, the lines `cross a b`
and `cross c d` are distinct, and their meet is the point of the vector
`(a.rep × b.rep) × (c.rep × d.rep)` (`Projectivization.cross_cross_eq_mk`).
-/

public section

open scoped LinearAlgebra.Projectivization
open Matrix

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

omit [DecidableEq F] in
/-- If `a ≠ b`, `c ≠ d` and the four points `a, b, c, d` are not collinear, then the lines
`a × b` and `c × d` are distinct: the double cross product `(a × b) × (c × d)` of the
representatives is nonzero. -/
theorem cross_cross_rep_ne_zero {a b c d : ℙ F (Fin 3 → F)} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ¬ IsCollinear {a, b, c, d}) : (a.rep ⨯₃ b.rep) ⨯₃ (c.rep ⨯₃ d.rep) ≠ 0 := by
  intro h0
  rw [cross_cross_eq_smul_sub_smul', sub_eq_add_neg, ← neg_smul] at h0
  have hind {x y : ℙ F (Fin 3 → F)} (hxy : x ≠ y) : LinearIndependent F ![x.rep, y.rep] := by
    rw [← independent_mk_iff_LinearIndependent x.rep_ne_zero y.rep_ne_zero, mk_rep, mk_rep]
    exact (independent_pair_iff_ne _ _).2 hxy
  obtain ⟨hd, hc⟩ := LinearIndependent.pair_iff.1 (hind hcd) _ _ h0
  have hspan (x : ℙ F (Fin 3 → F)) (hx : x.rep ⬝ᵥ a.rep ⨯₃ b.rep = 0) :
      x.submodule ≤ a.submodule ⊔ b.submodule :=
    (rep_mem_span_pair_iff_submodule_le a b x).1
      ((TauCeti.triple_product_eq_zero_iff_mem_span_pair (hind hab)).1 hx)
  refine h (isCollinear_of_forall_submodule_le a b ?_)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact ⟨le_sup_left, le_sup_right, hspan c (neg_eq_zero.1 hc),
    hspan d (by rwa [dotProduct_comm])⟩

/-- If `a ≠ b`, `c ≠ d` and the four points `a, b, c, d` are not collinear, then the meet of the
lines `cross a b` and `cross c d` is the point of `(a × b) × (c × d)` on the representatives. -/
theorem cross_cross_eq_mk {a b c d : ℙ F (Fin 3 → F)} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ¬ IsCollinear {a, b, c, d}) :
    cross (cross a b) (cross c d) =
      mk F ((a.rep ⨯₃ b.rep) ⨯₃ (c.rep ⨯₃ d.rep)) (cross_cross_rep_ne_zero hab hcd h) := by
  conv_lhs => rw [← mk_rep a, ← mk_rep b, ← mk_rep c, ← mk_rep d]
  rw [cross_mk_of_ne _ _ (by rwa [mk_rep, mk_rep]), cross_mk_of_ne _ _ (by rwa [mk_rep, mk_rep]),
    cross_mk_of_cross_ne_zero _ _ (cross_cross_rep_ne_zero hab hcd h)]

end Projectivization
