/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Projectivization.Collinear

/-!
# The cross product of two points of the projective plane

For two distinct points `v` and `w` of the projective plane `ℙ F (Fin 3 → F)`, the cross product
`Projectivization.cross v w` is orthogonal to both of them
(`Projectivization.cross_orthogonal_left`, `Projectivization.cross_orthogonal_right`). This file
proves that it is the only such point (`Projectivization.eq_cross_of_orthogonal`): a point
orthogonal to two distinct points is their cross product. Dually, two distinct lines of the plane
meet in exactly one point, spanned by the cross product of their defining linear forms. In
coordinates, `cross [u] [v] = [w]` if `u × v` is a nonzero multiple of `w`
(`Projectivization.cross_mk_eq_mk`).

For points `a ≠ b` and `c ≠ d` such that the four points are not collinear, the lines `cross a b`
and `cross c d` are distinct, and their meet is the point of the vector
`(a.rep × b.rep) × (c.rep × d.rep)` (`Projectivization.cross_cross_eq_mk`).

A set of points of the plane is collinear (`Projectivization.IsCollinear`) exactly when all its
points are orthogonal to one point, the normal of a line containing them
(`Projectivization.isCollinear_iff_exists_orthogonal`). This identifies collinearity in the
projective space `ℙ F (Fin 3 → F)` with collinearity in Mathlib's projective plane over `F`,
whose lines are given by their normals.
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

/-- The cross product of the points `[u]` and `[v]` is `[w]` if `u × v` is a nonzero multiple of
`w`. -/
theorem cross_mk_eq_mk {u v w : Fin 3 → F} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) {r : F}
    (hr : r ≠ 0) (h : u ⨯₃ v = r • w) : cross (mk F u hu) (mk F v hv) = mk F w hw := by
  rw [cross_mk_of_cross_ne_zero hu hv (h ▸ smul_ne_zero hr hw), mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

omit [DecidableEq F] in
/-- If `a ≠ b`, `c ≠ d` and the four points `a, b, c, d` are not collinear, then the lines
`a × b` and `c × d` are distinct: the double cross product `(a × b) × (c × d)` of the
representatives is nonzero. -/
theorem cross_cross_rep_ne_zero {a b c d : ℙ F (Fin 3 → F)} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ¬ IsCollinear {a, b, c, d}) : (a.rep ⨯₃ b.rep) ⨯₃ (c.rep ⨯₃ d.rep) ≠ 0 := by
  intro h0
  rw [cross_cross_eq_smul_sub_smul', sub_eq_add_neg, ← neg_smul] at h0
  obtain ⟨hd, hc⟩ := LinearIndependent.pair_iff.1 (linearIndependent_pair_iff_ne.2 hcd) _ _ h0
  have hspan (x : ℙ F (Fin 3 → F)) (hx : x.rep ⬝ᵥ a.rep ⨯₃ b.rep = 0) :
      x.submodule ≤ a.submodule ⊔ b.submodule :=
    (rep_mem_span_pair_iff_submodule_le a b x).1
      ((TauCeti.triple_product_eq_zero_iff_mem_span_pair
        (linearIndependent_pair_iff_ne.2 hab)).1 hx)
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

omit [DecidableEq F] in
/-- A set of points of the projective plane over a field is collinear exactly when all its points
are orthogonal to one point `w`, that is, lie on the line with normal `w`. -/
theorem isCollinear_iff_exists_orthogonal {S : Set (ℙ F (Fin 3 → F))} :
    IsCollinear S ↔ ∃ w, ∀ p ∈ S, p.orthogonal w := by
  constructor
  · rintro ⟨M, -, hM, hSM⟩
    -- A nonzero functional vanishing on the subspace `M` is the dot product with a normal `n`.
    have hpos : 0 < Module.finrank F M.submodule.dualAnnihilator := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq M.submodule
      rw [Module.finrank_fin_fun] at this
      omega
    obtain ⟨f, hf, hf0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 hpos)
    have hn : (dotProductEquiv F (Fin 3)).symm f ≠ 0 := by simpa using hf0
    refine ⟨mk F _ hn, fun p hp => ?_⟩
    induction p using ind with | h v hv =>
    have hvf :=
      (Submodule.mem_dualAnnihilator f).1 hf v ((Subspace.mem_submodule_iff M hv).2 (hSM hp))
    rw [← (dotProductEquiv F (Fin 3)).apply_symm_apply f, dotProductEquiv_apply_apply] at hvf
    rw [orthogonal_mk, dotProduct_comm, hvf]
  · rintro ⟨w, hw⟩
    induction w using ind with | h n hn =>
    -- The line with normal `n` is the projectivization of the kernel of the dot product with `n`.
    have hker : LinearMap.ker (dotProductEquiv F (Fin 3) n) ≠ ⊤ := by
      rw [Ne, LinearMap.ker_eq_top]
      simpa using hn
    refine ⟨(LinearMap.ker (dotProductEquiv F (Fin 3) n)).projectivization, ?_, ?_,
      fun p hp => ?_⟩
    · rw [Subspace.submodule.apply_symm_apply]
      infer_instance
    · rw [Subspace.submodule.apply_symm_apply]
      have := Submodule.finrank_lt hker
      rw [Module.finrank_fin_fun] at this
      omega
    · induction p using ind with | h v hv =>
      rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
        dotProductEquiv_apply_apply, dotProduct_comm]
      exact hw _ hp

end Projectivization
