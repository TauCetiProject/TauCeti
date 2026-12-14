/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Determinants detect linear independence over a field

Over a field `K`, a family `v` of as many vectors as a basis `e` has is linearly independent
exactly when its determinant `e.det v` in `e` is nonzero (`Module.Basis.det_ne_zero_iff`). Mathlib's
`Module.Basis.is_basis_iff_det` states this over a commutative ring, where invertibility of the
determinant characterizes the families that are themselves bases; over a field a linearly
independent family of the right size automatically spans.

Splitting off the last vector gives the form used to test membership in a span: if `v` is
linearly independent, the determinant of `v` followed by `x` vanishes exactly when `x` lies in the
span of `v` (`Module.Basis.det_snoc_eq_zero_iff`). For three vectors in a three-dimensional
space this says that `z` lies in the plane spanned by independent `x, y` exactly when
`det(x, y, z) = 0`.
-/

public section

namespace Module.Basis

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Over a field, a family of as many vectors as a basis has is linearly independent exactly when
its determinant in that basis is nonzero. -/
theorem det_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι K M) {v : ι → M} :
    e.det v ≠ 0 ↔ LinearIndependent K v := by
  have := Module.Finite.of_basis e
  rw [← isUnit_iff_ne_zero, ← e.is_basis_iff_det]
  exact ⟨And.left, fun hv ↦ ⟨hv, hv.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis e).symm⟩⟩

/-- If the family `v` is linearly independent, the determinant of `v` followed by `x` vanishes
exactly when `x` lies in the span of `v`. -/
theorem det_snoc_eq_zero_iff {n : ℕ} (e : Basis (Fin (n + 1)) K M) {v : Fin n → M}
    (hv : LinearIndependent K v) (x : M) :
    e.det (Fin.snoc v x) = 0 ↔ x ∈ Submodule.span K (Set.range v) := by
  rw [← not_iff_not, ← ne_eq, det_ne_zero_iff, linearIndependent_finSnoc]
  exact and_iff_right hv

end Module.Basis
