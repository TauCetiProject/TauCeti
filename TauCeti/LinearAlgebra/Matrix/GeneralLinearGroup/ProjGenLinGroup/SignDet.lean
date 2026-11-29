/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant

/-!
# In even positive dimension, `PSL(n, ℝ)` has index two in `PGL(n, ℝ)`

A positive real number has a real `n`-th root, so a real matrix of positive determinant is a scalar
multiple of a matrix of determinant one, and its class in `PGL(n, ℝ)` comes from `PSL(n, ℝ)`. In
odd dimension every class has a representative of positive determinant, since multiplying by `-1`
flips the sign of the determinant, so `PSL(n, ℝ) → PGL(n, ℝ)` is onto.

In even dimension the sign of the determinant is well defined on `PGL(n, ℝ)`, since scaling a
matrix by `λ` multiplies its determinant by the positive number `λⁿ`. This is Mathlib's
`Matrix.ProjGenLinGroup.signDet`. Its kernel is the image of `PSL(n, ℝ)`, because the determinant
of a scalar multiple of a determinant-one matrix is an even power. For nonempty matrices the sign is
onto `{±1}`, so the image of `PSL(n, ℝ)` is a normal subgroup of index two. In every dimension this
image has finite index. For `n = 2` this places the orientation-preserving isometries `PSL(2, ℝ)` of
the hyperbolic plane inside `PGL(2, ℝ)`, whose other coset consists of the orientation-reversing
ones.

## Main results

* `Matrix.ProjGenLinGroup.mk_mem_range_toPGL_of_det_pos`: the class of a real matrix of positive
  determinant lies in the image of `PSL(n, ℝ)`.
* `Matrix.ProjectiveSpecialLinearGroup.toPGL_surjective_of_odd`: in odd dimension the map
  `PSL(n, ℝ) → PGL(n, ℝ)` is onto.
* `Matrix.ProjGenLinGroup.mk_mem_range_toPGL_iff_det_pos`: in even dimension, the class of a real
  matrix lies in the image of `PSL(n, ℝ)` exactly when its determinant is positive.
* `Matrix.ProjGenLinGroup.ker_signDet`: in even dimension, the kernel of the sign of the
  determinant on `PGL(n, ℝ)` is the image of `PSL(n, ℝ)`.
* `Matrix.ProjGenLinGroup.signDet_surjective`: for nonempty matrices of even size over a linearly
  ordered commutative ring, the sign is onto.
* `Matrix.ProjGenLinGroup.index_range_toPGL_eq_two`: for nonempty matrices of even size, the image
  of `PSL(n, ℝ)` has index two in `PGL(n, ℝ)`.

## References

* S. Katok, *Fuchsian Groups*, University of Chicago Press, 1992, Chapter 1.
-/

public section

open scoped MatrixGroups

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Matrix.ProjGenLinGroup

/-- The class in `PGL(n, ℝ)` of a real matrix of positive determinant comes from `PSL(n, ℝ)`. -/
theorem mk_mem_range_toPGL_of_det_pos {g : GL n ℝ} (hg : 0 < (g.det : ℝ)) :
    mk g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range := by
  rw [ProjectiveSpecialLinearGroup.range_toPGL, mk_mem_range_toPGL_iff]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Units.ext (by simp)⟩
  · refine ⟨Units.mk0 ((g.det : ℝ) ^ ((Fintype.card n : ℝ)⁻¹))
      (Real.rpow_pos_of_pos hg _).ne', Units.ext ?_⟩
    simpa using Real.rpow_inv_natCast_pow hg.le Fintype.card_ne_zero

end Matrix.ProjGenLinGroup

namespace Matrix.ProjectiveSpecialLinearGroup

open ProjGenLinGroup

/-- In odd dimension, every class in `PGL(n, ℝ)` comes from `PSL(n, ℝ)`: multiplying a
representative by `-1` makes its determinant positive if it was negative. -/
theorem toPGL_surjective_of_odd (h : Odd (Fintype.card n)) :
    Function.Surjective (toPGL (n := n) (R := ℝ)) := by
  refine MonoidHom.range_eq_top.mp (eq_top_iff.mpr fun x _ ↦ ?_)
  induction x using induction_on with
  | mk g =>
    rcases g.det.ne_zero.lt_or_gt with hg | hg
    · rw [← mul_one (mk g), ← mk_scalar (n := n) (-1), ← map_mul]
      exact mk_mem_range_toPGL_of_det_pos (by simpa [h.neg_one_pow] using hg)
    · exact mk_mem_range_toPGL_of_det_pos hg

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

section Even

variable [Fact (Even (Fintype.card n))]

/-- In even dimension, the class of a real matrix comes from `PSL(n, ℝ)` exactly when its
determinant is positive. -/
theorem mk_mem_range_toPGL_iff_det_pos {g : GL n ℝ} :
    mk g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range ↔ 0 < (g.det : ℝ) := by
  refine ⟨fun hg ↦ ?_, mk_mem_range_toPGL_of_det_pos⟩
  rw [ProjectiveSpecialLinearGroup.range_toPGL, mk_mem_range_toPGL_iff] at hg
  obtain ⟨u, hu⟩ := hg
  exact hu ▸ (Fact.out : Even (Fintype.card n)).pow_pos u.ne_zero

/-- In even dimension, a real projective matrix comes from `PSL(n, ℝ)` exactly when its
determinant is positive. -/
theorem ker_signDet :
    (signDet (n := n) (R := ℝ)).ker =
      (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range := by
  ext x
  induction x using induction_on with
  | mk g =>
    rw [mk_mem_range_toPGL_iff_det_pos, MonoidHom.mem_ker, ← Units.val_inj, val_signDet_mk,
      Units.val_one, sign_eq_one_iff]

/-- Over a linearly ordered commutative ring, for nonempty matrices of even size, the sign of the
determinant is onto `{±1}`. -/
theorem signDet_surjective {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Nonempty n] : Function.Surjective (signDet (n := n) (R := R)) := by
  intro s
  obtain ⟨g, hg⟩ := GeneralLinearGroup.det_surjective (n := n)
    (Units.map (SignType.castHom (α := R)).toMonoidHom s)
  refine ⟨mk g, Units.ext ?_⟩
  rw [val_signDet_mk, hg]
  cases h : (s : SignType) <;> simp_all

/-- For nonempty real matrices of even size, the image of `PSL(n, ℝ)` has index two in
`PGL(n, ℝ)`. -/
theorem index_range_toPGL_eq_two [Nonempty n] :
    (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range.index = 2 := by
  rw [← ker_signDet, Subgroup.index_ker, MonoidHom.range_eq_top.mpr signDet_surjective,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

end Even

/-- The image of `PSL(n, ℝ)` has finite index in `PGL(n, ℝ)`: in even dimension it is the kernel of
the sign of the determinant, and in odd dimension it is everything. -/
instance finiteIndex_range_toPGL :
    (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range.FiniteIndex := by
  rcases Nat.even_or_odd (Fintype.card n) with h | h
  · have : Fact (Even (Fintype.card n)) := ⟨h⟩
    rw [← ker_signDet]
    infer_instance
  · rw [MonoidHom.range_eq_top.mpr (ProjectiveSpecialLinearGroup.toPGL_surjective_of_odd h)]
    infer_instance

end Matrix.ProjGenLinGroup
