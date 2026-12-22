/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RealClosure.Root
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# In even positive dimension, `PSL(n, R)` has index two in `PGL(n, R)` over a real closed field

Let `R` be a real closed field, such as `ℝ`. For matrices of positive size `n`, every positive
element of `R` has an `n`-th root `r`, so a matrix `g` of positive determinant is `r` times a
matrix of determinant one and its class in `PGL(n, R)` comes from `PSL(n, R)`; the empty matrix
already has determinant one. In odd dimension every nonzero element of `R` has an `n`-th root, so
`PSL(n, R) → PGL(n, R)` is onto.

In even dimension the sign of the determinant is well defined on `PGL(n, R)`, since scaling a
matrix by `λ` multiplies its determinant by the positive element `λⁿ`. This is Mathlib's
`Matrix.ProjGenLinGroup.signDet`. Its kernel is the image of `PSL(n, R)`, because the determinant
of a scalar multiple of a determinant-one matrix is an even power. For nonempty matrices the sign is
onto `{±1}`, so the image of `PSL(n, R)` is a normal subgroup of index two. In every dimension this
image has finite index. For `R = ℝ` and `n = 2` this places the orientation-preserving isometries
`PSL(2, ℝ)` of the hyperbolic plane inside `PGL(2, ℝ)`, whose other coset consists of the
orientation-reversing ones.

## Main results

* `Matrix.ProjGenLinGroup.mk_mem_range_toPGL_of_det_pos`: the class of a matrix of positive
  determinant lies in the image of `PSL(n, R)`.
* `Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_odd`: in odd dimension the map
  `PSL(n, R) → PGL(n, R)` is onto.
* `Matrix.ProjGenLinGroup.exists_toPGL_eq_mk_iff_det_pos`: in even dimension, the class of a matrix
  lies in the image of `PSL(n, R)` exactly when its determinant is positive.
* `Matrix.ProjGenLinGroup.ker_signDet`: in even dimension, the kernel of the sign of the
  determinant on `PGL(n, R)` is the image of `PSL(n, R)`.
* `Matrix.ProjGenLinGroup.signDet_surjective`: for nonempty matrices of even size over a linearly
  ordered commutative ring, the sign is onto.
* `Matrix.ProjectiveSpecialLinearGroup.signDet_toPGL`: in even size over a linearly ordered
  commutative ring, the sign is `1` on the image of `PSL(n, R)`.
* `Matrix.ProjectiveSpecialLinearGroup.index_range_toPGL_eq_two`: for nonempty matrices of even
  size, the image of `PSL(n, R)` has index two in `PGL(n, R)`.
* `Matrix.ProjectiveSpecialLinearGroup.finiteIndex_range_toPGL`: in every dimension, the image of
  `PSL(n, R)` has finite index in `PGL(n, R)`, hence also finite index relative to any subgroup
  (`Matrix.ProjectiveSpecialLinearGroup.isFiniteRelIndex_range_toPGL`).
* `Subgroup.inf_range_toPGL_relIndex_le_two`: the intersection with the image of `PSL(n, R)` has
  relative index at most two in any subgroup of `PGL(n, R)`.

## References

* S. Katok, *Fuchsian Groups*, University of Chicago Press, 1992, Chapter 1.
-/

public section

open scoped MatrixGroups

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Field R] [IsRealClosed R]

namespace Matrix.ProjectiveSpecialLinearGroup

open ProjGenLinGroup

/-- In odd dimension, over a real closed field, every class in `PGL(n, R)` comes from `PSL(n, R)`:
every nonzero element of `R` has an `n`-th root. -/
theorem toPGL_surj_of_odd (h : Odd (Fintype.card n)) :
    Function.Surjective (toPGL (n := n) (R := R)) :=
  toPGL_surj_of_roots fun r ↦ by
    obtain ⟨k, hk⟩ := IsRealClosed.exists_eq_pow_of_odd (r : R) h
    have hk0 : k ≠ 0 := fun hk0 ↦ r.ne_zero (by rw [hk, hk0, zero_pow h.pos.ne'])
    exact ⟨Units.mk0 k hk0, Units.ext (by simp [hk])⟩

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Over an ordered real closed field, the class in `PGL(n, R)` of a matrix of positive determinant
comes from `PSL(n, R)`: in positive dimension `n` the determinant has an `n`-th root, and the empty
matrix already has determinant one. -/
theorem mk_mem_range_toPGL_of_det_pos {g : GL n R} (hg : 0 < (g.det : R)) :
    mk g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := R)).range := by
  rw [ProjectiveSpecialLinearGroup.range_toPGL, mk_mem_range_toPGL_iff]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Units.ext (by simp)⟩
  obtain ⟨r, hr, hrn⟩ := IsRealClosed.exists_pos_pow_eq_of_pos hg (Fintype.card_ne_zero (α := n))
  exact ⟨Units.mk0 r hr.ne', Units.ext (by simp [hrn])⟩

section Even

variable [Fact (Even (Fintype.card n))]

/-- In even dimension, over an ordered real closed field, a projective matrix `mk g` is the image
of an element of `PSL(n, R)` exactly when `det g` is positive. -/
@[simp]
theorem exists_toPGL_eq_mk_iff_det_pos {g : GL n R} :
    (∃ s, ProjectiveSpecialLinearGroup.toPGL s = mk g) ↔ 0 < (g.det : R) := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ MonoidHom.mem_range.mp (mk_mem_range_toPGL_of_det_pos hg)⟩
  rw [← MonoidHom.mem_range, ProjectiveSpecialLinearGroup.range_toPGL,
    mk_mem_range_toPGL_iff] at hg
  obtain ⟨u, hu⟩ := hg
  rw [← hu, Units.val_pow_eq_pow_val]
  exact (Fact.out : Even (Fintype.card n)).pow_pos u.ne_zero

/-- In even dimension, over an ordered real closed field, the kernel of the sign of the determinant
`signDet : PGL(n, R) →* SignTypeˣ` is the image of `PSL(n, R)` under `toPGL`. -/
theorem ker_signDet :
    (signDet (n := n) (R := R)).ker =
      (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := R)).range := by
  ext x
  induction x using induction_on with
  | mk g =>
    rw [MonoidHom.mem_ker, ← Units.val_eq_one, val_signDet_mk, sign_eq_one_iff,
      MonoidHom.mem_range, exists_toPGL_eq_mk_iff_det_pos]

end Even

end Matrix.ProjGenLinGroup

namespace Matrix.ProjGenLinGroup

/-- Over a linearly ordered commutative ring, for nonempty matrices of even size, the sign of the
determinant is onto `{±1}`. -/
theorem signDet_surjective {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fact (Even (Fintype.card n))] [Nonempty n] :
    Function.Surjective (signDet (n := n) (R := R)) := by
  intro s
  obtain ⟨g, hg⟩ := GeneralLinearGroup.det_surjective (n := n)
    (Units.map (SignType.castHom (α := R)).toMonoidHom s)
  refine ⟨mk g, Units.ext ?_⟩
  rw [val_signDet_mk, hg]
  cases h : (s : SignType) <;> simp_all

end Matrix.ProjGenLinGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- Over a linearly ordered commutative ring, in even dimension, the sign of the determinant is `1`
on the image of `PSL(n, R)`. -/
@[simp]
theorem signDet_toPGL {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fact (Even (Fintype.card n))] (q : ProjectiveSpecialLinearGroup n R) :
    ProjGenLinGroup.signDet (toPGL q) = 1 := by
  induction q using QuotientGroup.induction_on with
  | H g => exact Units.ext <| by simp

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

open ProjGenLinGroup

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Over an ordered real closed field, for nonempty matrices of even size, the image of `PSL(n, R)`
has index two in `PGL(n, R)`. -/
theorem index_range_toPGL_eq_two [Fact (Even (Fintype.card n))] [Nonempty n] :
    (toPGL (n := n) (R := R)).range.index = 2 := by
  rw [← ker_signDet, Subgroup.index_ker, MonoidHom.range_eq_top.mpr signDet_surjective,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- Over an ordered real closed field, the image of `PSL(n, R)` has finite index in `PGL(n, R)`: in
even dimension it is the kernel of the sign of the determinant, and in odd dimension it is
everything. -/
instance finiteIndex_range_toPGL : (toPGL (n := n) (R := R)).range.FiniteIndex := by
  rcases Nat.even_or_odd (Fintype.card n) with h | h
  · have : Fact (Even (Fintype.card n)) := ⟨h⟩
    rw [← ker_signDet]
    infer_instance
  · rw [MonoidHom.range_eq_top.mpr (toPGL_surj_of_odd h)]
    infer_instance

/-- Over an ordered real closed field, the image of `PSL(n, R)` has finite index relative to every
subgroup `K` of `PGL(n, R)`, since it has finite index in `PGL(n, R)`. -/
instance isFiniteRelIndex_range_toPGL (K : Subgroup PGL(n, R)) :
    (toPGL (n := n) (R := R)).range.IsFiniteRelIndex K :=
  Subgroup.isFiniteRelIndex_of_finiteIndex

end Matrix.ProjectiveSpecialLinearGroup

namespace Subgroup

open Matrix.ProjectiveSpecialLinearGroup Matrix.ProjGenLinGroup

/-- Over a real closed field, the intersection of any subgroup of `PGL(n, R)` with
the image of `PSL(n, R)` has relative index at most two. -/
theorem inf_range_toPGL_relIndex_le_two (K : Subgroup PGL(n, R)) :
    (K ⊓ (toPGL (n := n) (R := R)).range).relIndex K ≤ 2 := by
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := R)
  let := o
  have : IsStrictOrderedRing R := ho
  rcases Nat.even_or_odd (Fintype.card n) with heven | hodd
  · have : Fact (Even (Fintype.card n)) := ⟨heven⟩
    rw [inf_comm, inf_relIndex_right, ← ker_signDet, relIndex_ker]
    calc
      _ ≤ Nat.card SignTypeˣ :=
        Nat.card_le_card_of_injective _ (K.map (signDet (n := n) (R := R))).subtype_injective
      _ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  · rw [MonoidHom.range_eq_top.mpr (toPGL_surj_of_odd hodd), inf_top_eq, relIndex_self]
    norm_num

end Subgroup
