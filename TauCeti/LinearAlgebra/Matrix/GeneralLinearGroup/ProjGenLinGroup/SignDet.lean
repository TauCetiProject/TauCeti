/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The sign of the determinant on real projective matrices

In even size `n`, the sign of the determinant of a real invertible matrix does not change when the
matrix is multiplied by a nonzero scalar, so it descends to Mathlib's homomorphism
`Matrix.ProjGenLinGroup.signDet : PGL(n, ℝ) →* SignTypeˣ`. A positive real number has a real
`n`-th root, so a projective matrix has a determinant-one representative exactly when its
determinant is positive: the image of `PSL(n, ℝ)` in `PGL(n, ℝ)` is the kernel of `signDet`. For
`n` nonempty there are matrices of negative determinant, so this image has index two.

For `n = 2` this identifies `PSL(2, ℝ)` with the classes of positive determinant in
`PGL(2, ℝ)`; acting on the upper half-plane, these are the orientation-preserving isometries.

## Main results

* `Matrix.ProjGenLinGroup.mk_mem_range_toPGL_iff_det_pos`: the class of `g` lies in the image of
  `PSL(n, ℝ)` exactly when `det g > 0`.
* `Matrix.ProjGenLinGroup.signDet_eq_one_iff` and `Matrix.ProjGenLinGroup.ker_signDet`: the
  kernel of `signDet` is the image of `PSL(n, ℝ)`; in particular `signDet` is `1` on that image
  (`Matrix.ProjGenLinGroup.signDet_toPGL`).
* `Matrix.ProjGenLinGroup.signDet_surjective` and `Matrix.ProjGenLinGroup.index_range_toPGL`:
  for nonempty `n` the sign is surjective and the image of `PSL(n, ℝ)` has index two.

## References

* Svetlana Katok, *Fuchsian Groups*, §1.1.
-/

public section

open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {n : Type*} [Fintype n] [DecidableEq n] [Fact (Even (Fintype.card n))]

/-- In even size, the class of a real invertible matrix has a determinant-one representative
exactly when the determinant of the matrix is positive. -/
theorem mk_mem_range_toPGL_iff_det_pos {g : GL n ℝ} :
    mk g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range ↔
      0 < (g.det : ℝ) := by
  rw [ProjectiveSpecialLinearGroup.range_toPGL, mk_mem_range_toPGL_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu, Units.val_pow_eq_pow_val]
    exact (Fact.out : Even (Fintype.card n)).pow_pos u.ne_zero
  · intro hg
    rcases eq_or_ne (Fintype.card n) 0 with hn | hn
    · -- in size zero every determinant is `1`
      have : IsEmpty n := Fintype.card_eq_zero_iff.mp hn
      exact ⟨1, Units.ext <| by simp [Matrix.det_isEmpty]⟩
    · refine ⟨Units.mk0 ((g.det : ℝ) ^ ((Fintype.card n : ℝ)⁻¹))
        (Real.rpow_pos_of_pos hg _).ne', Units.ext ?_⟩
      simpa using Real.rpow_inv_natCast_pow hg.le hn

/-- In even size, the sign of the determinant of a real projective matrix is `1` exactly when the
matrix has a determinant-one representative. -/
theorem signDet_eq_one_iff {c : PGL(n, ℝ)} :
    signDet c = 1 ↔ c ∈ (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range := by
  induction c using induction_on with
  | mk g =>
    rw [mk_mem_range_toPGL_iff_det_pos, ← Units.val_eq_one, val_signDet_mk, sign_eq_one_iff]

/-- An element of the image of `PSL(n, ℝ)` has positive determinant. -/
@[simp]
theorem signDet_toPGL (q : ProjectiveSpecialLinearGroup n ℝ) :
    signDet (ProjectiveSpecialLinearGroup.toPGL q) = 1 :=
  signDet_eq_one_iff.mpr ⟨q, rfl⟩

/-- In even size, the image of `PSL(n, ℝ)` in `PGL(n, ℝ)` is the kernel of the sign of the
determinant: the projective matrices of positive determinant. -/
theorem ker_signDet :
    (signDet (n := n) (R := ℝ)).ker =
      (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range := by
  ext c
  exact signDet_eq_one_iff

/-- In even nonzero size, there are real projective matrices of either sign of the
determinant. -/
theorem signDet_surjective [Nonempty n] : Function.Surjective (signDet (n := n) (R := ℝ)) := by
  obtain ⟨g, hg⟩ := GeneralLinearGroup.det_surjective (n := n) (R := ℝ) (-1)
  intro s
  rcases hs : (s : SignType) with _ | _ | _
  · exact absurd hs s.ne_zero
  · exact ⟨mk g, Units.ext <| by simp [hs, hg]⟩
  · exact ⟨1, Units.ext <| by simp [hs]⟩

/-- In even nonzero size, the image of `PSL(n, ℝ)` has index two in `PGL(n, ℝ)`. -/
theorem index_range_toPGL [Nonempty n] :
    (ProjectiveSpecialLinearGroup.toPGL (n := n) (R := ℝ)).range.index = 2 := by
  rw [← ker_signDet, Subgroup.index_ker, MonoidHom.range_eq_top.mpr signDet_surjective,
    Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card]
  rfl

end Matrix.ProjGenLinGroup
