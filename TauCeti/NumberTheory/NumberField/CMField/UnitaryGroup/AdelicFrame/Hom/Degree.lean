/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom

/-!
# Degrees on the space of maps

Let `S` and `T` be hermitian spaces with adelic frames over a CM field `E`, with degrees `e` and
`d` on their coordinates, and give the entry `(i, j)` of a map from `S` to `T` the degree
`d i - e j`. If the rational coordinates of adelic isometries `g` of `S` and `h` of `T` differ from
the identity by matrices raising the degree by at least `k ≥ 0`, so do those of the isometry
`x ↦ h x g⁻¹` of `Hom(S, T)`. If `e` is the grade of a grading of `S` and the form of `T` pairs only
opposite degrees, so does the form of `Hom(S, T)`.

## Main results

* `TauCeti.FramedHermitianSpace.raisesDegree_rationalCoords_hom_onHom_fst_sub_one`,
  `TauCeti.FramedHermitianSpace.raisesDegree_rationalCoords_hom_onHom_snd_sub_one`: the isometry
  `x ↦ h x g⁻¹` raises the degree, at the infinite and at the finite places.
* `TauCeti.FramedHermitianSpace.gram_hom_eq_zero_of_grade_add_ne_zero`: the form of `Hom(S, T)`
  pairs only opposite degrees.
* `TauCeti.FramedHermitianSpace.gram_hom_eq_zero_of_grade_add_pos`: for gradings of `S` and `T`, the
  form of `Hom(S, T)` vanishes at two entries whose degrees have a positive sum.

## References

Adapted from `New.Grading.hasDegreeGe_ratCoordMatrix_onHom_sub_one` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), which is the
case `k = 1`.
-/

public section

open Matrix NumberField TauCeti.GlobalNumberFields
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s') {e : n → ℤ} {d : n' → ℤ} {k : ℤ}

/-- At the infinite places, if the rational coordinates of `g` and `h` differ from the identity by
matrices raising the degrees `e` and `d` by at least `k ≥ 0`, those of `x ↦ h x g⁻¹` differ from the
identity by a matrix raising the degree `d i - e j` of the entries by at least `k`. -/
theorem raisesDegree_rationalCoords_hom_onHom_fst_sub_one
    {p : adelicUnitaryGroup E s × adelicUnitaryGroup E s'}
    (hg : RaisesDegree e k ((S.rationalCoords p.1).1 - 1))
    (hh : RaisesDegree d k ((T.rationalCoords p.2).1 - 1)) (hk : 0 ≤ k) :
    RaisesDegree (fun r : n' × n ↦ d r.1 - e r.2) k
      (((S.hom T).rationalCoords (adelicUnitaryGroup.onHom E s s' p)).1 - 1) := by
  rw [rationalCoords_hom_onHom_fst]
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using
    hh.kronecker_sub_one (hg.inv_sub_one hk).transpose_sub_one hk

/-- At the finite places, if the rational coordinates of `g` and `h` differ from the identity by
matrices raising the degrees `e` and `d` by at least `k ≥ 0`, those of `x ↦ h x g⁻¹` differ from the
identity by a matrix raising the degree `d i - e j` of the entries by at least `k`. -/
theorem raisesDegree_rationalCoords_hom_onHom_snd_sub_one
    {p : adelicUnitaryGroup E s × adelicUnitaryGroup E s'}
    (hg : RaisesDegree e k ((S.rationalCoords p.1).2 - 1))
    (hh : RaisesDegree d k ((T.rationalCoords p.2).2 - 1)) (hk : 0 ≤ k) :
    RaisesDegree (fun r : n' × n ↦ d r.1 - e r.2) k
      (((S.hom T).rationalCoords (adelicUnitaryGroup.onHom E s s' p)).2 - 1) := by
  rw [rationalCoords_hom_onHom_snd]
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using
    hh.kronecker_sub_one (hg.inv_sub_one hk).transpose_sub_one hk

/-- **The form of `Hom(S, T)` pairs only opposite degrees.** Let `Y` grade `S` and let `d` be a
degree on the coordinates of `T` such that `J_T i i' = 0` unless `d(i) + d(i') = 0`, as the grade
of a grading of `T` is (`Matrix.Grading.gram_apply_eq_zero_of_grade_add_ne_zero`). With the degree
`d(i) - grade(j)` on the entry `(i, j)` of a map `S → T`, the form of `Hom(S, T)` vanishes at two
entries whose degrees do not add up to `0`. -/
theorem gram_hom_eq_zero_of_grade_add_ne_zero {X : Type*} [DecidableEq X] {m : ℕ} {N c : E}
    (Y : S.gram.Grading X m N c) (hd : ∀ i i', d i + d i' ≠ 0 → T.gram i i' = 0) {r r' : n' × n}
    (h : d r.1 - Y.grade r.2 + (d r'.1 - Y.grade r'.2) ≠ 0) :
    (S.hom T).gram r r' = 0 := by
  rw [gram_hom, kroneckerMap_apply, transpose_apply]
  by_cases h' : d r.1 + d r'.1 = 0
  · rw [Y.inv_gram_apply_eq_zero_of_grade_add_ne_zero (by omega), mul_zero]
  · rw [hd _ _ h', zero_mul]

/-- For gradings `Y` of `S` and `Y'` of `T`, with the degree `grade'(i) - grade(j)` on the entry
`(i, j)` of a map `S → T`, the form of `Hom(S, T)` vanishes at two entries whose degrees have a
positive sum. This is the condition under which constant terms along the maps of positive degree
are defined. -/
theorem gram_hom_eq_zero_of_grade_add_pos {X X' : Type*} [DecidableEq X] [DecidableEq X']
    {m m' : ℕ} {N c N' c' : E} (Y : S.gram.Grading X m N c) (Y' : T.gram.Grading X' m' N' c')
    (r r' : n' × n) (h : 0 < Y'.grade r.1 - Y.grade r.2 + (Y'.grade r'.1 - Y.grade r'.2)) :
    (S.hom T).gram r r' = 0 :=
  S.gram_hom_eq_zero_of_grade_add_ne_zero T Y
    (fun _ _ ↦ Y'.gram_apply_eq_zero_of_grade_add_ne_zero) h.ne'

end TauCeti.FramedHermitianSpace
