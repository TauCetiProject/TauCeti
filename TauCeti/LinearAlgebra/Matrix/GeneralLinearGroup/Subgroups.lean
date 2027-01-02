/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Subgroups
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Normal subgroups of the general linear group over a field

When the special linear group is perfect, its simplicity modulo scalars makes it quasisimple.
Thus every normal subgroup of the general linear group contains the determinant kernel or
centralizes it. The latter alternative forces the subgroup to consist of scalars by
`TauCeti.centralizer_elementarySubgroup`.

For `GL₂` a direct argument shows that a normal subgroup that contains a nontrivial upper
unitriangular matrix contains the determinant kernel, also over the fields with two and three
elements, where the special linear group is not perfect.

## Main results

* `Subgroup.normal_iff_le_center_or_ker_det_le`: a subgroup is normal exactly when it is central or
  contains the determinant kernel, if the special linear group is perfect.
* `Subgroup.ker_det_le_of_upperRightHom_mem`: the result for `GL₂`.
-/

public section

open Matrix Subgroup
open scoped MatrixGroups

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

namespace Subgroup

/-- A subgroup of `GL` over a field with perfect `SL` is normal exactly when it is central
or contains all matrices of determinant one. -/
theorem normal_iff_le_center_or_ker_det_le (N : Subgroup (GL ι F))
    (h : _root_.commutator (SpecialLinearGroup ι F) = ⊤) :
    N.Normal ↔ N ≤ center (GL ι F) ∨ GeneralLinearGroup.det.ker ≤ N := by
  constructor
  · intro hN
    cases subsingleton_or_nontrivial ι
    · right
      rw [← SpecialLinearGroup.range_toGL_eq_ker_det]
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x 1, map_one]
      exact N.one_mem
    have hK : TauCeti.IsQuasisimple (GeneralLinearGroup.det (n := ι) (R := F)).ker := by
      exact SpecialLinearGroup.toGLKerEquiv.isQuasisimple_congr.mp
        (SpecialLinearGroup.isQuasisimple_of_commutator_eq_top h)
    have hd := hK.le_or_le_centralizer N le_normalizer_of_normal le_normalizer_of_normal
    refine hd.symm.imp_left fun hc ↦ ?_
    rw [← TauCeti.centralizer_elementarySubgroup]
    exact hc.trans (centralizer_le TauCeti.elementarySubgroup_le_ker_det)
  · rintro (hc | hk)
    · exact normal_of_le_center hc
    · exact Normal.of_commutator_le _ ((Group.Abelianization.commutator_le_ker _).trans hk)

/-- A normal subgroup of `GL₂` over a field that contains a nontrivial upper unitriangular matrix
contains all matrices of determinant one. -/
theorem ker_det_le_of_upperRightHom_mem {N : Subgroup (GL (Fin 2) F)} [N.Normal] {x : F}
    (hx : x ≠ 0) (h : GeneralLinearGroup.upperRightHom x ∈ N) :
    GeneralLinearGroup.det.ker ≤ N := by
  -- The conjugates by diagonal matrices are all the upper unitriangular matrices.
  have hN (y : F) : GeneralLinearGroup.upperRightHom y ∈ N := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hc := ‹N.Normal›.conj_mem _ h
      (TauCeti.GL2Borel.mk (Units.mk0 (y / x) (div_ne_zero hy hx)) 1 0)
    rw [GeneralLinearGroup.upperRightHom_conj_of_upperTriangular (by simp)] at hc
    convert hc using 2
    simp [hx]
  -- So `N` contains the transvections, which generate the matrices of determinant one.
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.range_eq_map, map_le_iff_le_comap,
    ← SpecialLinearGroup.elementary_eq_top_of_field, SpecialLinearGroup.elementary_le_iff]
  intro i j hij c
  rw [mem_comap, TauCeti.toGL_transvection_eq_transvectionUnit]
  have hconj := ‹N.Normal›.conj_mem _ (hN c) (TauCeti.GL2WeylElement F)
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine (congrArg (· ∈ N) (GeneralLinearGroup.ext fun i j ↦ ?_)).mpr (hN c)
    fin_cases i <;> fin_cases j <;> simp [transvection]
  · refine (congrArg (· ∈ N) (GeneralLinearGroup.ext fun i j ↦ ?_)).mpr hconj
    fin_cases i <;> fin_cases j <;>
      simp [transvection, Matrix.mul_apply, Fin.sum_univ_two]
  · exact absurd rfl hij

end Subgroup
