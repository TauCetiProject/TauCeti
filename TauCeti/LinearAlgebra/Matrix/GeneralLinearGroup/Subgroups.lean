/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Subgroups
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Normal subgroups of the general linear group over a field

When the special linear group is perfect, its simplicity modulo scalars makes it quasisimple.
Thus every normal subgroup of the general linear group contains the determinant kernel or
centralizes it. The latter alternative forces the subgroup to consist of scalars by
`TauCeti.centralizer_elementarySubgroup`.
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

end Subgroup
