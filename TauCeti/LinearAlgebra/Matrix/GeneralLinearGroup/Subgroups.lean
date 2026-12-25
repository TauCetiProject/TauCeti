/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Quasisimple
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Projectivization.PSL.Simple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Normal subgroups of the linear groups over a field

When the special linear group is perfect, its simplicity modulo scalars makes it quasisimple.
Thus every normal subgroup of the general linear group contains the determinant kernel or
centralizes it. The latter alternative forces the subgroup to consist of scalars by
`TauCeti.centralizer_elementarySubgroup`.

In degree two, the only possibilities inside the special linear group are the trivial
subgroup, the centre and the whole group. For fields with at least four elements, use
`Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard` for the perfectness hypothesis.
-/

public section

open Matrix Subgroup
open scoped MatrixGroups

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

namespace Matrix.SpecialLinearGroup

/-- Perfect special linear groups of degree at least two are quasisimple. -/
theorem isQuasisimple_of_commutator_eq_top [Nontrivial ι]
    (h : commutator (SpecialLinearGroup ι F) = ⊤) :
    TauCeti.IsQuasisimple (SpecialLinearGroup ι F) :=
  ⟨⟨h⟩, ProjectiveSpecialLinearGroup.isSimpleGroup_of_commutator_eq_top h⟩

end Matrix.SpecialLinearGroup

/-- The determinant realizes the abelianization whenever the special linear group is perfect. -/
theorem Matrix.GeneralLinearGroup.isAbelianization_det {R : Type*} [CommRing R] [Nonempty ι]
    (h : commutator (SpecialLinearGroup ι R) = ⊤) :
    Group.IsAbelianization (det (n := ι) (R := R)) := by
  apply Group.IsAbelianization.of_ker_le det_surjective
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.range_eq_map, ← h,
    map_commutator_eq, commutator_def]
  exact commutator_mono le_top le_top

namespace Subgroup

/-- Classification of the normal subgroups of a perfect `SL₂`. In characteristic two the
first two possibilities coincide. -/
theorem normal_iff_specialLinearGroup_fin_two (N : Subgroup (SL(2, F)))
    (h : _root_.commutator (SL(2, F)) = ⊤) :
    N.Normal ↔ N = ⊥ ∨ N = center (SL(2, F)) ∨ N = ⊤ := by
  constructor
  · intro hN
    by_cases ht : N = ⊤
    · exact Or.inr (Or.inr ht)
    have hZ := (SpecialLinearGroup.isQuasisimple_of_commutator_eq_top h).le_center_of_normal hN ht
    by_cases hneg : (-1 : SL(2, F)) ∈ N
    · exact Or.inr (Or.inl (le_antisymm hZ (SpecialLinearGroup.center_le_iff_neg_one_mem.mpr hneg)))
    left
    refine eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr ?_
    exact (SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp (hZ hx)).resolve_right
      fun he ↦ hneg (he ▸ hx)
  · rintro (rfl | rfl | rfl) <;> infer_instance

/-- A subgroup of `GL` over a field with perfect `SL` is normal exactly when it is central
or contains all matrices of determinant one. -/
theorem normal_iff_generalLinearGroup (N : Subgroup (GL ι F))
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
    refine (hK.le_or_le_centralizer N).symm.imp_left fun hc ↦ ?_
    rw [← TauCeti.centralizer_elementarySubgroup]
    exact hc.trans (centralizer_le TauCeti.elementarySubgroup_le_ker_det)
  · rintro (hc | hk)
    · exact normal_of_le_center hc
    · exact Normal.of_commutator_le _ ((Group.Abelianization.commutator_le_ker _).trans hk)

end Subgroup
