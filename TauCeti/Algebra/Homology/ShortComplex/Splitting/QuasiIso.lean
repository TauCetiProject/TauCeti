/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Homology of the inclusions in a split short complex

For a split short complex of complexes in a preadditive category, assume that all three
complexes have homology in degree `i`. Each inclusion induces an isomorphism in degree `i`
if and only if the complementary summand is exact there
(`CategoryTheory.ShortComplex.Splitting.quasiIsoAt_f_iff`,
`CategoryTheory.ShortComplex.Splitting.quasiIsoAt_s_iff`).
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.ShortComplex.Splitting

variable {C ι : Type*} [Category* C] [Preadditive C] {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)} (s : S.Splitting) (i : ι)
  [S.X₁.HasHomology i] [S.X₂.HasHomology i] [S.X₃.HasHomology i]

include s in
/-- In a split short complex, the first map induces an isomorphism at `i` exactly when
the last complex is exact there. -/
theorem quasiIsoAt_f_iff : QuasiIsoAt S.f i ↔ S.X₃.ExactAt i := by
  rw [quasiIsoAt_iff_isIso_homologyMap, exactAt_iff_isZero_homology]
  constructor
  · intro h
    have hg : HomologicalComplex.homologyMap S.g i = 0 := by
      apply zero_of_epi_comp (HomologicalComplex.homologyMap S.f i)
      rw [← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero]
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← s.s_g]
    rw [HomologicalComplex.homologyMap_comp, hg, comp_zero]
  · intro h
    refine ⟨⟨HomologicalComplex.homologyMap s.r i, ?_, ?_⟩⟩
    · rw [← HomologicalComplex.homologyMap_comp, s.f_r, HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, s.r_f,
        HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_id]
      rw [HomologicalComplex.homologyMap_comp,
        h.eq_of_tgt (HomologicalComplex.homologyMap S.g i) 0, zero_comp, sub_zero]

/-- In a split short complex, the section induces an isomorphism at `i` exactly when
the first complex is exact there. -/
theorem quasiIsoAt_s_iff : QuasiIsoAt s.s i ↔ S.X₁.ExactAt i := by
  let t : (ShortComplex.mk s.s s.r s.s_r).Splitting :=
    ⟨S.g, S.f, s.s_g, s.f_r, (add_comm _ _).trans s.id⟩
  exact t.quasiIsoAt_f_iff i

end CategoryTheory.ShortComplex.Splitting
