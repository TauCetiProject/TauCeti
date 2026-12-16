/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Affine rescaling of closed intervals

`TauCeti.iccDiffeomorph` rescales one nondegenerate closed interval to another via
Mathlib's `iccHomeoI` and `contMDiff_iff_comp_subtypeVal_Icc`. In particular,
`TauCeti.iccDiffeomorphI` normalizes the height interval in a product cylinder to
`[0,1]` without losing smoothness at the two ends.
-/

public section

open Set
open scoped Manifold ContDiff Fact.Manifold

namespace TauCeti

variable (a b c d : ℝ) [hab : Fact (a < b)] [hcd : Fact (c < d)] (k : ℕ∞ω)

private theorem contMDiff_rescaleIcc :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) k ((iccHomeoI a b hab.out).trans (iccHomeoI c d hcd.out).symm) := by
  refine contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨(Homeomorph.continuous _), ?_⟩
  simp only [Function.comp_def, Homeomorph.trans_apply, iccHomeoI_symm_apply_coe,
    iccHomeoI_apply_coe]
  exact (contMDiff_const.mul
    ((contMDiff_subtypeVal_Icc.sub contMDiff_const).div_const (b - a))).add contMDiff_const

/-- The increasing affine diffeomorphism from `[a,b]` to `[c,d]`. -/
noncomputable def iccDiffeomorph : Icc a b ≃ₘ^k⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc c d where
  toEquiv := ((iccHomeoI a b hab.out).trans (iccHomeoI c d hcd.out).symm).toEquiv
  contMDiff_toFun := contMDiff_rescaleIcc a b c d k
  contMDiff_invFun := contMDiff_rescaleIcc c d a b k

@[simp]
theorem toHomeomorph_iccDiffeomorph :
    (iccDiffeomorph a b c d k).toHomeomorph =
      (iccHomeoI a b hab.out).trans (iccHomeoI c d hcd.out).symm := (rfl)

@[simp]
theorem coe_iccDiffeomorph_apply (x : Icc a b) :
    (iccDiffeomorph a b c d k x : ℝ) = (d - c) * ((x - a) / (b - a)) + c := by
  rw [← Diffeomorph.coe_toHomeomorph, toHomeomorph_iccDiffeomorph, Homeomorph.trans_apply,
    iccHomeoI_symm_apply_coe, iccHomeoI_apply_coe]

@[simp]
theorem coe_iccDiffeomorph_symm_apply (x : Icc c d) :
    ((iccDiffeomorph a b c d k).symm x : ℝ) = (b - a) * ((x - c) / (d - c)) + a := by
  rw [← Diffeomorph.coe_toHomeomorph_symm, toHomeomorph_iccDiffeomorph,
    Homeomorph.symm_trans_apply, Homeomorph.symm_symm, iccHomeoI_symm_apply_coe,
    iccHomeoI_apply_coe]

@[simp]
theorem iccDiffeomorph_bot : iccDiffeomorph a b c d k ⊥ = ⊥ := by
  ext
  simp

@[simp]
theorem iccDiffeomorph_top : iccDiffeomorph a b c d k ⊤ = ⊤ := by
  ext
  simp [sub_ne_zero.mpr hab.out.ne']

@[simp]
theorem iccDiffeomorph_symm_bot : (iccDiffeomorph a b c d k).symm ⊥ = ⊥ := by
  rw [← iccDiffeomorph_bot a b c d k, Diffeomorph.symm_apply_apply]

@[simp]
theorem iccDiffeomorph_symm_top : (iccDiffeomorph a b c d k).symm ⊤ = ⊤ := by
  rw [← iccDiffeomorph_top a b c d k, Diffeomorph.symm_apply_apply]

/-- Affine rescaling from `[a,b]` to `[0,1]`, including the endpoints. -/
noncomputable def iccDiffeomorphI : Icc a b ≃ₘ^k⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval :=
  iccDiffeomorph a b 0 1 k

@[simp]
theorem toHomeomorph_iccDiffeomorphI :
    (iccDiffeomorphI a b k).toHomeomorph = iccHomeoI a b hab.out := by
  ext x
  simp [iccDiffeomorphI, iccHomeoI_apply_coe, iccHomeoI_symm_apply_coe]

@[simp]
theorem iccDiffeomorphI_bot : iccDiffeomorphI a b k ⊥ = 0 :=
  iccDiffeomorph_bot a b 0 1 k

@[simp]
theorem iccDiffeomorphI_top : iccDiffeomorphI a b k ⊤ = 1 :=
  iccDiffeomorph_top a b 0 1 k

@[simp]
theorem iccDiffeomorphI_symm_zero : (iccDiffeomorphI a b k).symm 0 = ⊥ :=
  iccDiffeomorph_symm_bot a b 0 1 k

@[simp]
theorem iccDiffeomorphI_symm_one : (iccDiffeomorphI a b k).symm 1 = ⊤ :=
  iccDiffeomorph_symm_top a b 0 1 k

end TauCeti
