/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.UnitInterval
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Affine rescaling of closed intervals

`TauCeti.iccDiffeomorphI` upgrades Mathlib's `iccHomeoI` to a diffeomorphism of
manifolds with boundary. This normalizes the height interval in a product cylinder
without losing smoothness at the two ends.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable (a b : ℝ) [hab : Fact (a < b)] (k : ℕ∞ω)

/-- Affine rescaling from `[a,b]` to `[0,1]`, including the endpoints. -/
noncomputable def iccDiffeomorphI : Icc a b ≃ₘ^k⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval where
  toEquiv := (iccHomeoI a b hab.out).toEquiv
  contMDiff_toFun := contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨(iccHomeoI a b hab.out).continuous,
      ((contMDiff_subtypeVal_Icc.sub contMDiff_const).div_const (b - a)).congr
        fun x ↦ iccHomeoI_apply_coe a b hab.out x⟩
  contMDiff_invFun := contMDiff_iff_comp_subtypeVal_Icc.mpr
    ⟨(iccHomeoI a b hab.out).symm.continuous,
      ((contMDiff_const.mul contMDiff_subtypeVal_Icc).add contMDiff_const).congr
        fun x ↦ iccHomeoI_symm_apply_coe a b hab.out x⟩

@[simp]
theorem toHomeomorph_iccDiffeomorphI :
    (iccDiffeomorphI a b k).toHomeomorph = iccHomeoI a b hab.out := (rfl)

@[simp]
theorem coe_iccDiffeomorphI_apply (x : Icc a b) :
    (iccDiffeomorphI a b k x : ℝ) = (x - a) / (b - a) :=
  iccHomeoI_apply_coe a b hab.out x

@[simp]
theorem coe_iccDiffeomorphI_symm_apply (x : unitInterval) :
    ((iccDiffeomorphI a b k).symm x : ℝ) = (b - a) * x + a :=
  iccHomeoI_symm_apply_coe a b hab.out x

end TauCeti
