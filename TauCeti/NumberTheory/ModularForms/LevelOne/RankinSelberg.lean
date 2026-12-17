/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg

import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis

/-!
# The level-one Rankin–Selberg strip residue

For a cusp form on the full modular group, the residue of the strip integral of
`‖f τ‖ ^ 2 * τ.im ^ k * τ.im ^ s` at `s = 1` is `3 / π` times the squared Petersson
norm over the standard fundamental domain. The coefficient comes from the strip residue
theorem for cusp forms with nebentypus. At level one the character is trivial and
the Petersson coset sum has a single term. This limit gives the Petersson side of
the residue identity for the Dirichlet series of squared Fourier coefficients.
-/

public section

open Filter MeasureTheory Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open TauCeti.ModularGroup (unitVerticalStrip)
open scoped MatrixGroups Topology

namespace CuspForm

private theorem gamma1_one_withCenter_eq_top : (Gamma1 1).withCenter = ⊤ := by
  have hΓ : (⊤ : Subgroup SL(2, ℤ)) ≤ Gamma1 1 := Gamma_one_top ▸ Gamma_le_Gamma1 1
  exact top_unique (hΓ.trans (Gamma1 1).le_withCenter)

/-- At level one the Petersson coset sum is the integral over the standard fundamental domain. -/
@[simp]
theorem peterssonInnerCosets_gamma1_one {k : ℤ}
    (f g : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    peterssonInnerCosets f g = peterssonInnerFd f g := by
  let : Subsingleton (SL(2, ℤ) ⧸ (Gamma1 1).withCenter) :=
    QuotientGroup.subsingleton_iff.mpr gamma1_one_withCenter_eq_top
  rw [peterssonInnerCosets_def, Fintype.sum_subsingleton _ (QuotientGroup.mk 1)]
  exact peterssonInner_slash_of_mem_withCenter f g (by simp [gamma1_one_withCenter_eq_top])

/-- The level-one Rankin–Selberg strip residue for any cusp form is `3 / π` times
the real part of its Petersson self-pairing over the standard fundamental domain. -/
theorem tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    Tendsto
      (fun s : ℝ ↦ (s - 1) * ∫ τ in unitVerticalStrip, ‖f τ‖ ^ 2 * τ.im ^ k * τ.im ^ s)
      (𝓝[>] 1) (𝓝 (3 / Real.pi * (peterssonInnerFd f f).re)) := by
  let g := (cuspFormGamma1OneEquiv k).symm f
  have hfun : ⇑g = ⇑f := f.coe_cuspFormGamma1OneEquiv_symm_apply
  have h := tendsto_sub_one_mul_setIntegral_norm_sq_mul_im g.mem_cuspFormCharSpace_one_level_one
  simpa only [gamma1_one_withCenter_eq_top, Subgroup.index_top, Nat.cast_one, mul_one,
    peterssonInnerCosets_gamma1_one, peterssonInnerFd_def, hfun] using h

end CuspForm
