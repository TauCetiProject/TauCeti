/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Diamond
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.ArithmeticForm
public import TauCeti.NumberTheory.ModularForms.DiamondOperators

/-!
# Analytic avatars commute with diamonds

For a matrix in `Γ₀(N)` with bottom row `(c,d)`, the point `(cz+d)/N` on the complex torus
is `d` times the point `1/N`. Thus the slash action on the analytic avatar is precomposition
of the multiplicative marking by the power map `[d]`. This works in every weight, at all
positive levels, before imposing any condition at the cusps. When the avatar is a modular
form or a cusp form the comparison specializes to `TauCeti.diamondOp` or
`TauCeti.diamondOpCusp`.

See Deligne and Serre, *Formes modulaires de poids 1*, §2, and Diamond and Shurman,
*A First Course in Modular Forms*, §5.1.
-/

public section

open Complex UpperHalfPlane WeierstrassCurve CongruenceSubgroup TauCeti
open Matrix.SpecialLinearGroup TauCeti.MuMarkedWeierstrassCurve
open scoped MatrixGroups ModularForm

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- For a matrix of `Γ₀(N)` the marking with distinguished point `(cz+d)/N` is
the diamond translate of the standard marking by the lower-right entry. -/
theorem UpperHalfPlane.units_smul_muMarkedWeierstrassCurve (z : ℍ) (γ : Gamma0 N) :
    (Gamma0Map N).toHomUnits γ • z.muMarkedWeierstrassCurve N =
      ofPoint (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection
        ⟨_, mk_weierstrassPoint_denom_div_mem_exactOrder (γ : SL(2, ℤ)) z⟩ := by
  rw [muMarkedWeierstrassCurve_def, ← ofPoint_units_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [PointedWeierstrassCurve.val_units_smul_of_intCast_eq
    (n := (γ : SL(2, ℤ)) 1 1) _ _ (by rw [MonoidHom.coe_toHomUnits, Gamma0Map_apply])]
  -- Remove the exact-order subtype projections before rewriting the curve. The proof of
  -- membership depends on the curve and would otherwise make the rewrite ill-typed.
  change (⟨(z.pointedWeierstrassCurve N).curve,
    (γ : SL(2, ℤ)) 1 1 • (z.pointedWeierstrassCurve N).point⟩ : PointedWeierstrassCurve ℂ) = _
  rw [pointedWeierstrassCurve_def]
  exact smul_left_cancel _ ((smul_mk_zsmul_weierstrassPoint_one_div N γ.property z).trans
    (smul_mk_weierstrassPoint_denom_div N γ z).symm)

namespace TauCeti

variable (f : weakArithmeticForms ℂ N k)

/-- **Diamond equivariance of the analytic avatar** at any weight, including for rules
whose avatars have poles at the cusps. -/
theorem slash_analyticAvatar_eq_analyticAvatar_weakArithmeticDiamond (γ : Gamma0 N) :
    analyticAvatar k f.val ∣[k] (γ : SL(2, ℤ)) =
      analyticAvatar k (weakArithmeticDiamond ℂ N k ((Gamma0Map N).toHomUnits γ) f).val := by
  funext z
  rw [(mem_weakArithmeticForms.mp f.property).slash_analyticAvatar_apply, analyticAvatar_apply,
    weakArithmeticDiamond_apply, units_smul_muMarkedWeierstrassCurve]

/-- If the avatar is a modular form, the arithmetic diamond has avatar given by
the linear diamond operator on modular forms. -/
theorem analyticAvatar_weakArithmeticDiamond (d : (ZMod N)ˣ)
    {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hg : analyticAvatar k f.val = g) :
    analyticAvatar k (weakArithmeticDiamond ℂ N k d f).val = diamondOp k d g := by
  obtain ⟨γ, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  rw [← slash_analyticAvatar_eq_analyticAvatar_weakArithmeticDiamond, hg,
    ModularForm.SL_slash, coe_GL_eq_mapGL, coe_diamondOp k _ γ rfl]

/-- On cuspidal avatars the arithmetic diamond agrees with the cusp-space diamond. -/
theorem analyticAvatar_weakArithmeticDiamond_cuspForm (d : (ZMod N)ˣ)
    {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hg : analyticAvatar k f.val = g) :
    analyticAvatar k (weakArithmeticDiamond ℂ N k d f).val = diamondOpCusp k d g := by
  have h := analyticAvatar_weakArithmeticDiamond f d
    (g := (g : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) (by
      rw [ModularFormClass.coe_modularForm, hg])
  rwa [diamondOp_coe_cuspForm, ModularFormClass.coe_modularForm] at h

end TauCeti
