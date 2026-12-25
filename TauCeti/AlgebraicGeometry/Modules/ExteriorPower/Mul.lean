/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Sections
import TauCeti.LinearAlgebra.ExteriorPower.OddSquare
import all TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections

/-!
# Exterior multiplication on sections

The comparison from exterior powers of sections to sections of the exterior powers takes wedge
products to the exterior multiplication of sheaves. Over an affine open of a scheme this gives a
multiplicative comparison isomorphism for quasi-coherent modules.
-/

public section

open CategoryTheory MonoidalCategory Opposite TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

/-- At an open of a scheme, the exterior-power unit is the comparison on sections. -/
theorem exteriorPowerUnit_app_eq_exteriorPowerSections (U : X.Opens) (n : ℕ) :
    PresheafOfModules.Hom.app' (R := X.presheaf)
      (SheafOfModules.exteriorPowerUnit (R := X.sheaf) n M) (op U) =
    M.exteriorPowerSections U n := by
  unfold exteriorPowerSections
  -- The ring sheaf obtained from `X.sheaf` is definitionally `X.ringCatSheaf`.
  erw [SheafOfModules.exteriorPowerUnit_def (R := X.sheaf),
    TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app (R := X.sheaf)]
  -- Evaluating the forgetful map at `op U` is the action of `sectionsFunctor U`.
  rfl

/-- The sectionwise exterior-power comparisons preserve exterior multiplication. -/
@[simp]
theorem exteriorPowerMul_app_tmulRight (U : X.Opens) (i j : ℕ)
    (x : ⋀[Γ(X, U)]^i Γ(M, U)) (y : ⋀[Γ(X, U)]^j Γ(M, U)) :
    Hom.app (X := X) (SheafOfModules.exteriorPowerMul (R := X.sheaf) M i j) U
      (tmulRight _ (M.exteriorPowerSections U j y) (M.exteriorPowerSections U i x)) =
    M.exteriorPowerSections U (i + j) (exteriorPower.wedge Γ(X, U) Γ(M, U) i j x y) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ PresheafOfModules.Hom.app' (R := X.presheaf) φ (op U))
      (SheafOfModules.exteriorPowerUnit_mul (R := X.sheaf) M i j))
    (x ⊗ₜ[Γ(X, U)] y)
  -- Evaluate the monoidality identity on the pure tensor in the sectionwise tensor product.
  simp only [_root_.PresheafOfModules.comp_app, PresheafOfModulesOfCommRing.tensorHom_app,
    PresheafOfModulesOfCommRing.exteriorPowerMul_app] at h
  erw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.comp_apply,
    exteriorPowerUnit_app_eq_exteriorPowerSections, exteriorPowerUnit_app_eq_exteriorPowerSections,
    ModuleCat.comp_apply] at h
  -- The last factor is written using `app`, the ring-valued presentation of `app'`.
  have hunit : (SheafOfModules.exteriorPowerUnit (R := X.sheaf) (i + j) M).app (op U) =
      M.exteriorPowerSections U (i + j) := M.exteriorPowerUnit_app_eq_exteriorPowerSections U _
  erw [ModuleCat.comp_apply, hunit] at h
  -- The tensor comparison of sections is the evaluated tensor comparison of `forget`.
  erw [tmulRight_apply]
  refine h.trans (congrArg (M.exteriorPowerSections U (i + j)) (Subtype.ext ?_))
  exact (ModuleCat.exteriorPower.coe_mul_tmul
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) x y).trans
      (exteriorPower.coe_wedge x y).symm

/-- Over any open, an odd-degree exterior section of a quasi-coherent module has square zero. -/
theorem exteriorPowerMul_app_self_eq_zero_of_odd [M.IsQuasicoherent] (U : X.Opens)
    {i : ℕ} (hi : Odd i) (s : Γ((SheafOfModules.exteriorPower X.sheaf i).obj M, U)) :
    Hom.app (SheafOfModules.exteriorPowerMul (R := X.sheaf) M i i) U (tmulRight _ s s) = 0 := by
  refine sections_ext_of_isAffineOpen fun V hV hVU ↦ ?_
  -- The exterior powers use the ring sheaf obtained from `X.sheaf`, namely `X.ringCatSheaf`.
  erw [← Hom.naturality_apply, map_tmulRight, map_zero]
  let E : X.Modules := (SheafOfModules.exteriorPower X.sheaf i).obj M
  obtain ⟨a, ha⟩ := (M.bijective_exteriorPowerSections hV i).surjective
    (E.presheaf.map (homOfLE hVU).op s)
  erw [← ha, exteriorPowerMul_app_tmulRight, exteriorPower.wedge_self_eq_zero_of_odd hi, map_zero]
  rfl

end AlgebraicGeometry.Scheme.Modules
