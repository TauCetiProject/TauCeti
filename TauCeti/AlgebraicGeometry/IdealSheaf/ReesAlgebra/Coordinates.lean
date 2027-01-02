/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit

/-!
# Coordinates for the Rees module comparison

To compute the direct image of the Rees sheaf, we relate pullback along the comparison
of Rees schemes to the map on total Rees algebras. This identifies the geometric map
on affine sections with the tensor comparison. The resulting equivalence
`reesModuleSheafSectionsEquiv` decomposes these sections into the ideal powers acting
on the original module of sections, as used in the proof of formal functions
(Stacks Project, Lemma 30.20.1, Tag 02O8).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData)

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra

variable (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)

/-- On an affine open, the direct image of the pullback to the Rees scheme is extension
of scalars to the total Rees algebra. -/
def reesPullbackSectionsEquiv :
    Γ(((total).obj I.reesAlgebra).obj.X, U) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(X, U)]
      Γ((Modules.pushforward I.reesSpecToBase).obj
        ((Modules.pullback I.reesSpecToBase).obj M), U) := by
  let p := I.reesSpecToBase
  letI := (p.app U).hom.toAlgebra
  let a : Γ(((total).obj I.reesAlgebra).obj.X, U) ≃ₗ[Γ(X, U)]
      Γ(p.pushforwardStructureAlgebra.X, U) :=
    @AlgEquiv.toLinearEquiv _ _ _ _ _ _ (inferInstance : Module Γ(X, U)
      Γ(((total).obj I.reesAlgebra).obj.X, U)) (inferInstance : Module Γ(X, U)
      Γ(p.pushforwardStructureAlgebra.X, U)) (CommMon.sectionsAlgEquiv I.reesSpecPushforwardIso U)
  let b := Modules.pushforwardUnitSectionsLinearEquiv p U
  let e : Γ(I.reesSpec, p ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(I.reesSpec, p ⁻¹ᵁ U)]
      Γ((Modules.pullback p).obj M, p ⁻¹ᵁ U) := p.pullbackSectionsEquiv M hU (hU.preimage p)
  letI : Module Γ(X, U) Γ((Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    inferInstanceAs (Module Γ(X, U) Γ((Modules.pushforward p).obj ((Modules.pullback p).obj M), U))
  have : IsScalarTower Γ(X, U) Γ(I.reesSpec, p ⁻¹ᵁ U)
      Γ((Modules.pullback p).obj M, p ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_smul fun r s ↦ (pushforward_obj_smul p _ r s).symm
  exact ((a.trans b).rTensor Γ(M, U)).trans (e.restrictScalars Γ(X, U))

/-- A pure tensor gives the corresponding regular function times a pulled-back section. -/
@[simp↓]
theorem reesPullbackSectionsEquiv_tmul
    (x : Γ(((total).obj I.reesAlgebra).obj.X, U)) (s : Γ(M, U)) :
    I.reesPullbackSectionsEquiv M hU (x ⊗ₜ s) =
      I.reesSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U
        (CommMon.sectionsAlgHom I.reesSpecPushforwardIso.hom U x) •
          I.reesSpecToBase.pullbackSections M U s := by
  let p := I.reesSpecToBase
  let := (p.app U).hom.toAlgebra
  let a := CommMon.sectionsAlgHom I.reesSpecPushforwardIso.hom U x
  let b := p.pushforwardStructureAlgebraSectionsRingEquiv U a
  let e : Γ(I.reesSpec, p ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(I.reesSpec, p ⁻¹ᵁ U)]
      Γ((Modules.pullback p).obj M, p ⁻¹ᵁ U) := p.pullbackSectionsEquiv M hU (hU.preimage p)
  have he : e ((1 : Γ(I.reesSpec, p ⁻¹ᵁ U)) ⊗ₜ s) = p.pullbackSections M U s :=
    p.pullbackSectionsEquiv_one_tmul M hU (hU.preimage p) s
  erw [reesPullbackSectionsEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.rTensor_tmul, LinearEquiv.trans_apply,
    Modules.pushforwardUnitSectionsLinearEquiv_apply]
  have hb : e (b ⊗ₜ s) = b • p.pullbackSections M U s := by
    rw [← he, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  dsimp only [b, a, p] at hb
  rw [Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply] at hb ⊢
  erw [← CommMon.sectionsAlgEquiv_apply] at hb ⊢
  exact hb

local notation "q" => @reesSpecMapOfLE _ I ⊤ le_top
local notation "T" => (⊤ : X.IdealSheafData)

/-- In affine coordinates the direct image of the geometric comparison is the tensor
comparison. The last isomorphism identifies the composite projection with the projection
from the Rees scheme of the unit ideal. -/
theorem reesModuleComparison_app_reesPullbackSectionsEquiv
    (z : Γ(((total).obj I.reesAlgebra).obj.X, U) ⊗[Γ(X, U)] Γ(M, U)) :
    let N := (Modules.pullback (T).reesSpecToBase).obj M
    let e := (Modules.pushforwardComp q I.reesSpecToBase).app N ≪≫
      (Modules.pushforwardCongr (reesSpecMapOfLE_toBase (I := I) le_top)).app N
    (((Modules.pushforward I.reesSpecToBase).map (I.reesModuleComparison M) ≫ e.hom).appₗ U)
      (I.reesPullbackSectionsEquiv M hU z) =
        (T).reesPullbackSectionsEquiv M hU (I.reesTensorComparison U Γ(M, U) z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x s =>
    rw [Modules.Hom.appₗ_apply, Modules.Hom.comp_app_apply, Modules.pushforward_map_app,
      reesPullbackSectionsEquiv_tmul, reesTensorComparison_tmul]
    erw [(T).reesPullbackSectionsEquiv_tmul M hU _ s]
    have hm := I.reesModuleComparison_app_pullbackSectionsLE M (U := U) le_rfl s
    rw [Hom.pullbackSectionsLE_self] at hm
    have hs := map_smul ((I.reesModuleComparison M).appₗ (I.reesSpecToBase ⁻¹ᵁ U))
      (I.reesSpecToBase.pushforwardStructureAlgebraSectionsRingEquiv U
        (CommMon.sectionsAlgHom I.reesSpecPushforwardIso.hom U x))
      (I.reesSpecToBase.pullbackSections M U s)
    rw [Modules.Hom.appₗ_apply, Modules.Hom.appₗ_apply, hm] at hs
    erw [hs]
    have hn := congrArg (fun f ↦ CommMon.sectionsAlgHom f U x)
      (reesSpecPushforwardIso_hom_naturality (I := I) le_top)
    simp only [CommMon.sectionsAlgHom_comp, AlgHom.comp_apply] at hn
    erw [Hom.pullbackSectionsLE_apply, Hom.pushforwardComp_app_smul I.reesSpecToBase q _
      (reesSpecMapOfLE_toBase le_top), hn, CommMon.sectionsAlgHom_apply
      ((total).map (reesAlgebraHomOfLE (I := I) le_top)).hom]

/-- The image on an affine open is the image of the tensor comparison, expressed in
the coordinates of the affine line. -/
theorem range_reesModuleSheafToLine_appₗ :
    LinearMap.range ((I.reesModuleSheafToLine M).appₗ U) =
      (LinearMap.range (I.reesTensorComparison U Γ(M, U))).map
        ((T).reesPullbackSectionsEquiv M hU).toLinearMap := by
  let N := (Modules.pullback (T).reesSpecToBase).obj M
  let e := (Modules.pushforwardComp q I.reesSpecToBase).app N ≪≫
    (Modules.pushforwardCongr (reesSpecMapOfLE_toBase (I := I) le_top)).app N
  let c := (Modules.pushforward I.reesSpecToBase).map (I.reesModuleComparison M)
  have hc : ((T).reesPullbackSectionsEquiv M hU).toLinearMap ∘ₗ
      I.reesTensorComparison U Γ(M, U) =
      (c ≫ e.hom).appₗ U ∘ₗ (I.reesPullbackSectionsEquiv M hU).toLinearMap :=
    LinearMap.ext fun z ↦ (I.reesModuleComparison_app_reesPullbackSectionsEquiv M hU z).symm
  rw [← LinearMap.range_comp, hc, LinearEquiv.range_comp, reesModuleSheafToLine_def]
  simp only [Modules.Hom.appₗ_comp, LinearMap.range_comp]
  congr 1
  apply SetLike.coe_injective
  simp only [LinearMap.coe_range, Modules.Hom.coe_appₗ, c, Modules.pushforward_map_app]
  exact I.range_reesModuleSheafι_app M (hU.preimage I.reesSpecToBase)

open DirectSum

/-- Over an affine open, sections of the direct image of the Rees sheaf decompose
as the direct sum of the powers of the ideal acting on sections of the module. -/
def reesModuleSheafSectionsEquiv :
    letI : Module Γ(X, U) Γ(I.reesModuleSheaf M, I.reesSpecToBase ⁻¹ᵁ U) :=
      inferInstanceAs (Module Γ(X, U)
        Γ((Modules.pushforward I.reesSpecToBase).obj (I.reesModuleSheaf M), U))
    Γ(I.reesModuleSheaf M, I.reesSpecToBase ⁻¹ᵁ U) ≃ₗ[Γ(X, U)]
      ⨁ n : ℕ, ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U))) :=
  (LinearEquiv.ofInjective ((I.reesModuleSheafToLine M).appₗ U) (by
    rw [Modules.Hom.coe_appₗ]
    exact Modules.Hom.app_injective_of_mono _ _)) ≪≫ₗ
  (((T).reesPullbackSectionsEquiv M hU).ofSubmodules _ _
    (I.range_reesModuleSheafToLine_appₗ M hU).symm).symm.trans
      (I.rangeReesTensorComparisonEquiv hU Γ(M, U))

/-- The degree-`n` component is the coefficient of the section on the affine line. -/
@[simp]
theorem reesModuleSheafSectionsEquiv_apply
    (s : Γ((Modules.pushforward I.reesSpecToBase).obj (I.reesModuleSheaf M), U)) (n : ℕ) :
    (I.reesModuleSheafSectionsEquiv M hU s n : Γ(M, U)) =
      (hU.reesTopTensorEquiv Γ(M, U) (((T).reesPullbackSectionsEquiv M hU).symm
        ((I.reesModuleSheafToLine M).app U s))).coeff n := by
  erw [reesModuleSheafSectionsEquiv, LinearEquiv.trans_apply]
  simp only [LinearEquiv.trans_apply, rangeReesTensorComparisonEquiv_apply,
    LinearEquiv.ofSubmodules_symm_apply]
  erw [LinearEquiv.ofInjective_apply, Modules.Hom.appₗ_apply]

/-- A homogeneous summand maps to its monomial on the affine line. -/
@[simp↓]
theorem reesTopTensorEquiv_reesModuleSheafSectionsEquiv_symm_lof (n : ℕ)
    (m : ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)))) :
    hU.reesTopTensorEquiv Γ(M, U) (((T).reesPullbackSectionsEquiv M hU).symm
      ((I.reesModuleSheafToLine M).app U ((I.reesModuleSheafSectionsEquiv M hU).symm
        (lof Γ(X, U) ℕ (fun i ↦ ↥((I.ideal ⟨U, hU⟩) ^ i •
          (⊤ : Submodule Γ(X, U) Γ(M, U)))) n m)))) =
      PolynomialModule.single Γ(X, U) n (m : Γ(M, U)) := by
  rw [← I.reesTopTensorEquiv_rangeReesTensorComparisonEquiv_symm_lof hU Γ(M, U) n m]
  ext k
  erw [← reesModuleSheafSectionsEquiv_apply, ← rangeReesTensorComparisonEquiv_apply]
  simp only [LinearEquiv.apply_symm_apply]

variable {V : X.Opens} (hV : IsAffineOpen V)

local notation "P" => Functor.obj (Modules.pushforward (reesSpecToBase I)) (reesModuleSheaf I M)
local notation "L" => Functor.obj (Modules.pushforward (reesSpecToBase T))
  (Functor.obj (Modules.pullback (reesSpecToBase T)) M)

/-- Restriction of a pure tensor on the Rees scheme restricts both factors. -/
theorem reesPullbackSectionsEquiv_naturality_tmul (j : V ⟶ U)
    (x : Γ(((total).obj I.reesAlgebra).obj.X, U)) (s : Γ(M, U)) :
    ((Modules.pushforward I.reesSpecToBase).obj
      ((Modules.pullback I.reesSpecToBase).obj M)).presheaf.map j.op
        (I.reesPullbackSectionsEquiv M hU (x ⊗ₜ s)) =
      I.reesPullbackSectionsEquiv M hV
        ((((total).obj I.reesAlgebra).obj.restrictSections j x) ⊗ₜ M.presheaf.map j.op s) := by
  rw [reesPullbackSectionsEquiv_tmul, reesPullbackSectionsEquiv_tmul,
    CommMon.sectionsAlgHom_restrictSections]
  rw [← I.reesSpecToBase.pullbackSections_restrict M U j s]
  rw [Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply, CommMon.restrictSections_apply]
  let p := I.reesSpecToBase
  -- Pushforward restriction is definitionally pullback module restriction on the preimages.
  exact ((Modules.pullback p).obj M).map_smul ((TopologicalSpace.Opens.map p.base).map j)
    (CommMon.sectionsAlgHom I.reesSpecPushforwardIso.hom U x) (p.pullbackSections M U s)

private theorem lineCoeff_naturality (j : V ⟶ U) (s : Γ(L, U)) (n : ℕ) :
    (hV.reesTopTensorEquiv Γ(M, V) (((T).reesPullbackSectionsEquiv M hV).symm
      ((L).presheaf.map j.op s))).coeff n =
    M.presheaf.map j.op ((hU.reesTopTensorEquiv Γ(M, U)
      (((T).reesPullbackSectionsEquiv M hU).symm s)).coeff n) := by
  obtain ⟨z, rfl⟩ := ((T).reesPullbackSectionsEquiv M hU).surjective s
  rw [LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, PolynomialModule.coeff_add, _root_.add_apply, hx, hy]
  | tmul x m =>
    rw [reesPullbackSectionsEquiv_naturality_tmul T M hU hV, LinearEquiv.symm_apply_apply]
    simp only [IsAffineOpen.reesTopTensorEquiv_tmul, PolynomialModule.smul_single_apply,
      zero_le, ↓reduceIte, Nat.sub_zero]
    -- The restriction lemma uses homOfLE j.le where the tensor formula uses j.
    erw [reesAlgebraTotalSectionsEquiv_restrictSections T hV hU j.le]
    -- Coercion to polynomials unfolds the top ideal on the affine open.
    erw [_root_.reesAlgebra.coe_map]
    rw [Polynomial.coeff_map]
    exact (M.map_smul j _ m).symm

/-- Restricting a Rees section restricts each homogeneous coefficient. -/
theorem reesModuleSheafSectionsEquiv_naturality (j : V ⟶ U) (s : Γ(P, U)) (n : ℕ) :
    (I.reesModuleSheafSectionsEquiv M hV ((P).presheaf.map j.op s) n : Γ(M, V)) =
      M.presheaf.map j.op (I.reesModuleSheafSectionsEquiv M hU s n : Γ(M, U)) := by
  rw [reesModuleSheafSectionsEquiv_apply, reesModuleSheafSectionsEquiv_apply,
    (I.reesModuleSheafToLine M).naturality_apply]
  exact lineCoeff_naturality M hU hV j _ n

end

end AlgebraicGeometry.Scheme.IdealSheafData
