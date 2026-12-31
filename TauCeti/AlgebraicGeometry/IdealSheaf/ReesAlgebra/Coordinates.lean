/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.TensorProduct
public import TauCeti.AlgebraicGeometry.RelativeSpec.Unit
import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Pullback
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

/-- The total Rees algebra identifies with the function algebra of the Rees projection. -/
def reesSpecPushforwardIso :
    ((total).obj I.reesAlgebra).obj ≅ I.reesSpecToBase.pushforwardStructureAlgebra :=
  have : IsIso (Hom.pushforwardStructureAlgebraMap (eqToHom I.reesSpec_def)
      I.reesSpecToBase_def.symm) :=
    (Hom.isIso_pushforwardStructureAlgebraMap_iff _ _).mpr fun _ ↦ by infer_instance
  ((total).obj I.reesAlgebra).obj.relativeSpecPushforwardIso.symm ≪≫
    asIso (Hom.pushforwardStructureAlgebraMap (eqToHom I.reesSpec_def)
      I.reesSpecToBase_def.symm)

/-- The forward map sends a Rees section to the corresponding regular function via
the unit of the relative spectrum equivalence. -/
theorem reesSpecPushforwardIso_hom :
    I.reesSpecPushforwardIso.hom =
      ((total).obj I.reesAlgebra).obj.relativeSpecPushforwardIso.inv ≫
        Hom.pushforwardStructureAlgebraMap (eqToHom I.reesSpec_def) I.reesSpecToBase_def.symm :=
  (rfl)

variable {I} {J : X.IdealSheafData} (h : I ≤ J)

/-- Under the function algebra identifications, comparison pulls functions back by
the inclusion of total Rees algebras. -/
@[reassoc]
theorem reesSpecPushforwardIso_hom_naturality :
    I.reesSpecPushforwardIso.hom ≫
      Hom.pushforwardStructureAlgebraMap (reesSpecMapOfLE h) (reesSpecMapOfLE_toBase h) =
    ((total).map (reesAlgebraHomOfLE h)).hom ≫ J.reesSpecPushforwardIso.hom := by
  let f := ((total).map (reesAlgebraHomOfLE h)).hom
  have he : reesSpecMapOfLE h ≫ eqToHom I.reesSpec_def =
      eqToHom J.reesSpec_def ≫ CommMon.relativeSpecMap f := by
    simp [reesSpecMapOfLE_def, f]
  rw [reesSpecPushforwardIso_hom, reesSpecPushforwardIso_hom, Category.assoc,
    ← Hom.pushforwardStructureAlgebraMap_comp, Iso.inv_comp_eq, ← Category.assoc,
    ← CommMon.relativeSpecPushforwardIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id_assoc, ← Hom.pushforwardStructureAlgebraMap_comp]
  congr 1

variable (I) (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)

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
    erw [Hom.pushforwardComp_app_smul_pullbackSectionsLE I.reesSpecToBase q M
      (reesSpecMapOfLE_toBase le_top), hn, CommMon.sectionsAlgHom_apply
      ((total).map (reesAlgebraHomOfLE (I := I) le_top)).hom]

/-- The direct image of the Rees module sits in the direct image from the affine line. -/
def reesModuleSheafToLine :
    (Modules.pushforward I.reesSpecToBase).obj (I.reesModuleSheaf M) ⟶
      (Modules.pushforward (T).reesSpecToBase).obj
        ((Modules.pullback (T).reesSpecToBase).obj M) :=
  let N := (Modules.pullback (T).reesSpecToBase).obj M
  (Modules.pushforward I.reesSpecToBase).map (I.reesModuleSheafι M) ≫
    ((Modules.pushforwardComp q I.reesSpecToBase).app N ≪≫
      (Modules.pushforwardCongr (reesSpecMapOfLE_toBase (I := I) le_top)).app N).hom

omit [M.IsQuasicoherent] in
/-- The inclusion on the base is the direct image of the Rees sheaf inclusion,
followed by the canonical identification of direct images. -/
theorem reesModuleSheafToLine_def :
    let N := (Modules.pullback (T).reesSpecToBase).obj M
    I.reesModuleSheafToLine M =
      (Modules.pushforward I.reesSpecToBase).map (I.reesModuleSheafι M) ≫
        ((Modules.pushforwardComp q I.reesSpecToBase).app N ≪≫
          (Modules.pushforwardCongr (reesSpecMapOfLE_toBase (I := I) le_top)).app N).hom :=
  (rfl)

omit [M.IsQuasicoherent] in
instance mono_reesModuleSheafToLine : Mono (I.reesModuleSheafToLine M) := by
  rw [reesModuleSheafToLine_def]
  infer_instance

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
  rw [← LinearMap.range_comp, hc, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    reesModuleSheafToLine_def, Modules.Hom.appₗ_comp, Modules.Hom.appₗ_comp,
    LinearMap.range_comp, LinearMap.range_comp]
  congr 1
  apply SetLike.coe_injective
  simp only [LinearMap.coe_range, Modules.Hom.coe_appₗ, c, Modules.pushforward_map_app]
  exact I.range_reesModuleSheafι_app M (hU.preimage I.reesSpecToBase)

open DirectSum

/-- Over an affine open, sections of the direct image of the Rees sheaf decompose
as the direct sum of the powers of the ideal acting on sections of the module. -/
def reesModuleSheafSectionsEquiv :
    Γ((Modules.pushforward I.reesSpecToBase).obj (I.reesModuleSheaf M), U) ≃ₗ[Γ(X, U)]
      ⨁ n : ℕ, ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U))) :=
  (LinearEquiv.ofInjective ((I.reesModuleSheafToLine M).appₗ U) (by
    rw [Modules.Hom.coe_appₗ]
    exact Modules.Hom.app_injective_of_mono _ _)) ≪≫ₗ
  (((T).reesPullbackSectionsEquiv M hU).ofSubmodules _ _
    (I.range_reesModuleSheafToLine_appₗ M hU).symm).symm.trans
      (I.rangeReesTensorComparisonEquiv hU Γ(M, U))

/-- The degree-`n` component is the coefficient of the section on the affine line. -/
@[simp↓]
theorem reesModuleSheafSectionsEquiv_apply
    (s : Γ((Modules.pushforward I.reesSpecToBase).obj (I.reesModuleSheaf M), U)) (n : ℕ) :
    (I.reesModuleSheafSectionsEquiv M hU s n : Γ(M, U)) =
      (hU.reesTopTensorEquiv Γ(M, U) (((T).reesPullbackSectionsEquiv M hU).symm
        ((I.reesModuleSheafToLine M).app U s))).coeff n := by
  rw [reesModuleSheafSectionsEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    rangeReesTensorComparisonEquiv_apply, LinearEquiv.ofSubmodules_symm_apply,
    LinearEquiv.ofInjective_apply, Modules.Hom.appₗ_apply]

/-- A homogeneous summand maps to its monomial on the affine line. -/
@[simp↓]
theorem reesTopTensorEquiv_reesModuleSheafSectionsEquiv_symm_lof (n : ℕ)
    (m : ↥((I.ideal ⟨U, hU⟩) ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)))) :
    hU.reesTopTensorEquiv Γ(M, U) (((T).reesPullbackSectionsEquiv M hU).symm
      ((I.reesModuleSheafToLine M).app U ((I.reesModuleSheafSectionsEquiv M hU).symm
        (lof Γ(X, U) ℕ (fun i ↦ ↥((I.ideal ⟨U, hU⟩) ^ i •
          (⊤ : Submodule Γ(X, U) Γ(M, U)))) n m)))) =
      PolynomialModule.single Γ(X, U) n (m : Γ(M, U)) := by
  rw [← Modules.Hom.appₗ_apply, reesModuleSheafSectionsEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_trans_apply, LinearEquiv.ofInjective_symm_apply, LinearEquiv.symm_symm,
    LinearEquiv.ofSubmodules_apply, LinearEquiv.symm_apply_apply,
    reesTopTensorEquiv_rangeReesTensorComparisonEquiv_symm_lof]

end

end AlgebraicGeometry.Scheme.IdealSheafData
