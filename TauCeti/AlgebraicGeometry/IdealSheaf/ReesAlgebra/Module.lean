/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Comparison
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Rees modules on the affine Rees scheme

The Rees module of a sheaf of modules is constructed as the image of its pullback to
the affine Rees scheme in the direct image of its pullback to the affine line. The latter
is presented as the Rees scheme of the unit ideal. For a quasi-coherent module of finite type,
the construction gives a coherent sheaf on a locally Noetherian Rees scheme. This supplies
the geometric finiteness input for
[Stacks, Lemma 30.20.1](https://stacks.math.columbia.edu/tag/02O8).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules)

local notation "q" => @reesSpecMapOfLE _ I ⊤ le_top

/-- The map from the pullback to the affine Rees scheme to the direct image of the
pullback to the affine line, adjoint to identification of the iterated pullback. -/
def reesModuleComparison :
    (Modules.pullback I.reesSpecToBase).obj M ⟶
      (Modules.pushforward q).obj
        ((Modules.pullback (⊤ : X.IdealSheafData).reesSpecToBase).obj M) :=
  (Modules.pullbackPushforwardAdjunction q).homEquiv _ _
    ((Modules.pullbackCompIsoOfEq (reesSpecMapOfLE_toBase le_top)).hom.app M)

/-- Under pullback–pushforward adjunction the Rees module comparison is the canonical
identification of iterated pullbacks. -/
@[simp]
theorem reesModuleComparison_adjunct :
    ((Modules.pullbackPushforwardAdjunction q).homEquiv _ _).symm (I.reesModuleComparison M) =
      (Modules.pullbackCompIsoOfEq (reesSpecMapOfLE_toBase le_top)).hom.app M :=
  (Modules.pullbackPushforwardAdjunction q).homEquiv _ _ |>.symm_apply_apply _

/-- On an open above a base open, the Rees comparison sends a pulled-back section to the
pullback of the same section along the affine line projection. -/
-- Apply before simp rewrites the section type with pushforward_obj_obj.
@[simp↓]
theorem reesModuleComparison_app_pullbackSectionsLE {U : X.Opens} {V : I.reesSpec.Opens}
    (hVU : V ≤ I.reesSpecToBase ⁻¹ᵁ U) (s : Γ(M, U)) :
    (I.reesModuleComparison M).app V (I.reesSpecToBase.pullbackSectionsLE M U V hVU s) =
      (⊤ : X.IdealSheafData).reesSpecToBase.pullbackSectionsLE M U (q ⁻¹ᵁ V) (by
        have hw := Scheme.Hom.preimage_mono q hVU
        rwa [← Scheme.Hom.comp_preimage, reesSpecMapOfLE_toBase] at hw) s := by
  rw [reesModuleComparison, Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  -- The sections of the direct image are the sections on the inverse image of V.
  have hc := Modules.pullbackCompIsoOfEq_hom_app_pullbackSectionsLE
    (reesSpecMapOfLE_toBase (I := I) le_top) M U V hVU _ le_rfl s
  simp only [Scheme.Hom.pullbackSectionsLE_self] at hc
  exact hc

/-- On an affine chart above an affine base open, the image of the Rees comparison of a
quasi-coherent module is the span of the sections pulled back from the base open to the
affine line. -/
theorem range_reesModuleComparison_appₗ [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    {V : I.reesSpec.Opens} (hV : IsAffineOpen V) (hVU : V ≤ I.reesSpecToBase ⁻¹ᵁ U) :
    LinearMap.range ((I.reesModuleComparison M).appₗ V) =
      Submodule.span Γ(I.reesSpec, V)
        (M := Γ((Modules.pushforward q).obj
          ((Modules.pullback (⊤ : X.IdealSheafData).reesSpecToBase).obj M), V))
        (Set.range ((⊤ : X.IdealSheafData).reesSpecToBase.pullbackSectionsLE M U (q ⁻¹ᵁ V) (by
          have hw := Scheme.Hom.preimage_mono q hVU
          rwa [← Scheme.Hom.comp_preimage, reesSpecMapOfLE_toBase] at hw))) := by
  rw [I.reesSpecToBase.range_appₗ_pullback M _ hU hV hVU]
  simp only [reesModuleComparison_app_pullbackSectionsLE]

/-- The Rees module of `M` on the affine Rees scheme, as the image of the pullback comparison. -/
def reesModuleSheaf : I.reesSpec.Modules :=
  image (I.reesModuleComparison M)

/-- The image description of the sheaf on the affine Rees scheme. -/
theorem reesModuleSheaf_def : I.reesModuleSheaf M = image (I.reesModuleComparison M) :=
  (rfl)

/-- The Rees sheaf embeds in the direct image of the pullback to the affine line. -/
def reesModuleSheafι :
    I.reesModuleSheaf M ⟶ (Modules.pushforward q).obj
      ((Modules.pullback (⊤ : X.IdealSheafData).reesSpecToBase).obj M) :=
  image.ι (I.reesModuleComparison M)

/-- The Rees sheaf inclusion is the canonical inclusion of the image. -/
theorem reesModuleSheafι_def :
    I.reesModuleSheafι M =
      eqToHom (I.reesModuleSheaf_def M) ≫ image.ι (I.reesModuleComparison M) :=
  (Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (eqToHom_refl _ (I.reesModuleSheaf_def M)).symm)

/-- The canonical factorization through the Rees sheaf recovers the comparison. -/
@[simp, reassoc (attr := simp)]
theorem factorThruImage_reesModuleSheafι :
    factorThruImage (I.reesModuleComparison M) ≫ eqToHom (I.reesModuleSheaf_def M).symm ≫
      I.reesModuleSheafι M = I.reesModuleComparison M := by
  simp [reesModuleSheafι_def]

/-- The inclusion into the direct image of the pullback to the affine line is monic. -/
instance mono_reesModuleSheafι : Mono (I.reesModuleSheafι M) :=
  inferInstanceAs (Mono (image.ι (I.reesModuleComparison M)))

local notation "T" => (⊤ : X.IdealSheafData)

/-- The direct image of the Rees module sits in the direct image from the affine line. -/
def reesModuleSheafToLine :
    (Modules.pushforward I.reesSpecToBase).obj (I.reesModuleSheaf M) ⟶
      (Modules.pushforward (T).reesSpecToBase).obj
        ((Modules.pullback (T).reesSpecToBase).obj M) :=
  let N := (Modules.pullback (T).reesSpecToBase).obj M
  (Modules.pushforward I.reesSpecToBase).map (I.reesModuleSheafι M) ≫
    ((Modules.pushforwardComp q I.reesSpecToBase).app N ≪≫
      (Modules.pushforwardCongr (reesSpecMapOfLE_toBase (I := I) le_top)).app N).hom

/-- The inclusion on the base is the direct image of the Rees sheaf inclusion,
followed by the canonical identification of direct images. -/
theorem reesModuleSheafToLine_def :
    let N := (Modules.pullback (T).reesSpecToBase).obj M
    I.reesModuleSheafToLine M =
      (Modules.pushforward I.reesSpecToBase).map (I.reesModuleSheafι M) ≫
        ((Modules.pushforwardComp q I.reesSpecToBase).app N ≪≫
          (Modules.pushforwardCongr (reesSpecMapOfLE_toBase (I := I) le_top)).app N).hom :=
  (rfl)

instance mono_reesModuleSheafToLine : Mono (I.reesModuleSheafToLine M) := by
  rw [reesModuleSheafToLine_def]
  infer_instance

/-- The Rees sheaf of a quasi-coherent module is quasi-coherent. -/
instance isQuasicoherent_reesModuleSheaf [M.IsQuasicoherent] :
    (I.reesModuleSheaf M).IsQuasicoherent := by
  rw [reesModuleSheaf_def]
  infer_instance

/-- The Rees sheaf of a finite type module has finite type. -/
instance isFiniteType_reesModuleSheaf [M.IsFiniteType] : (I.reesModuleSheaf M).IsFiniteType := by
  rw [reesModuleSheaf_def]
  infer_instance

/-- On a locally Noetherian Rees scheme, the Rees sheaf of a quasi-coherent module of finite
type is finitely presented. -/
instance isFinitePresentation_reesModuleSheaf [IsLocallyNoetherian I.reesSpec]
    [M.IsQuasicoherent] [M.IsFiniteType] : (I.reesModuleSheaf M).IsFinitePresentation :=
  (Modules.isPseudoCoherent_of_isLocallyNoetherian (I.reesModuleSheaf M)).isFinitePresentation

/-- For a quasi-coherent module, sections of the Rees sheaf over an affine open map onto
the range of the comparison on sections. -/
theorem range_reesModuleSheafι_app [M.IsQuasicoherent] {V : I.reesSpec.Opens}
    (hV : IsAffineOpen V) :
    Set.range ((I.reesModuleSheafι M).app V) = Set.range ((I.reesModuleComparison M).app V) :=
  (I.reesModuleComparison M).range_image_ι_app hV

end

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Ideal

open AlgebraicGeometry Scheme

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (J : Ideal R) {X : Scheme.{u}}
variable (f : X ⟶ Spec (.of R)) [IsProper f]

local notation "I" =>
  IdealSheafData.comap (IdealSheafData.ofIdealSpec (R := CommRingCat.of R) J) f

/-- For a quasi-coherent module of finite type on a scheme proper over a Noetherian
affine base, the cohomology of its Rees sheaf is finite over the Rees algebra of the base ideal. -/
theorem finite_cohomology_reesModuleSheaf (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (n : ℕ) :
    letI : (IdealSheafData.reesSpec I).Over (Spec (.of (reesAlgebra J))) :=
      ⟨J.reesSpecMapToSpec f⟩
    Module.Finite (reesAlgebra J) (Cohomology (IdealSheafData.reesModuleSheaf I M) n) := by
  have : IsNoetherian (IdealSheafData.reesSpec I) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (J.reesSpecMapToSpec f)
  exact @Scheme.Modules.finite_cohomology_of_isProper (reesAlgebra J) _ _
    (IdealSheafData.reesSpec I) ⟨J.reesSpecMapToSpec f⟩
    (inferInstanceAs (IsProper (J.reesSpecMapToSpec f))) (IdealSheafData.reesModuleSheaf I M) _ n

end Ideal
