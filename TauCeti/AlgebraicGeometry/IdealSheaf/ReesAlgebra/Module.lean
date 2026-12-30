/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Comparison
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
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

/-- The Rees comparison sends a section pulled back from the base to the pullback of the same
section along the affine line projection. -/
theorem reesModuleComparison_app_pullbackSections (U : X.Opens) (s : Γ(M, U)) :
    (I.reesModuleComparison M).app (I.reesSpecToBase ⁻¹ᵁ U)
        (I.reesSpecToBase.pullbackSections M U s) =
      (⊤ : X.IdealSheafData).reesSpecToBase.pullbackSectionsLE M U
        (q ⁻¹ᵁ (I.reesSpecToBase ⁻¹ᵁ U)) (by
          rw [← Scheme.Hom.comp_preimage, reesSpecMapOfLE_toBase]) s := by
  rw [reesModuleComparison, Adjunction.homEquiv_unit, Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply]
  have hc := Modules.pullbackCompIsoOfEq_hom_app_pullbackSectionsLE
      (reesSpecMapOfLE_toBase (I := I) le_top) M U _ le_rfl _ le_rfl s
  simp only [Scheme.Hom.pullbackSectionsLE_self] at hc
  -- The goal uses sections of the direct image, whose carrier is the sections on the preimage.
  exact hc

/-- On the inverse image of an affine open, the image of the Rees comparison is the span
over the local Rees algebra of the sections of the original module pulled back to the
affine line. -/
theorem range_reesModuleComparison_app [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    LinearMap.range
      ((Modules.sectionsFunctor (I.reesSpecToBase ⁻¹ᵁ U)).map (I.reesModuleComparison M)).hom =
      Submodule.span Γ(I.reesSpec, I.reesSpecToBase ⁻¹ᵁ U)
        (Set.range (fun s ↦ (I.reesModuleComparison M).app (I.reesSpecToBase ⁻¹ᵁ U)
          (I.reesSpecToBase.pullbackSections M U s))) := by
  have hfun : (fun s ↦ I.reesSpecToBase.pullbackSectionsLE M U _ le_rfl s) =
      (fun s ↦ I.reesSpecToBase.pullbackSections M U s) :=
    funext (Scheme.Hom.pullbackSectionsLE_self I.reesSpecToBase M U)
  have hs := I.reesSpecToBase.span_range_pullbackSectionsLE M hU
    (hU.preimage I.reesSpecToBase) le_rfl
  have hspan : Submodule.span Γ(I.reesSpec, I.reesSpecToBase ⁻¹ᵁ U)
      (Set.range (I.reesSpecToBase.pullbackSections M U)) = ⊤ :=
    (congrArg (fun k ↦ Submodule.span Γ(I.reesSpec, I.reesSpecToBase ⁻¹ᵁ U) (Set.range k))
      hfun).symm.trans hs
  rw [LinearMap.range_eq_map]
  -- The sections functor bundles the same carrier used by the pullback section formula.
  erw [← hspan, Submodule.map_span, ← Set.range_comp']
  simp only [Modules.sectionsFunctor_map_hom_apply]
  rfl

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

/-- The inclusion of the Rees sheaf into the pullback on the affine line is monic. -/
instance mono_reesModuleSheafι : Mono (I.reesModuleSheafι M) :=
  inferInstanceAs (Mono (image.ι (I.reesModuleComparison M)))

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

/-- On an affine open of the Rees scheme, sections of the Rees sheaf are exactly the image
of the comparison on sections. -/
theorem range_reesModuleSheafι_app [M.IsQuasicoherent] {V : I.reesSpec.Opens}
    (hV : IsAffineOpen V) :
    Set.range ((I.reesModuleSheafι M).app V) = Set.range ((I.reesModuleComparison M).app V) := by
  let a := I.reesModuleComparison M
  have hsurj := (factorThruImage a).app_surjective_of_epi_of_isAffineOpen V hV
  have hfac (x : Γ((Modules.pullback I.reesSpecToBase).obj M, V)) :
      (I.reesModuleSheafι M).app V ((factorThruImage a).app V x) = a.app V x := by
    exact congr($(image.fac a).app V x)
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := hsurj z
    exact ⟨x, (hfac x).symm.trans (congrArg ((I.reesModuleSheafι M).app V) hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, hfac x⟩

end

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Ideal

open AlgebraicGeometry Scheme

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (J : Ideal R) {X : Scheme.{u}}
variable (f : X ⟶ Spec (.of R)) [IsProper f]

local notation "I" =>
  IdealSheafData.comap (IdealSheafData.ofIdealSpec (R := CommRingCat.of R) J) f

/-- The cohomology of the Rees module on the affine Rees scheme over a proper scheme is
finite over the Rees algebra of the base ideal. -/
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
