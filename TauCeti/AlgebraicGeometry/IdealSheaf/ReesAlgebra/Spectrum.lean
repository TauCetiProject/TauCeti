/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Sections
public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# The relative spectrum of the Rees algebra

For an ideal sheaf `I` on `X`, the affine Rees scheme is the relative spectrum of the algebra
`⊕ₙ Iⁿ`. Given `f : Y ⟶ X`, the affine Rees scheme of the
extended ideal on `Y` is a closed subscheme of the base-changed affine Rees scheme.
Consequently the induced map between affine Rees schemes is proper when `f` is proper.
Over an affine base, the target is the spectrum of the ordinary Rees algebra. This proper
morphism gives the cohomology finiteness input for Rees modules in the proof of formal functions.

See [Stacks, Lemma 30.20.1](https://stacks.math.columbia.edu/tag/02O8).
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X)

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra

/-- The relative spectrum of the direct sum of the powers of an ideal sheaf. -/
def reesSpec : Scheme.{u} :=
  ((total).obj I.reesAlgebra).obj.relativeSpec

/-- The affine Rees scheme is the relative spectrum of the total Rees algebra. -/
theorem reesSpec_def : I.reesSpec = ((total).obj I.reesAlgebra).obj.relativeSpec :=
  (rfl)

/-- The structure morphism of the affine Rees scheme. -/
def reesSpecToBase : I.reesSpec ⟶ X :=
  ((total).obj I.reesAlgebra).obj.relativeSpecToBase

/-- The projection of the affine Rees scheme is the structure morphism of relative Spec. -/
theorem reesSpecToBase_def :
    I.reesSpecToBase =
      eqToHom I.reesSpec_def ≫ ((total).obj I.reesAlgebra).obj.relativeSpecToBase :=
  (Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (eqToHom_refl _ I.reesSpec_def).symm)

/-- A cartesian square over the structure morphism of the relative spectrum of the total Rees
algebra is a cartesian square over the projection of the affine Rees scheme. -/
theorem isPullback_comp_eqToHom_reesSpecToBase {P Z : Scheme.{u}}
    {fst : P ⟶ ((total).obj I.reesAlgebra).obj.relativeSpec} {snd : P ⟶ Z} {g : Z ⟶ X}
    (h : IsPullback fst snd ((total).obj I.reesAlgebra).obj.relativeSpecToBase g) :
    IsPullback (fst ≫ eqToHom I.reesSpec_def.symm) snd I.reesSpecToBase g :=
  h.of_iso (Iso.refl _) (eqToIso I.reesSpec_def.symm) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp [reesSpecToBase_def]) (by simp)

/-- The affine Rees scheme is affine over its base. -/
instance isAffineHom_reesSpecToBase : IsAffineHom I.reesSpecToBase :=
  inferInstanceAs (IsAffineHom ((total).obj I.reesAlgebra).obj.relativeSpecToBase)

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

/-- For `f : Y ⟶ X`, the projection to the affine Rees scheme of `I` from the relative spectrum of
the pullback `⨁ₙ f^* Iⁿ` of the Rees algebra. -/
def reesSpecPullbackFst :
    ((total).obj ((GradedQuasicoherentAlgebra.pullback f).obj I.reesAlgebra)).obj.relativeSpec ⟶
      I.reesSpec :=
  (CommMon.relativeSpecMap ((GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso f).hom.app
      I.reesAlgebra).hom ≫ relativeSpecPullbackFst ((total).obj I.reesAlgebra) f) ≫
    eqToHom I.reesSpec_def.symm

/-- The projection from the relative spectrum of the pulled back Rees algebra is the projection of
the base-changed relative spectrum, after comparison of the pullback with the direct sum. -/
theorem reesSpecPullbackFst_def :
    I.reesSpecPullbackFst f =
      (CommMon.relativeSpecMap
        ((GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso f).hom.app
          I.reesAlgebra).hom ≫ relativeSpecPullbackFst ((total).obj I.reesAlgebra) f) ≫
        eqToHom I.reesSpec_def.symm :=
  (rfl)

/-- The relative spectrum of the pullback of the Rees algebra along `f` is the base change of the
affine Rees scheme. -/
theorem isPullback_reesSpecPullbackFst :
    IsPullback (I.reesSpecPullbackFst f)
      ((total).obj ((GradedQuasicoherentAlgebra.pullback f).obj
        I.reesAlgebra)).obj.relativeSpecToBase I.reesSpecToBase f := by
  let φ := ((GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso f).hom.app
    I.reesAlgebra).hom
  have h := (isPullback_relativeSpecPullbackFst ((total).obj I.reesAlgebra) f).precomp_iso
    (asIso (CommMon.relativeSpecMap φ))
  rw [asIso_hom, CommMon.relativeSpecMap_relativeSpecToBase] at h
  exact I.isPullback_comp_eqToHom_reesSpecToBase h

/-- The affine Rees scheme of the extended ideal maps into the base change of the affine Rees
scheme by taking the relative spectrum of the pullback comparison on Rees algebras. -/
def reesSpecBaseChange :
    (I.comap f).reesSpec ⟶ ((QuasicoherentAlgebra.pullback f).obj
      ((total).obj I.reesAlgebra)).obj.relativeSpec :=
  CommMon.relativeSpecMap
    ((GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso f).hom.app I.reesAlgebra ≫
      (total).map (I.reesAlgebraPullbackHom f)).hom

/-- The base-change comparison is obtained by applying relative Spec to the pullback
comparison on the total Rees algebras. -/
theorem reesSpecBaseChange_def :
    I.reesSpecBaseChange f = eqToHom (I.comap f).reesSpec_def ≫
      CommMon.relativeSpecMap
        ((GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso f).hom.app I.reesAlgebra ≫
          (total).map (I.reesAlgebraPullbackHom f)).hom :=
  (Category.id_comp _).symm.trans
    (congrArg (· ≫ _) (eqToHom_refl _ (I.comap f).reesSpec_def).symm)

/-- A pullback of the Rees algebra surjects onto the Rees algebra of the extended ideal,
so the comparison of affine Rees schemes is a closed immersion. -/
instance isClosedImmersion_reesSpecBaseChange : IsClosedImmersion (I.reesSpecBaseChange f) := by
  let e := (GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso f).hom.app I.reesAlgebra
  let g := (total).map (I.reesAlgebraPullbackHom f)
  have : Epi g.hom.hom.hom :=
    GradedQuasicoherentAlgebra.epi_toQuasicoherentAlgebra_map _ fun n _ ↦ inferInstance
  have : Epi (e ≫ g).hom.hom.hom := by
    rw [ObjectProperty.FullSubcategory.comp_hom, CommMon.comp_hom]
    exact epi_comp' (QuasicoherentAlgebra.epi_hom_hom_hom_of_isIso e) ‹Epi g.hom.hom.hom›
  exact CommMon.isClosedImmersion_relativeSpecMap_of_epi (e ≫ g).hom

/-- The closed immersion of the affine Rees scheme into the base change lies over `Y`. -/
@[reassoc (attr := simp)]
theorem reesSpecBaseChange_toBase :
    I.reesSpecBaseChange f ≫
      ((QuasicoherentAlgebra.pullback f).obj
        ((total).obj I.reesAlgebra)).obj.relativeSpecToBase = (I.comap f).reesSpecToBase :=
  CommMon.relativeSpecMap_relativeSpecToBase _

/-- The map of affine Rees schemes induced by extension of the ideal along `f`. -/
def reesSpecMap : (I.comap f).reesSpec ⟶ I.reesSpec :=
  I.reesSpecBaseChange f ≫ relativeSpecPullbackFst ((total).obj I.reesAlgebra) f

/-- The map of affine Rees schemes factors through the base-changed relative spectrum. -/
theorem reesSpecMap_def :
    I.reesSpecMap f = I.reesSpecBaseChange f ≫
      relativeSpecPullbackFst ((total).obj I.reesAlgebra) f ≫ eqToHom I.reesSpec_def.symm :=
  congrArg (I.reesSpecBaseChange f ≫ ·)
    ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (eqToHom_refl _ I.reesSpec_def.symm).symm))

/-- The map of affine Rees schemes lies over the original morphism. -/
@[reassoc (attr := simp)]
theorem reesSpecMap_toBase :
    I.reesSpecMap f ≫ I.reesSpecToBase = (I.comap f).reesSpecToBase ≫ f := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (I.reesSpecBaseChange f ≫ ·)
      (relativeSpecPullbackFst_relativeSpecToBase _ f)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (I.reesSpecBaseChange_toBase f))))

/-- The morphism between affine Rees schemes over a proper morphism is proper. -/
instance isProper_reesSpecMap [IsProper f] : IsProper (I.reesSpecMap f) := by
  have : IsProper (relativeSpecPullbackFst ((total).obj I.reesAlgebra) f) :=
    MorphismProperty.of_isPullback (isPullback_relativeSpecPullbackFst _ f).flip inferInstance
  exact inferInstanceAs
    (IsProper (I.reesSpecBaseChange f ≫ relativeSpecPullbackFst ((total).obj I.reesAlgebra) f))

end

end AlgebraicGeometry.Scheme.IdealSheafData

namespace Ideal

open AlgebraicGeometry Scheme Scheme.IdealSheafData

noncomputable section

variable {Y : Scheme.{u}}

variable {R : Type u} [CommRing R] (J : Ideal R)

local notation "Jsh" => ofIdealSpec (R := CommRingCat.of R) J
local notation "B" =>
  Functor.obj GradedQuasicoherentAlgebra.toQuasicoherentAlgebra
    (Scheme.IdealSheafData.reesAlgebra (ofIdealSpec (R := CommRingCat.of R) J))

/-- The affine Rees scheme of an ideal of a ring is canonically the spectrum of its
ordinary Rees algebra. -/
def reesSpecIsoSpec : (Jsh).reesSpec ≅ Spec (.of (_root_.reesAlgebra J)) :=
  (B).obj.relativeSpecIsoSpec ≪≫
    Scheme.Spec.mapIso (reesSpecGlobalSectionsEquiv J).symm.toCommRingCatIso.op

/-- In affine coordinates, the inverse of the Rees scheme identification is the spectrum of the
global section comparison. -/
theorem reesSpecIsoSpec_inv :
    J.reesSpecIsoSpec.inv ≫ eqToHom (Jsh).reesSpec_def =
      Spec.map (CommRingCat.ofHom J.reesSpecGlobalSectionsEquiv.toRingHom) ≫
        ((B).obj.relativeSpecIsoSpec).inv :=
  (congrArg (J.reesSpecIsoSpec.inv ≫ ·) (eqToHom_refl _ (Jsh).reesSpec_def)).trans
    (Category.comp_id _)

/-- The affine Rees scheme identification is over the spectrum of the coefficient ring. -/
@[reassoc (attr := simp)]
theorem reesSpecIsoSpec_hom_toBase :
    (reesSpecIsoSpec J).hom ≫ Spec.algebraMap R (_root_.reesAlgebra J) =
      (Jsh).reesSpecToBase := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (B).obj.toSectionsPresheaf.app (op ⊤) =
      CommRingCat.ofHom (algebraMap R (_root_.reesAlgebra J)) ≫
        (reesSpecGlobalSectionsEquiv J).symm.toCommRingCatIso.hom := by
    apply ConcreteCategory.hom_ext
    intro r
    apply (reesSpecGlobalSectionsEquiv J).injective
    rw [CommMon.toSectionsPresheaf_app]
    exact (J.reesSpecGlobalSectionsEquiv_algebraMap _).trans
      ((congrArg (algebraMap R (_root_.reesAlgebra J)) (CommRingCat.hom_inv_apply _ r)).trans
        ((reesSpecGlobalSectionsEquiv J).apply_symm_apply _).symm)
  have hm :
      Spec.map (reesSpecGlobalSectionsEquiv J).symm.toCommRingCatIso.hom ≫
        Spec.algebraMap R (_root_.reesAlgebra J) =
      Spec.map ((B).obj.toSectionsPresheaf.app (op ⊤)) ≫
        (Spec (CommRingCat.of R)).isoSpec.inv := by
    rw [isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp, h]
    rfl
  exact (Category.assoc _ _ _).trans
    ((congrArg ((B).obj.relativeSpecIsoSpec.hom ≫ ·) hm).trans
      (by
        rw [CommMon.toSectionsPresheaf_app, reesSpecToBase]
        exact (B).obj.relativeSpecIsoSpec_hom_toBase))

/-- The affine Rees scheme of the extended ideal as a scheme over the ordinary Rees
algebra of a base ideal. -/
def reesSpecMapToSpec (g : Y ⟶ Spec (.of R)) :
    ((Jsh).comap g).reesSpec ⟶ Spec (.of (_root_.reesAlgebra J)) :=
  (Jsh).reesSpecMap g ≫ (reesSpecIsoSpec J).hom

/-- The map to the ordinary Rees spectrum is the induced map followed by the affine
identification. -/
theorem reesSpecMapToSpec_def (g : Y ⟶ Spec (.of R)) :
    J.reesSpecMapToSpec g = (Jsh).reesSpecMap g ≫ J.reesSpecIsoSpec.hom :=
  (rfl)

/-- The map to the spectrum of the ordinary Rees algebra lies over `g`. -/
@[reassoc (attr := simp)]
theorem reesSpecMapToSpec_toBase (g : Y ⟶ Spec (.of R)) :
    reesSpecMapToSpec J g ≫ Spec.algebraMap R (_root_.reesAlgebra J) =
      ((Jsh).comap g).reesSpecToBase ≫ g :=
  (Category.assoc _ _ _).trans
    ((congrArg ((Jsh).reesSpecMap g ≫ ·) (reesSpecIsoSpec_hom_toBase J)).trans
      ((Jsh).reesSpecMap_toBase g))

/-- For a proper scheme over an affine base, the affine Rees scheme of the extended ideal is
proper over the ordinary Rees algebra. -/
instance isProper_reesSpecMapToSpec (g : Y ⟶ Spec (.of R)) [IsProper g] :
    IsProper (reesSpecMapToSpec J g) :=
  inferInstanceAs (IsProper ((Jsh).reesSpecMap g ≫ (reesSpecIsoSpec J).hom))

end

end Ideal
