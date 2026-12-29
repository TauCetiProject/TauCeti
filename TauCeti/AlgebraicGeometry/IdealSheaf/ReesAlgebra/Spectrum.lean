/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.RelativeSpec.Affine
import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
import TauCeti.RingTheory.ReesAlgebra.Map

/-!
# The relative spectrum of the Rees algebra

For an ideal sheaf `I` on `X`, the relative spectrum of its Rees algebra represents
the direct sum of the powers of `I`. Given `f : Y ⟶ X`, the affine Rees scheme of the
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

/-- The structure morphism of the affine Rees scheme. -/
def reesSpecToBase : I.reesSpec ⟶ X :=
  ((total).obj I.reesAlgebra).obj.relativeSpecToBase

/-- The affine Rees scheme is affine over its base. -/
instance isAffineHom_reesSpecToBase : IsAffineHom I.reesSpecToBase :=
  inferInstanceAs (IsAffineHom ((total).obj I.reesAlgebra).obj.relativeSpecToBase)

/-- The affine Rees scheme of the extended ideal maps into the base change of the affine Rees
scheme by taking the relative spectrum of the pullback comparison on Rees algebras. -/
def reesSpecBaseChange :
    (I.comap f).reesSpec ⟶ ((QuasicoherentAlgebra.pullback f).obj
      ((total).obj I.reesAlgebra)).obj.relativeSpec :=
  CommMon.relativeSpecMap
    ((GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso f).hom.app I.reesAlgebra ≫
      (total).map (I.reesAlgebraPullbackHom f)).hom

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

section Affine

variable [IsAffine X]

/-- On an affine scheme, the sections of the Rees sheaf algebra form the ordinary Rees
algebra of the ideal of global sections. -/
def reesAlgebraGlobalSectionsEquiv :
    Γ(((total).obj I.reesAlgebra).obj.X, ⊤) ≃ₐ[Γ(X, ⊤)]
      _root_.reesAlgebra (I.ideal ⟨⊤, isAffineOpen_top X⟩) :=
  (GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra ⊤ (isAffineOpen_top X)).symm.trans
    (I.reesAlgebraSectionsEquiv (isAffineOpen_top X))

/-- The affine section comparison sends the degree-`n` summand to the monomials of degree `n`. -/
@[simp]
theorem coe_reesAlgebraGlobalSectionsEquiv_ιTotal_app (n : ℕ) (x : Γ(I.reesAlgebra.obj.X n, ⊤)) :
    (I.reesAlgebraGlobalSectionsEquiv
      ((GradedQuasicoherentAlgebra.ιTotal I.reesAlgebra n).app ⊤ x) : Polynomial Γ(X, ⊤)) =
      Polynomial.monomial (R := Γ(X, ⊤)) n
        ((I ^ n).sheafι.app ⊤ ((eqToHom (congrFun I.reesAlgebra_obj_X n)).app ⊤ x)) := by
  simp only [reesAlgebraGlobalSectionsEquiv, AlgEquiv.trans_apply,
    GradedQuasicoherentAlgebra.gradedSectionsEquiv_symm_ιTotal_app]
  exact I.coe_reesAlgebraSectionsEquiv_of (isAffineOpen_top X) n x

variable {R : Type u} [CommRing R] (J : Ideal R)

local notation "Jsh" => ofIdealSpec (R := CommRingCat.of R) J
local notation "B" =>
  Functor.obj GradedQuasicoherentAlgebra.toQuasicoherentAlgebra
    (reesAlgebra (ofIdealSpec (R := CommRingCat.of R) J))

private def reesSpecCoeffEquiv :
    _root_.reesAlgebra ((Jsh).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩) ≃+*
      _root_.reesAlgebra J := by
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  have h : (Jsh).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ = J.map e.inv.hom :=
    equivOfIsAffine.apply_symm_apply _
  exact _root_.reesAlgebra.mapEquiv e.commRingCatIsoToRingEquiv (by
    rw [h, Ideal.map_map, Iso.commRingCatIsoToRingEquiv_toRingHom,
      ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id])

private def reesSpecGlobalSectionsEquiv :
    ((B).obj.sectionsPresheaf.obj (op ⊤)) ≃+* _root_.reesAlgebra J :=
  (reesAlgebraGlobalSectionsEquiv (Jsh)).toRingEquiv.trans (reesSpecCoeffEquiv J)

private theorem reesSpecGlobalSectionsEquiv_algebraMap
    (r : Scheme.Γ.obj (op (Spec (CommRingCat.of R)))) :
    reesSpecGlobalSectionsEquiv J ((B).obj.toSectionsPresheaf.app (op ⊤) r) =
      algebraMap R (_root_.reesAlgebra J) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom r) := by
  rw [CommMon.toSectionsPresheaf_app]
  exact (congrArg (reesSpecCoeffEquiv J) ((reesAlgebraGlobalSectionsEquiv (Jsh)).commutes r)).trans
    (_root_.reesAlgebra.mapEquiv_algebraMap _ _ _)

/-- The affine Rees scheme of an ideal of a ring is canonically the spectrum of its
ordinary Rees algebra. -/
def reesSpecIsoSpec : (Jsh).reesSpec ≅ Spec (.of (_root_.reesAlgebra J)) :=
  (B).obj.relativeSpecIsoSpec ≪≫
    Scheme.Spec.mapIso (reesSpecGlobalSectionsEquiv J).symm.toCommRingCatIso.op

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
    exact (reesSpecGlobalSectionsEquiv_algebraMap J _).trans
      ((congrArg (algebraMap R (_root_.reesAlgebra J)) (CommRingCat.hom_inv_apply _ r)).trans
        ((reesSpecGlobalSectionsEquiv J).apply_symm_apply _).symm)
  have hm :
      Spec.map (reesSpecGlobalSectionsEquiv J).symm.toCommRingCatIso.hom ≫
        Spec.algebraMap R (_root_.reesAlgebra J) =
      Spec.map ((B).obj.toSectionsPresheaf.app (op ⊤)) ≫
        (Spec (CommRingCat.of R)).isoSpec.inv := by
    rw [isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp, h]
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

end Affine

end

end AlgebraicGeometry.Scheme.IdealSheafData
