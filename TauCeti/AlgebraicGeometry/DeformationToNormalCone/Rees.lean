/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DeformationToNormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.DirectSum
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.RelativeSpec.GluingLift

/-!
# The deformation space and the relative spectrum of the Rees algebra

Let `I` be an ideal sheaf on `Y`. The Rees algebra `⨁ₙ Iⁿ` is contained in the extended Rees
algebra. This gives a morphism over `Y` from the deformation space of `I` to the relative spectrum
of the Rees algebra. It is used to compute the fibre of the deformation space over zero.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.deformationSpaceToReesSpec`: the morphism from the
  deformation space of `I` to `Spec_Y (⨁ₙ Iⁿ)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSectionsEquiv`: the sections of `⨁ₙ Iⁿ` over an
  affine open `U` are the Rees algebra of `I(U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSpecChart`: the chart of `Spec_Y (⨁ₙ Iⁿ)` over `U`,
  the spectrum of the Rees algebra of `I(U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_deformationSpaceChart_toReesSpec`: the
  morphism is given on charts by the inclusion of the Rees algebra in the extended Rees algebra.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open CategoryTheory DirectSum Limits Opposite
open AlgebraicGeometry.Scheme.AffineZariskiSite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {Y : Scheme.{u}} (I : Y.IdealSheafData)

/-- The direct sum `⨁ₙ Iⁿ`, as a commutative `𝒪_Y`-algebra. -/
abbrev reesCommMon : CommMon Y.Modules :=
  (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj I.reesAlgebra).obj

/-- The sections of `⨁ₙ Iⁿ` over an affine open `U` are the Rees algebra of `I(U)`. -/
def reesSectionsEquiv (U : Y.AffineZariskiSite) :
    Γ(I.reesCommMon.X, U.toOpens) ≃ₐ[Γ(Y, U.toOpens)] _root_.reesAlgebra (I.idealOn U) :=
  (GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra U.toOpens U.property).symm.trans
    (I.reesAlgebraSectionsEquiv U.property)

/-- The homomorphism from the sections of `⨁ₙ Iⁿ` over an affine open `U` to the extended Rees
algebra of `I(U)`. -/
private def reesSectionsHom (U : Y.AffineZariskiSite) :
    Γ(I.reesCommMon.X, U.toOpens) →+* (I.idealOn U).extendedReesAlgebra :=
  (Ideal.toExtendedRees (I.idealOn U)).toRingHom.comp (I.reesSectionsEquiv U).toRingHom

private lemma mapRingHom_toLaurent_monomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ f (Polynomial.toLaurent (Polynomial.monomial n a)) =
      Polynomial.toLaurent (Polynomial.monomial n (f a)) := by
  rw [← RingHom.comp_apply, ← LaurentPolynomial.toLaurent_comp_mapRingHom, RingHom.comp_apply,
    Polynomial.coe_mapRingHom, Polynomial.map_monomial]

private lemma toExtendedRees_restrictGradedSections {U V : Y.AffineZariskiSite} (i : U ⟶ V)
    (y : ⨁ n, Γ(I.reesAlgebra.obj.X n, V.toOpens)) :
    Ideal.toExtendedRees (I.idealOn U) (I.reesAlgebraSectionsEquiv U.property
        (I.reesAlgebra.obj.restrictGradedSections (homOfLE (toOpens_mono i.le)) y)) =
      Ideal.extendedReesAlgebra.map _ (I.idealOn_le_comap i)
        (Ideal.toExtendedRees (I.idealOn V) (I.reesAlgebraSectionsEquiv V.property y)) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n x =>
    -- The inclusion of `Iⁿ` into `𝒪_Y`, which commutes with restriction.
    let g := eqToHom (congrFun I.reesAlgebra_obj_X n) ≫ (I ^ n).sheafι
    have hg : g.app U.toOpens ((I.reesAlgebra.obj.X n).presheaf.map
        (homOfLE (toOpens_mono i.le)).op x) =
          Y.presheaf.map (homOfLE (toOpens_mono i.le)).op (g.app V.toOpens x) :=
      PresheafOfModules.naturality_apply g.val (homOfLE (toOpens_mono i.le)).op x
    rw [CommMon.restrictGradedSections_of]
    refine Subtype.ext ?_
    rw [Ideal.extendedReesAlgebra.coe_map, Ideal.coe_toExtendedRees, Ideal.coe_toExtendedRees]
    refine (congrArg _ (I.coe_reesAlgebraSectionsEquiv_of U.property n _)).trans
      (Eq.trans ?_ (congrArg _ (congrArg _
        (I.coe_reesAlgebraSectionsEquiv_of V.property n x))).symm)
    exact (congrArg (fun a : Γ(Y, U.toOpens) ↦ Polynomial.toLaurent (Polynomial.monomial n a))
      hg).trans (mapRingHom_toLaurent_monomial _ n _).symm

private lemma reesSectionsHom_naturality {U V : Y.AffineZariskiSite} (i : U ⟶ V)
    (x : Γ(I.reesCommMon.X, V.toOpens)) :
    I.reesSectionsHom U (I.reesCommMon.restrictSections (homOfLE (toOpens_mono i.le)) x) =
      Ideal.extendedReesAlgebra.map _ (I.idealOn_le_comap i) (I.reesSectionsHom V x) := by
  let e (W : Y.AffineZariskiSite) :=
    GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra W.toOpens W.property
  obtain ⟨y, rfl⟩ := (e V).surjective x
  have h₁ : (e U).symm (I.reesCommMon.restrictSections (homOfLE (toOpens_mono i.le)) (e V y)) =
      I.reesAlgebra.obj.restrictGradedSections (homOfLE (toOpens_mono i.le)) y :=
    (e U).symm_apply_eq.mpr <|
      (congrArg _ (GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply _ _ V.property y)).trans <|
        (GradedQuasicoherentAlgebra.restrictSections_gradedSectionsHom I.reesAlgebra V.toOpens
          (homOfLE (toOpens_mono i.le)) y).trans
            (GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply _ _ U.property _).symm
  have h₂ : (e V).symm (e V y) = y := (e V).symm_apply_apply y
  exact (congrArg (fun z ↦ Ideal.toExtendedRees (I.idealOn U)
    (I.reesAlgebraSectionsEquiv U.property z)) h₁).trans
      ((I.toExtendedRees_restrictGradedSections i y).trans (congrArg
        (fun z ↦ Ideal.extendedReesAlgebra.map _ (I.idealOn_le_comap i)
          (Ideal.toExtendedRees (I.idealOn V) (I.reesAlgebraSectionsEquiv V.property z))) h₂.symm))

/-- The morphism of presheaves on the affine opens of `Y` from the sections of `⨁ₙ Iⁿ` to the
extended Rees algebras. -/
private def reesToExtendedReesPresheaf :
    (toOpensFunctor Y).op ⋙ I.reesCommMon.sectionsPresheaf ⟶ I.extendedReesPresheaf where
  app U := CommRingCat.ofHom (I.reesSectionsHom U.unop)
  naturality _ _ i := CommRingCat.hom_ext <| RingHom.ext fun x ↦
    I.reesSectionsHom_naturality i.unop x

/-- The morphism over `Y` from the deformation space of `I` to the relative spectrum of the Rees
algebra `⨁ₙ Iⁿ`, given by the inclusion of the Rees algebra into the extended Rees algebra. -/
def deformationSpaceToReesSpec : I.deformationSpace ⟶ I.reesCommMon.relativeSpec :=
  relativeGluingDataMap I.reesCommMon.coequifibered_toSectionsPresheaf
    I.coequifibered_toExtendedReesPresheaf I.reesToExtendedReesPresheaf

/-- The morphism `deformationSpaceToReesSpec I` lies over `Y`. -/
@[reassoc (attr := simp)]
lemma deformationSpaceToReesSpec_toBase :
    I.deformationSpaceToReesSpec ≫ I.reesCommMon.relativeSpecToBase = I.deformationSpaceToBase :=
  relativeGluingDataMap_toBase _ _ <| by
    refine NatTrans.ext (funext fun U ↦ CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    exact (congrArg (I.reesSectionsHom U.unop) (ConcreteCategory.congr_hom
      (I.reesCommMon.toSectionsPresheaf_app (op U.unop.toOpens)) r)).trans <|
        (congrArg (Ideal.toExtendedRees (I.idealOn U.unop))
          ((I.reesSectionsEquiv U.unop).commutes r)).trans
            ((Ideal.toExtendedRees (I.idealOn U.unop)).commutes r)

/-! ### Charts -/

/-- The chart `Spec Γ(Y, U)[I(U)t]` of the relative spectrum of the Rees algebra `⨁ₙ Iⁿ` over an
affine open `U` of `Y`. -/
def reesSpecChart (U : Y.AffineZariskiSite) :
    Spec (.of (_root_.reesAlgebra (I.idealOn U))) ⟶ I.reesCommMon.relativeSpec :=
  Spec.map (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.hom ≫
    relativeGluingDataChart I.reesCommMon.coequifibered_toSectionsPresheaf U

instance isOpenImmersion_reesSpecChart (U : Y.AffineZariskiSite) :
    IsOpenImmersion (I.reesSpecChart U) := by
  have h := isOpenImmersion_relativeGluingDataChart
    I.reesCommMon.coequifibered_toSectionsPresheaf U
  exact MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance h

private lemma relativeGluingDataChart_eq (U : Y.AffineZariskiSite) :
    relativeGluingDataChart I.reesCommMon.coequifibered_toSectionsPresheaf U =
      Spec.map (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.inv ≫ I.reesSpecChart U := by
  have h : Spec.map (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.inv ≫
      Spec.map (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.hom = 𝟙 _ := by
    rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  exact ((congrArg (· ≫ _) h).trans (Category.id_comp _)).symm.trans (Category.assoc _ _ _)

/-- The chart over an affine open `U` is the base change of the projection of the relative spectrum
of the Rees algebra to `Y`. -/
lemma isPullback_reesSpecChart (U : Y.AffineZariskiSite) :
    IsPullback (I.reesSpecChart U)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U)))))
      I.reesCommMon.relativeSpecToBase U.property.fromSpec := by
  refine (isPullback_relativeGluingDataChart_fromSpec
    I.reesCommMon.coequifibered_toSectionsPresheaf U).of_iso
      (Scheme.Spec.mapIso (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.symm.op)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (I.relativeGluingDataChart_eq U)
  · have h : CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U))) ≫
        (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.inv =
          CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) Γ(I.reesCommMon.X, U.toOpens)) :=
      CommRingCat.hom_ext (RingHom.ext (I.reesSectionsEquiv U).symm.commutes)
    exact ((Category.comp_id _).trans (congrArg Spec.map
      ((I.reesCommMon.toSectionsPresheaf_app (op U.toOpens)).trans h.symm))).trans
        (Spec.map_comp _ _)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The charts over the affine opens of `Y` cover the relative spectrum of the Rees algebra. -/
@[expose]
def reesSpecCover : I.reesCommMon.relativeSpec.OpenCover :=
  .mkOfCovers Y.AffineZariskiSite (fun U ↦ Spec (.of (_root_.reesAlgebra (I.idealOn U))))
    I.reesSpecChart fun x ↦ by
      obtain ⟨U, y, rfl⟩ :=
        (relativeGluingData I.reesCommMon.coequifibered_toSectionsPresheaf).cover.exists_eq x
      exact ⟨U, Spec.map (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.inv y,
        (Scheme.Hom.comp_apply _ _ y).symm.trans <| congrArg (fun f : Spec _ ⟶ _ ↦ f y) <|
          (I.relativeGluingDataChart_eq U).symm.trans (relativeGluingDataChart_def _ U)⟩

/-- On the chart over `U`, the morphism `deformationSpaceToReesSpec I` is given by the inclusion of
the Rees algebra of `I(U)` into its extended Rees algebra. -/
@[reassoc]
lemma deformationSpaceChart_toReesSpec (U : Y.AffineZariskiSite) :
    I.deformationSpaceChart U ≫ I.deformationSpaceToReesSpec =
      Spec.map (CommRingCat.ofHom (Ideal.toExtendedRees (I.idealOn U)).toRingHom) ≫
        I.reesSpecChart U := by
  have h : I.reesToExtendedReesPresheaf.app (op U) =
      (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.hom ≫
        CommRingCat.ofHom (Ideal.toExtendedRees (I.idealOn U)).toRingHom := rfl
  refine (congrArg (· ≫ _) (relativeGluingDataChart_def _ U)).trans <|
    (relativeGluingData_cover_f_relativeGluingDataMap _ _ _ U).trans ?_
  rw [reesSpecChart, h, relativeGluingDataChart_def]
  exact (congrArg (· ≫ _) (Spec.map_comp _ _)).trans (Category.assoc _ _ _)

/-- The chart of the deformation space over an affine open `U` is the preimage of the chart of the
relative spectrum of the Rees algebra. -/
lemma isPullback_deformationSpaceChart_toReesSpec (U : Y.AffineZariskiSite) :
    IsPullback (I.deformationSpaceChart U)
      (Spec.map (CommRingCat.ofHom (Ideal.toExtendedRees (I.idealOn U)).toRingHom))
      I.deformationSpaceToReesSpec (I.reesSpecChart U) := by
  refine .of_bot ?_ (I.deformationSpaceChart_toReesSpec U) (I.isPullback_reesSpecChart U)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, deformationSpaceToReesSpec_toBase]
  have h : (Ideal.toExtendedRees (I.idealOn U)).toRingHom.comp
      (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U))) =
        algebraMap Γ(Y, U.toOpens) (I.idealOn U).extendedReesAlgebra :=
    (Ideal.toExtendedRees (I.idealOn U)).comp_algebraMap
  rw [h]
  exact I.isPullback_deformationSpaceChart U

end

end AlgebraicGeometry.Scheme.IdealSheafData
