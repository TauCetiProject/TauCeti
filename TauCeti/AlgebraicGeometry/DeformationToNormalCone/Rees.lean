/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DeformationToNormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Spectrum.Charts

/-!
# The deformation space and the relative spectrum of the Rees algebra

Let `I` be an ideal sheaf on `Y`. The Rees algebra `⨁ₙ Iⁿ` is contained in the extended Rees
algebra. This gives a morphism over `Y` from the deformation space of `I` to the relative spectrum
of the Rees algebra. It is used to compute the fibre of the deformation space over zero.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.deformationSpaceToReesSpec`: the morphism from the
  deformation space of `I` to `Spec_Y (⨁ₙ Iⁿ)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.deformationSpaceChart_toReesSpec`: the morphism is given
  on charts by the inclusion of the Rees algebra in the extended Rees algebra.
* `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_deformationSpaceChart_toReesSpec`: the chart
  of the deformation space over an affine open `U` is the preimage of the chart `reesSpecChart I U`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme.AffineZariskiSite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {Y : Scheme.{u}} (I : Y.IdealSheafData)

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra

/-- The homomorphism from the sections of `⨁ₙ Iⁿ` over an affine open `U` to the extended Rees
algebra of `I(U)`. -/
private def reesSectionsHom (U : Y.AffineZariskiSite) :
    Γ(((total).obj I.reesAlgebra).obj.X, U.toOpens) →+* (I.idealOn U).extendedReesAlgebra :=
  (Ideal.toExtendedRees (I.idealOn U)).toRingHom.comp
    (I.reesAlgebraTotalSectionsEquiv U.property).toRingHom

private lemma reesSectionsHom_apply (U : Y.AffineZariskiSite)
    (x : Γ(((total).obj I.reesAlgebra).obj.X, U.toOpens)) :
    I.reesSectionsHom U x =
      Ideal.toExtendedRees (I.idealOn U) (I.reesAlgebraTotalSectionsEquiv U.property x) :=
  rfl

private lemma reesSectionsHom_algebraMap (U : Y.AffineZariskiSite) (r : Γ(Y, U.toOpens)) :
    I.reesSectionsHom U (algebraMap _ _ r) =
      algebraMap Γ(Y, U.toOpens) (I.idealOn U).extendedReesAlgebra r := by
  rw [reesSectionsHom_apply, AlgEquiv.commutes, AlgHom.commutes]

private lemma reesSectionsHom_naturality {U V : Y.AffineZariskiSite} (i : U ⟶ V)
    (x : Γ(((total).obj I.reesAlgebra).obj.X, V.toOpens)) :
    I.reesSectionsHom U
        (((total).obj I.reesAlgebra).obj.restrictSections (homOfLE (toOpens_mono i.le)) x) =
      Ideal.extendedReesAlgebra.map _ (I.idealOn_le_comap i) (I.reesSectionsHom V x) := by
  rw [reesSectionsHom_apply, reesSectionsHom_apply,
    I.reesAlgebraTotalSectionsEquiv_restrictSections U.property V.property (toOpens_mono i.le),
    Ideal.extendedReesAlgebra.map_toExtendedRees]

/-- The morphism of presheaves on the affine opens of `Y` from the sections of `⨁ₙ Iⁿ` to the
extended Rees algebras. -/
private def reesToExtendedReesPresheaf :
    (toOpensFunctor Y).op ⋙ ((total).obj I.reesAlgebra).obj.sectionsPresheaf ⟶
      I.extendedReesPresheaf where
  app U := CommRingCat.ofHom (I.reesSectionsHom U.unop)
  naturality _ _ i := CommRingCat.hom_ext <| RingHom.ext fun x ↦
    I.reesSectionsHom_naturality i.unop x

private lemma reesToExtendedReesPresheaf_app (U : Y.AffineZariskiSite) :
    I.reesToExtendedReesPresheaf.app (op U) =
      (I.reesAlgebraTotalSectionsEquiv U.property).toRingEquiv.toCommRingCatIso.hom ≫
        CommRingCat.ofHom (Ideal.toExtendedRees (I.idealOn U)).toRingHom :=
  CommRingCat.hom_ext (RingHom.ext (I.reesSectionsHom_apply U))

/-- The morphism over `Y` from the deformation space of `I` to the relative spectrum of the Rees
algebra `⨁ₙ Iⁿ`, given by the inclusion of the Rees algebra into the extended Rees algebra. -/
def deformationSpaceToReesSpec : I.deformationSpace ⟶ I.reesSpec :=
  relativeGluingDataMap ((total).obj I.reesAlgebra).obj.coequifibered_toSectionsPresheaf
      I.coequifibered_toExtendedReesPresheaf I.reesToExtendedReesPresheaf ≫
    eqToHom I.reesSpec_def.symm

/-- The morphism `deformationSpaceToReesSpec I` lies over `Y`. -/
@[reassoc (attr := simp)]
lemma deformationSpaceToReesSpec_toBase :
    I.deformationSpaceToReesSpec ≫ I.reesSpecToBase = I.deformationSpaceToBase := by
  have h : eqToHom I.reesSpec_def.symm ≫ I.reesSpecToBase =
      ((total).obj I.reesAlgebra).obj.relativeSpecToBase := by
    rw [reesSpecToBase_def, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- By definition, `deformationSpaceToReesSpec` is a composite with this transport, and the
  -- projections of the relative spectrum and of the deformation space are the structure morphisms
  -- of the glued schemes.
  refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h).trans <|
    relativeGluingDataMap_toBase _ _ ?_
  refine NatTrans.ext (funext fun U ↦ CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
  -- By definition, the component at `U` of the composite is the structure map of the sections of
  -- `⨁ₙ Iⁿ`, which is the algebra map, followed by `reesSectionsHom`, and the structure map of the
  -- extended Rees algebras is the algebra map.
  exact (congrArg (I.reesSectionsHom U.unop) (ConcreteCategory.congr_hom
    (((total).obj I.reesAlgebra).obj.toSectionsPresheaf_app (op U.unop.toOpens)) r)).trans
      (I.reesSectionsHom_algebraMap U.unop r)

/-! ### Charts -/

/-- On the chart over `U`, the morphism `deformationSpaceToReesSpec I` is given by the inclusion of
the Rees algebra of `I(U)` into its extended Rees algebra. -/
@[reassoc (attr := simp)]
lemma deformationSpaceChart_toReesSpec (U : Y.AffineZariskiSite) :
    I.deformationSpaceChart U ≫ I.deformationSpaceToReesSpec =
      Spec.map (CommRingCat.ofHom (Ideal.toExtendedRees (I.idealOn U)).toRingHom) ≫
        I.reesSpecChart U := by
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (relativeGluingDataChart_relativeGluingDataMap _ _ _ U)).trans ?_
  rw [reesSpecChart_def, reesToExtendedReesPresheaf_app]
  -- Composed as terms, since the source of the chart is a spectrum of sections of `⨁ₙ Iⁿ` only
  -- after unfolding `CommMon.sectionsPresheaf`, which `rw` does not do.
  exact (Category.assoc _ _ _).trans <|
    (congrArg (· ≫ _) (Spec.map_comp _ _)).trans (Category.assoc _ _ _)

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
