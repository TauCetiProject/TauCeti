/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.AffineZariskiSite
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.DirectSum
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.GluingLift

/-!
# The relative spectrum of the Rees algebra of an ideal sheaf

Let `I` be an ideal sheaf on a scheme `Y`. The direct sum `⨁ₙ Iⁿ` is a quasi-coherent commutative
`𝒪_Y`-algebra, whose sections over an affine open `U` are the Rees algebra `Γ(Y, U)[I(U)t]`. This
file describes its relative spectrum over `Y` by the spectra of these Rees algebras.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.reesCommMon`: the `𝒪_Y`-algebra `⨁ₙ Iⁿ`.
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSectionsEquiv`: the sections of `⨁ₙ Iⁿ` over an
  affine open `U` are the Rees algebra of `I(U)`.
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSpecChart`: the chart of `Spec_Y (⨁ₙ Iⁿ)` over `U`,
  the spectrum of the Rees algebra of `I(U)`, with `isPullback_reesSpecChart`.
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSpecCover`: the open cover by these charts.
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

/-- The identification of the sections of `⨁ₙ Iⁿ` with the Rees algebra of `I(U)` is
`reesAlgebraSectionsEquiv` on the direct sum of the sections of the powers of `I`. -/
lemma reesSectionsEquiv_apply (U : Y.AffineZariskiSite) (x : Γ(I.reesCommMon.X, U.toOpens)) :
    I.reesSectionsEquiv U x = I.reesAlgebraSectionsEquiv U.property
      ((GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra U.toOpens U.property).symm
        x) :=
  (rfl)

/-- The chart `Spec Γ(Y, U)[I(U)t]` of the relative spectrum of the Rees algebra `⨁ₙ Iⁿ` over an
affine open `U` of `Y`. -/
def reesSpecChart (U : Y.AffineZariskiSite) :
    Spec (.of (_root_.reesAlgebra (I.idealOn U))) ⟶ I.reesCommMon.relativeSpec :=
  Spec.map (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.hom ≫
    relativeGluingDataChart I.reesCommMon.coequifibered_toSectionsPresheaf U

/-- The chart `reesSpecChart I U` is the chart of the relative spectrum of the algebra `⨁ₙ Iⁿ`, with
its sections over `U` identified with the Rees algebra of `I(U)`. -/
lemma reesSpecChart_def (U : Y.AffineZariskiSite) :
    I.reesSpecChart U = Spec.map (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.hom ≫
      relativeGluingDataChart I.reesCommMon.coequifibered_toSectionsPresheaf U :=
  (rfl)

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
          (I.relativeGluingDataChart_eq U).symm⟩

/-- The member of the cover of the relative spectrum of the Rees algebra indexed by `U` is the chart
over `U`. -/
lemma reesSpecCover_f (U : Y.AffineZariskiSite) : I.reesSpecCover.f U = I.reesSpecChart U :=
  (rfl)

end

end AlgebraicGeometry.Scheme.IdealSheafData
