/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.AffineZariskiSite
public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Spectrum
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# The charts of the relative spectrum of the Rees algebra

Let `I` be an ideal sheaf on a scheme `Y`. The affine Rees scheme `I.reesSpec` is the relative
spectrum of the quasi-coherent `𝒪_Y`-algebra `⨁ₙ Iⁿ`, whose sections over an affine open `U` are the
Rees algebra `Γ(Y, U)[I(U)t]`. This file describes it by the spectra of these Rees algebras.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.reesSpecChart`: the chart of `I.reesSpec` over `U`, the
  spectrum of the Rees algebra of `I(U)`, with `map_comp_reesSpecChart`,
  `isPullback_reesSpecChart` and `reesSpecChart_toBase`.
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSpecCover`: the open cover by these charts.
-/

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme.AffineZariskiSite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {Y : Scheme.{u}} (I : Y.IdealSheafData)

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra

/-- The chart `Spec Γ(Y, U)[I(U)t]` of the relative spectrum of the Rees algebra `⨁ₙ Iⁿ` over an
affine open `U` of `Y`. -/
def reesSpecChart (U : Y.AffineZariskiSite) :
    Spec (.of (_root_.reesAlgebra (I.idealOn U))) ⟶ I.reesSpec :=
  Spec.map (I.reesAlgebraTotalSectionsEquiv U.property).toRingEquiv.toCommRingCatIso.hom ≫
    relativeGluingDataChart ((total).obj I.reesAlgebra).obj.coequifibered_toSectionsPresheaf U ≫
      eqToHom I.reesSpec_def.symm

/-- The chart `reesSpecChart I U` is the chart of the relative spectrum of the algebra `⨁ₙ Iⁿ`, with
its sections over `U` identified with the Rees algebra of `I(U)`. -/
lemma reesSpecChart_def (U : Y.AffineZariskiSite) :
    I.reesSpecChart U =
      Spec.map (I.reesAlgebraTotalSectionsEquiv U.property).toRingEquiv.toCommRingCatIso.hom ≫
        relativeGluingDataChart ((total).obj I.reesAlgebra).obj.coequifibered_toSectionsPresheaf U ≫
          eqToHom I.reesSpec_def.symm :=
  (rfl)

/-- The charts of the relative spectrum of the Rees algebra are compatible with restriction. -/
-- Not a simp lemma: `i` occurs in the left-hand side only inside proofs, so `simp` cannot find it.
@[reassoc]
lemma map_comp_reesSpecChart {U V : Y.AffineZariskiSite} (i : U ⟶ V) :
    Spec.map (CommRingCat.ofHom (reesAlgebra.map _ (I.idealOn_le_comap i))) ≫ I.reesSpecChart V =
      I.reesSpecChart U := by
  let H := ((total).obj I.reesAlgebra).obj.coequifibered_toSectionsPresheaf
  have h : (I.reesAlgebraTotalSectionsEquiv V.property).toRingEquiv.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (reesAlgebra.map _ (I.idealOn_le_comap i)) =
        ((total).obj I.reesAlgebra).obj.sectionsPresheaf.map ((toOpensFunctor Y).map i).op ≫
          (I.reesAlgebraTotalSectionsEquiv U.property).toRingEquiv.toCommRingCatIso.hom :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦
      (I.reesAlgebraTotalSectionsEquiv_restrictSections U.property V.property (toOpens_mono i.le)
        x).symm)
  rw [reesSpecChart_def, reesSpecChart_def]
  -- Composed as terms, since the source of `relativeGluingDataChart` is the spectrum of the
  -- sections of `⨁ₙ Iⁿ` only after unfolding `CommMon.sectionsPresheaf`, which `rw` does not do.
  exact (Spec.map_comp_assoc _ _ _).symm.trans <| (congrArg (Spec.map · ≫ _) h).trans <|
    (Spec.map_comp_assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_comp_relativeGluingDataChart H i))

instance isOpenImmersion_reesSpecChart (U : Y.AffineZariskiSite) :
    IsOpenImmersion (I.reesSpecChart U) := by
  have h := isOpenImmersion_relativeGluingDataChart
    ((total).obj I.reesAlgebra).obj.coequifibered_toSectionsPresheaf U
  have h' : IsOpenImmersion (eqToHom I.reesSpec_def.symm) := inferInstance
  exact MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance
    (MorphismProperty.comp_mem @IsOpenImmersion _ _ h h')

/-- The chart over an affine open `U` is the base change of the projection of the relative spectrum
of the Rees algebra to `Y`. -/
lemma isPullback_reesSpecChart (U : Y.AffineZariskiSite) :
    IsPullback (I.reesSpecChart U)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U)))))
      I.reesSpecToBase U.property.fromSpec := by
  have h : CommRingCat.ofHom
      (algebraMap Γ(Y, U.toOpens) Γ(((total).obj I.reesAlgebra).obj.X, U.toOpens)) ≫
      (I.reesAlgebraTotalSectionsEquiv U.property).toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U))) :=
    CommRingCat.hom_ext (RingHom.ext (I.reesAlgebraTotalSectionsEquiv U.property).commutes)
  have h' := (isPullback_relativeGluingDataChart_fromSpec
    ((total).obj I.reesAlgebra).obj.coequifibered_toSectionsPresheaf U).precomp_iso
      (Scheme.Spec.mapIso
        (I.reesAlgebraTotalSectionsEquiv U.property).toRingEquiv.toCommRingCatIso.op)
  rw [← h, Spec.map_comp, (I.reesSpecChart_def U).trans (Category.assoc _ _ _).symm,
    ← ((total).obj I.reesAlgebra).obj.toSectionsPresheaf_app (op U.toOpens)]
  -- The isomorphism `Scheme.Spec.mapIso` in `h'` is `Spec.map` by definition.
  exact I.isPullback_comp_eqToHom_reesSpecToBase h'

/-- On the chart over `U`, the projection to `Y` is induced by `Γ(Y, U) → Γ(Y, U)[I(U)t]`. -/
@[reassoc (attr := simp)]
lemma reesSpecChart_toBase (U : Y.AffineZariskiSite) :
    I.reesSpecChart U ≫ I.reesSpecToBase =
      Spec.map (CommRingCat.ofHom
        (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U)))) ≫ U.property.fromSpec :=
  (I.isPullback_reesSpecChart U).w

/-- The charts over the affine opens of `Y` cover the relative spectrum of the Rees algebra. -/
@[expose]
def reesSpecCover : I.reesSpec.OpenCover :=
  (((total).obj I.reesAlgebra).obj.relativeSpecCover.pushforwardIso
      (eqToHom I.reesSpec_def.symm)).copy Y.AffineZariskiSite
    (fun U ↦ Spec (.of (_root_.reesAlgebra (I.idealOn U)))) I.reesSpecChart (Equiv.refl _)
    (fun U ↦ Scheme.Spec.mapIso
      (I.reesAlgebraTotalSectionsEquiv U.property).toRingEquiv.toCommRingCatIso.op)
    I.reesSpecChart_def

/-- The member of the cover of the relative spectrum of the Rees algebra indexed by `U` is the chart
over `U`. -/
@[simp]
lemma reesSpecCover_f (U : Y.AffineZariskiSite) : I.reesSpecCover.f U = I.reesSpecChart U :=
  (rfl)

end

end AlgebraicGeometry.Scheme.IdealSheafData
