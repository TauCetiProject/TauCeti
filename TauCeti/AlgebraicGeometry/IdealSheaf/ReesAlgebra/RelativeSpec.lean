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
public import TauCeti.RingTheory.ReesAlgebra.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# The relative spectrum of the Rees algebra of an ideal sheaf

Let `I` be an ideal sheaf on a scheme `Y`. The direct sum `⨁ₙ Iⁿ` is a quasi-coherent commutative
`𝒪_Y`-algebra, whose sections over an affine open `U` are the Rees algebra `Γ(Y, U)[I(U)t]`. This
file describes its relative spectrum over `Y` by the spectra of these Rees algebras.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.reesCommMon`: the `𝒪_Y`-algebra `⨁ₙ Iⁿ`.
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSectionsEquiv`: the sections of `⨁ₙ Iⁿ` over an
  affine open `U` are the Rees algebra of `I(U)`, compatibly with restriction
  (`reesSectionsEquiv_restrictSections`).
* `AlgebraicGeometry.Scheme.IdealSheafData.reesSpecChart`: the chart of `Spec_Y (⨁ₙ Iⁿ)` over `U`,
  the spectrum of the Rees algebra of `I(U)`, with `map_comp_reesSpecChart` and
  `isPullback_reesSpecChart`.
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

/-- The identification of the direct sum of the sections of the powers of `I` with the Rees algebra
is compatible with restriction. -/
lemma reesAlgebraSectionsEquiv_restrictGradedSections {U V : Y.AffineZariskiSite} (i : U ⟶ V)
    (y : ⨁ n, Γ(I.reesAlgebra.obj.X n, V.toOpens)) :
    I.reesAlgebraSectionsEquiv U.property
        (I.reesAlgebra.obj.restrictGradedSections (homOfLE (toOpens_mono i.le)) y) =
      reesAlgebra.map _ (I.idealOn_le_comap i) (I.reesAlgebraSectionsEquiv V.property y) := by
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
    rw [reesAlgebra.coe_map]
    refine (I.coe_reesAlgebraSectionsEquiv_of U.property n _).trans
      (Eq.trans ?_ (congrArg _ (I.coe_reesAlgebraSectionsEquiv_of V.property n x)).symm)
    exact (congrArg (fun a : Γ(Y, U.toOpens) ↦ Polynomial.monomial n a) hg).trans
      (Polynomial.map_monomial _).symm

/-- The identification of the sections of `⨁ₙ Iⁿ` with the Rees algebras of the ideals `I(U)` is
compatible with restriction. -/
lemma reesSectionsEquiv_restrictSections {U V : Y.AffineZariskiSite} (i : U ⟶ V)
    (x : Γ(I.reesCommMon.X, V.toOpens)) :
    I.reesSectionsEquiv U (I.reesCommMon.restrictSections (homOfLE (toOpens_mono i.le)) x) =
      reesAlgebra.map _ (I.idealOn_le_comap i) (I.reesSectionsEquiv V x) := by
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
  rw [reesSectionsEquiv_apply, reesSectionsEquiv_apply]
  exact (congrArg (I.reesAlgebraSectionsEquiv U.property) h₁).trans
    ((I.reesAlgebraSectionsEquiv_restrictGradedSections i y).trans (congrArg
      (fun z ↦ reesAlgebra.map _ (I.idealOn_le_comap i)
        (I.reesAlgebraSectionsEquiv V.property z)) h₂.symm))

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

/-- The charts of the relative spectrum of the Rees algebra are compatible with restriction. -/
-- Not a simp lemma: `i` occurs in the left-hand side only inside proofs, so `simp` cannot find it.
@[reassoc]
lemma map_comp_reesSpecChart {U V : Y.AffineZariskiSite} (i : U ⟶ V) :
    Spec.map (CommRingCat.ofHom (reesAlgebra.map _ (I.idealOn_le_comap i))) ≫ I.reesSpecChart V =
      I.reesSpecChart U := by
  let H := I.reesCommMon.coequifibered_toSectionsPresheaf
  have h : (I.reesSectionsEquiv V).toRingEquiv.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (reesAlgebra.map _ (I.idealOn_le_comap i)) =
        I.reesCommMon.sectionsPresheaf.map ((toOpensFunctor Y).map i).op ≫
          (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.hom :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦ (I.reesSectionsEquiv_restrictSections i x).symm)
  rw [reesSpecChart_def, reesSpecChart_def]
  -- Composed as terms, since the source of `relativeGluingDataChart` is the spectrum of the
  -- sections of `⨁ₙ Iⁿ` only after unfolding `CommMon.sectionsPresheaf`, which `rw` does not do.
  exact (Spec.map_comp_assoc _ _ _).symm.trans <| (congrArg (Spec.map · ≫ _) h).trans <|
    (Spec.map_comp_assoc _ _ _).trans <| congrArg (_ ≫ ·) (map_comp_relativeGluingDataChart H i)

instance isOpenImmersion_reesSpecChart (U : Y.AffineZariskiSite) :
    IsOpenImmersion (I.reesSpecChart U) := by
  have h := isOpenImmersion_relativeGluingDataChart
    I.reesCommMon.coequifibered_toSectionsPresheaf U
  exact MorphismProperty.comp_mem @IsOpenImmersion _ _ inferInstance h

/-- The chart over an affine open `U` is the base change of the projection of the relative spectrum
of the Rees algebra to `Y`. -/
lemma isPullback_reesSpecChart (U : Y.AffineZariskiSite) :
    IsPullback (I.reesSpecChart U)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U)))))
      I.reesCommMon.relativeSpecToBase U.property.fromSpec := by
  have h : CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) Γ(I.reesCommMon.X, U.toOpens)) ≫
      (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (algebraMap Γ(Y, U.toOpens) (_root_.reesAlgebra (I.idealOn U))) :=
    CommRingCat.hom_ext (RingHom.ext (I.reesSectionsEquiv U).commutes)
  have h' := (isPullback_relativeGluingDataChart_fromSpec
    I.reesCommMon.coequifibered_toSectionsPresheaf U).precomp_iso
      (Scheme.Spec.mapIso (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.op)
  rw [← h, Spec.map_comp, reesSpecChart_def, ← I.reesCommMon.toSectionsPresheaf_app (op U.toOpens)]
  -- The isomorphism `Scheme.Spec.mapIso` in `h'` is `Spec.map` by definition.
  exact h'

/-- The charts over the affine opens of `Y` cover the relative spectrum of the Rees algebra. -/
@[expose]
def reesSpecCover : I.reesCommMon.relativeSpec.OpenCover :=
  (relativeGluingData I.reesCommMon.coequifibered_toSectionsPresheaf).cover.copy Y.AffineZariskiSite
    (fun U ↦ Spec (.of (_root_.reesAlgebra (I.idealOn U)))) I.reesSpecChart (Equiv.refl _)
    (fun U ↦ Scheme.Spec.mapIso (I.reesSectionsEquiv U).toRingEquiv.toCommRingCatIso.op)
    I.reesSpecChart_def

/-- The member of the cover of the relative spectrum of the Rees algebra indexed by `U` is the chart
over `U`. -/
@[simp]
lemma reesSpecCover_f (U : Y.AffineZariskiSite) : I.reesSpecCover.f U = I.reesSpecChart U :=
  (rfl)

end

end AlgebraicGeometry.Scheme.IdealSheafData
