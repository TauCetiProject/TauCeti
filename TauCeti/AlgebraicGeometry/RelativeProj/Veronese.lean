/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Veronese
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic

/-!
# Relative Proj and Veronese subalgebras

For a graded algebra `A` on a scheme `X` with quasi-coherent homogeneous pieces and `d ≠ 0`,
the relative projective spectra of `A` and its Veronese subalgebra `A^{(d)}` are canonically
isomorphic over `X`. No finite generation or identification of `A₀` with `𝒪_X` is required.

On an affine open `U`, the graded sections of `A^{(d)}` identify with the Veronese subalgebra
of the graded sections of `A` through `CategoryTheory.CommMon.veroneseSectionsEquiv`.
Composing the induced isomorphism of projective spectra with
`AlgebraicGeometry.Proj.veroneseIso` gives `relativeProjVeroneseChartIso`.
These isomorphisms commute with restriction of sections, so glue to
`CategoryTheory.CommMon.relativeProjVeroneseIso`. The chart formulas characterize the glued
isomorphism and its inverse, and both commute with the structure morphisms to `X`.

## References

* [The Stacks Project, Lemma 27.11.8 (0B5J)](https://stacks.math.columbia.edu/tag/0B5J)
* [The Stacks Project, Section 27.15, Relative Proj](https://stacks.math.columbia.edu/tag/01NM)
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.GradedAlgebra DirectSum

namespace CategoryTheory.CommMon

universe u

noncomputable section

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) [NeZero d]

/-- The identification of the graded sections of `A^{(d)}` with the Veronese subalgebra of the
graded sections of `A` is surjective, so it induces a morphism of projective spectra. -/
theorem irrelevant_le_map_veroneseSectionsGradedHom (U : X.Opens) :
    HomogeneousIdeal.irrelevant (veroneseGrading (A.gradedSectionsGrading U) d) ≤
      (HomogeneousIdeal.irrelevant ((A.veronese d).gradedSectionsGrading U)).map
        (A.veroneseSectionsGradedHom d U) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (A.veroneseSectionsGradedHom_rightInverse d U).surjective

/-- The projective spectrum of the graded sections of `A^{(d)}` over `U` identifies with that
of `A`: first identify its graded sections with the Veronese subalgebra of the graded sections
of `A`, then apply the Veronese isomorphism of projective spectra. -/
def relativeProjVeroneseChartIso (U : X.Opens) :
    Proj ((A.veronese d).gradedSectionsGrading U) ≅ Proj (A.gradedSectionsGrading U) :=
  (Proj.mapIso (A.veroneseSectionsGradedHom d U) (A.veroneseSectionsGradedInv d U)
    (A.veroneseSectionsGradedHom_rightInverse d U)
    (A.veroneseSectionsGradedHom_leftInverse d U)).symm ≪≫
      Proj.veroneseIso (A.gradedSectionsGrading U) d

/-- The chart comparison is the morphism induced by the inverse graded Veronese sections
homomorphism followed by the Veronese isomorphism. -/
@[reassoc]
theorem relativeProjVeroneseChartIso_hom (U : X.Opens) :
    (A.relativeProjVeroneseChartIso d U).hom =
      Proj.map (A.veroneseSectionsGradedInv d U)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (A.veroneseSectionsGradedHom_leftInverse d U).surjective) ≫
        (Proj.veroneseIso (A.gradedSectionsGrading U) d).hom := by
  simp only [relativeProjVeroneseChartIso, Iso.trans_hom, Iso.symm_hom, Proj.mapIso_inv]

/-- The inverse chart comparison is the inverse Veronese isomorphism followed by the
morphism induced by the graded Veronese sections homomorphism. -/
@[reassoc]
theorem relativeProjVeroneseChartIso_inv (U : X.Opens) :
    (A.relativeProjVeroneseChartIso d U).inv =
      (Proj.veroneseIso (A.gradedSectionsGrading U) d).inv ≫
        Proj.map (A.veroneseSectionsGradedHom d U)
          (A.irrelevant_le_map_veroneseSectionsGradedHom d U) := by
  simp only [relativeProjVeroneseChartIso, Iso.trans_inv, Iso.symm_inv, Proj.mapIso_hom]

/-- The inverse chart comparison sends a standard open of the graded sections of `A^{(d)}`
to the standard open of the same section placed in the graded sections of `A`. -/
@[simp]
theorem relativeProjVeroneseChartIso_inv_preimage_basicOpen (U : X.Opens)
    (f : ⨁ k, Γ((A.veronese d).X k, U)) :
    (A.relativeProjVeroneseChartIso d U).inv ⁻¹ᵁ
        Proj.basicOpen ((A.veronese d).gradedSectionsGrading U) f =
      Proj.basicOpen (A.gradedSectionsGrading U) (A.veroneseSectionsAlgHom d U f) := by
  simp only [relativeProjVeroneseChartIso, Iso.trans_inv, Iso.symm_inv, Proj.mapIso_hom,
    Scheme.Hom.comp_preimage, Proj.map_preimage_basicOpen,
    Proj.veroneseIso_inv_preimage_basicOpen, coe_veroneseSectionsGradedHom_apply]

/-- The chart comparison identifies the standard opens of corresponding sections. -/
@[simp]
theorem relativeProjVeroneseChartIso_hom_preimage_basicOpen (U : X.Opens)
    (f : ⨁ k, Γ((A.veronese d).X k, U)) :
    (A.relativeProjVeroneseChartIso d U).hom ⁻¹ᵁ
        Proj.basicOpen (A.gradedSectionsGrading U) (A.veroneseSectionsAlgHom d U f) =
      Proj.basicOpen ((A.veronese d).gradedSectionsGrading U) f := by
  rw [← relativeProjVeroneseChartIso_inv_preimage_basicOpen,
    ← Scheme.Hom.comp_preimage, Iso.hom_inv_id, Scheme.Hom.id_preimage]

/-- The inverse chart comparison commutes with the coefficient projection to `Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem relativeProjVeroneseChartIso_inv_toSpecCoeff (U : X.Opens) :
    (A.relativeProjVeroneseChartIso d U).inv ≫
        Proj.toSpecCoeff ((A.veronese d).gradedSectionsGrading U) =
      Proj.toSpecCoeff (A.gradedSectionsGrading U) := by
  dsimp only [relativeProjVeroneseChartIso, Iso.trans_inv, Iso.symm_inv]
  rw [Category.assoc, Proj.mapIso_hom, Proj.map_toSpecCoeff,
    Proj.veroneseIso_inv_toSpecCoeff]
  intro r
  apply Subtype.ext
  apply Subtype.ext
  simp

/-- The chart comparison commutes with the coefficient projection to `Spec Γ(X, U)`. -/
@[reassoc (attr := simp)]
theorem relativeProjVeroneseChartIso_hom_toSpecCoeff (U : X.Opens) :
    (A.relativeProjVeroneseChartIso d U).hom ≫
        Proj.toSpecCoeff (A.gradedSectionsGrading U) =
      Proj.toSpecCoeff ((A.veronese d).gradedSectionsGrading U) := by
  rw [← Iso.eq_inv_comp, relativeProjVeroneseChartIso_inv_toSpecCoeff]

variable [∀ n, (A.X n).IsQuasicoherent]

/-- The inverse Veronese chart comparisons commute with restriction to affine basic opens. -/
@[reassoc]
theorem relativeProjVeroneseChartIso_inv_naturality
    {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    A.relativeProjFunctor.map i ≫ (A.relativeProjVeroneseChartIso d V.toOpens).inv =
      (A.relativeProjVeroneseChartIso d U.toOpens).inv ≫
        (A.veronese d).relativeProjFunctor.map i := by
  dsimp only [relativeProjFunctor, relativeProjVeroneseChartIso, Iso.trans_inv, Iso.symm_inv]
  -- Use term compositions below: the restriction maps are typed over
  -- `(toOpensFunctor X).obj U`, whereas the charts use `U.toOpens`. The two agree by
  -- definition, but tactic rewriting cannot identify their grading instances.
  rw [Proj.mapIso_hom, Proj.mapIso_hom, Category.assoc]
  have h := Proj.map_comp_veroneseIso_inv d
    (A.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
    (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
  refine ((Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ Proj.map (A.veroneseSectionsGradedHom d V.toOpens)
      (A.irrelevant_le_map_veroneseSectionsGradedHom d V.toOpens)) h).trans
          (Category.assoc _ _ _))).trans ?_
  apply congrArg (_ ≫ ·)
  exact (Proj.map_comp _ _ _ _).symm.trans ((Proj.map_congr
    (A.veroneseSectionsGradedHom_comp_restrictGradedSectionsGradedHom d
      ((Scheme.AffineZariskiSite.toOpensFunctor X).map i)).symm _ _).trans
        (Proj.map_comp _ _ _ _))

/-- The affine diagrams defining relative Proj of `A^{(d)}` and `A` are naturally isomorphic
through the Veronese chart comparisons. -/
def relativeProjVeroneseFunctorIso :
    (A.veronese d).relativeProjGluingData.functor ≅ A.relativeProjGluingData.functor :=
  (NatIso.ofComponents (fun U ↦ (A.relativeProjVeroneseChartIso d U.toOpens).symm)
    (fun i ↦ A.relativeProjVeroneseChartIso_inv_naturality d i)).symm

/-- The forward component of the natural Veronese comparison is the chart comparison. -/
@[simp]
theorem relativeProjVeroneseFunctorIso_hom_app (U : X.AffineZariskiSite) :
    (A.relativeProjVeroneseFunctorIso d).hom.app U =
      (A.relativeProjVeroneseChartIso d U.toOpens).hom :=
  (rfl)

/-- The inverse component of the natural Veronese comparison is the inverse chart comparison. -/
@[simp]
theorem relativeProjVeroneseFunctorIso_inv_app (U : X.AffineZariskiSite) :
    (A.relativeProjVeroneseFunctorIso d).inv.app U =
      (A.relativeProjVeroneseChartIso d U.toOpens).inv :=
  (rfl)

/-- Relative Proj is unchanged by taking a nonzero Veronese subalgebra. On each affine open
of the base this is `relativeProjVeroneseChartIso`. -/
def relativeProjVeroneseIso : (A.veronese d).relativeProj ≅ A.relativeProj :=
  HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)

/-- The forward map of the relative Veronese isomorphism is the colimit comparison. -/
theorem relativeProjVeroneseIso_hom_def :
    (A.relativeProjVeroneseIso d).hom =
      (HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom :=
  (rfl)

/-- On the chart over an affine open, the relative Veronese isomorphism is the Veronese
isomorphism of the projective spectra of graded sections. -/
@[reassoc (attr := simp)]
theorem relativeProjCover_f_relativeProjVeroneseIso_hom (U : X.AffineZariskiSite) :
    (A.veronese d).relativeProjCover.f U ≫ (A.relativeProjVeroneseIso d).hom =
      (A.relativeProjVeroneseChartIso d U.toOpens).hom ≫ A.relativeProjCover.f U :=
  HasColimit.ι_isoOfNatIso_hom (A.relativeProjVeroneseFunctorIso d) U

/-- The preimage of an open `W` of `Proj_X(A)` in the chart over `U` is its preimage along the
inverse chart comparison followed by the chart of `Proj_X(A^{(d)})` and the Veronese isomorphism. -/
theorem colimit_ι_preimage_eq_veroneseIso_inv_preimage (U : X.AffineZariskiSite)
    (W : (colimit A.relativeProjGluingData.functor).Opens) :
    colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ W =
      (Proj.veroneseIso (A.gradedSectionsGrading U.toOpens) d).inv ⁻¹ᵁ
        (Proj.map (A.veroneseSectionsGradedHom d U.toOpens)
          (A.irrelevant_le_map_veroneseSectionsGradedHom d U.toOpens) ⁻¹ᵁ
            (colimit.ι (A.veronese d).relativeProjGluingData.functor U ⁻¹ᵁ
              ((HasColimit.isoOfNatIso (A.relativeProjVeroneseFunctorIso d)).hom ⁻¹ᵁ W))) := by
  ext z
  -- `erw` unfolds the chart and colimit carriers when evaluating scheme compositions.
  have hchart : (A.relativeProjVeroneseIso d).hom
      ((A.veronese d).relativeProjCover.f U
        ((A.relativeProjVeroneseChartIso d U.toOpens).inv z)) = A.relativeProjCover.f U z := by
    have h : (A.relativeProjVeroneseChartIso d U.toOpens).inv ≫
        (A.veronese d).relativeProjCover.f U ≫ (A.relativeProjVeroneseIso d).hom =
        A.relativeProjCover.f U := by
      erw [A.relativeProjCover_f_relativeProjVeroneseIso_hom, Iso.inv_hom_id_assoc]
    exact congrArg (fun f ↦ f z) h
  have hinv : (A.relativeProjVeroneseChartIso d U.toOpens).inv z =
      Proj.map (A.veroneseSectionsGradedHom d U.toOpens)
        (A.irrelevant_le_map_veroneseSectionsGradedHom d U.toOpens)
        ((Proj.veroneseIso (A.gradedSectionsGrading U.toOpens) d).inv z) := by
    erw [A.relativeProjVeroneseChartIso_inv, Scheme.Hom.comp_apply]
  rw [hinv] at hchart
  exact (congrArg (· ∈ W) hchart.symm).to_iff

/-- The inverse relative Veronese isomorphism is the inverse chart comparison on every
affine open of the base. -/
@[reassoc (attr := simp)]
theorem relativeProjCover_f_relativeProjVeroneseIso_inv (U : X.AffineZariskiSite) :
    A.relativeProjCover.f U ≫ (A.relativeProjVeroneseIso d).inv =
      (A.relativeProjVeroneseChartIso d U.toOpens).inv ≫ (A.veronese d).relativeProjCover.f U :=
  HasColimit.ι_isoOfNatIso_inv (A.relativeProjVeroneseFunctorIso d) U

/-- The relative Veronese isomorphism lies over the original base scheme. -/
@[reassoc (attr := simp)]
theorem relativeProjVeroneseIso_hom_relativeProjToBase :
    (A.relativeProjVeroneseIso d).hom ≫ A.relativeProjToBase =
      (A.veronese d).relativeProjToBase := by
  refine (A.veronese d).relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ ?_
  -- As in chart naturality, the cover and chart maps use definitionally equal gradings
  -- indexed by `(toOpensFunctor X).obj U` and `U.toOpens`. Even with `Category.assoc`,
  -- `simp` leaves `(chart.hom ≫ cover.f U) ≫ relativeProjToBase` unreduced. Composing
  -- the typed equalities avoids matching these grading instances during rewriting.
  exact (A.relativeProjCover_f_relativeProjVeroneseIso_hom_assoc d U _).trans
    ((congrArg (_ ≫ ·) (A.relativeProjCover_f_relativeProjToBase U)).trans
      ((A.relativeProjVeroneseChartIso_hom_toSpecCoeff_assoc d U.toOpens _).trans
        ((A.veronese d).relativeProjCover_f_relativeProjToBase U).symm))

/-- The inverse relative Veronese isomorphism also lies over the original base scheme. -/
@[reassoc (attr := simp)]
theorem relativeProjVeroneseIso_inv_relativeProjToBase :
    (A.relativeProjVeroneseIso d).inv ≫ (A.veronese d).relativeProjToBase =
      A.relativeProjToBase := by
  rw [Iso.inv_comp_eq, relativeProjVeroneseIso_hom_relativeProjToBase]

end

end CategoryTheory.CommMon
