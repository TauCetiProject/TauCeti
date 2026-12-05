/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic

/-!
# Resolving section evaluation by blowing up the base ideal

Let `π` be the blowup of the base ideal of a family `s` of sections of a line bundle `L`, with
exceptional ideal `E`. The evaluation of the pulled-back sections factors through the line
bundle `InvertibleSheaf.resolvedLineBundle L s ≅ E ⊗ π^* L` and its inclusion into `π^* L`
(`InvertibleSheaf.resolvedLineBundleι`). The factorization
`InvertibleSheaf.resolvedSectionEvaluation` is an epimorphism; it is the evaluation of the
family `InvertibleSheaf.resolvedSections`, whose nonvanishing loci cover the blowup. These
sections can therefore be used to construct a morphism to projective space.

## References

* The division by the exceptional ideal is adapted from
  `QPainleve/AlgebraicGeometry/CartierDivisor/SectionDivision.lean` and
  `QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/Extension.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {ι : Type u} (s : ι → Γ(L.obj, ⊤))

/-- The line bundle of the resolved family on the blowup of the base ideal: the pullback of `L`
twisted by the exceptional ideal. -/
def resolvedLineBundle : InvertibleSheaf (L.baseIdeal s).blowup :=
  (L.baseIdeal s).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf.tensorProduct
    ((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L)

/-- The resolved line bundle is the tensor product of the exceptional ideal with the pullback
of `L`. -/
def resolvedLineBundleIso :
    (L.resolvedLineBundle s).obj ≅ ((L.baseIdeal s).comap (L.baseIdeal s).blowupToBase).sheaf ⊗
      ((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).obj :=
  tensorProductObjIso _ _ ≪≫ whiskerRightIso
    (eqToIso (L.baseIdeal s).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf_obj) _

/-- The inclusion of the resolved line bundle into the pullback of `L`, induced by the inclusion
of the exceptional ideal into the structure sheaf. -/
def resolvedLineBundleι :
    (L.resolvedLineBundle s).obj ⟶
      ((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).obj :=
  (L.resolvedLineBundleIso s).hom ≫
    ((L.baseIdeal s).comap (L.baseIdeal s).blowupToBase).sheafιUnit ▷ _ ≫ (λ_ _).hom

/-- The base ideal of the pulled-back family is the exceptional ideal. -/
private theorem imageIdealSheaf_dualEvaluation_pullbackSections :
    (((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).dualEvaluation
      (((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).obj.sectionEvaluation
        fun i ↦ (L.baseIdeal s).blowupToBase.pullbackSections L.obj ⊤ (s i))).imageIdealSheaf =
      (L.baseIdeal s).comap (L.baseIdeal s).blowupToBase :=
  (InvertibleSheaf.baseIdeal_eq_imageIdealSheaf_dualEvaluation _ _).symm.trans
    (L.baseIdeal_pullbackSections _ s)

/-- The evaluation of the pulled-back sections, factored through the resolved line bundle. -/
def resolvedSectionEvaluation :
    (SheafOfModules.free (R := (L.baseIdeal s).blowup.ringCatSheaf) ι :
      (L.baseIdeal s).blowup.Modules) ⟶ (L.resolvedLineBundle s).obj :=
  ((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).toImageIdealSheafTensor
      (((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).obj.sectionEvaluation
        fun i ↦ (L.baseIdeal s).blowupToBase.pullbackSections L.obj ⊤ (s i)) ≫
    eqToHom (congrArg (·.sheaf) (L.imageIdealSheaf_dualEvaluation_pullbackSections s)) ▷ _ ≫
    (L.resolvedLineBundleIso s).inv

/-- The resolved evaluation is an epimorphism. -/
instance epi_resolvedSectionEvaluation : Epi (L.resolvedSectionEvaluation s) := by
  let M := (InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L
  let q := M.toImageIdealSheafTensor
    (M.obj.sectionEvaluation fun i ↦ (L.baseIdeal s).blowupToBase.pullbackSections L.obj ⊤ (s i))
  let g := eqToHom (congrArg (·.sheaf) (L.imageIdealSheaf_dualEvaluation_pullbackSections s)) ▷
    M.obj ≫ (L.resolvedLineBundleIso s).inv
  have : Epi q := M.epi_toImageIdealSheafTensor _
  have : IsIso g := by dsimp only [g]; infer_instance
  exact epi_comp q g

/-- The resolved evaluation followed by the inclusion into the pullback of `L` is the
evaluation of the pulled-back sections. -/
-- Only the unassociated form is `simp`: the `simpNF` linter finds that the left-hand side of the
-- `_assoc` form already simplifies with this lemma and `Opens.map_top`.
@[simp, reassoc]
theorem resolvedSectionEvaluation_resolvedLineBundleι :
    L.resolvedSectionEvaluation s ≫ L.resolvedLineBundleι s =
      ((InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L).obj.sectionEvaluation
        fun i ↦ (L.baseIdeal s).blowupToBase.pullbackSections L.obj ⊤ (s i) := by
  let M := (InvertibleSheaf.pullback (L.baseIdeal s).blowupToBase).obj L
  let ev := M.obj.sectionEvaluation
    fun i ↦ (L.baseIdeal s).blowupToBase.pullbackSections L.obj ⊤ (s i)
  let h := L.imageIdealSheaf_dualEvaluation_pullbackSections s
  let E := (L.baseIdeal s).comap (L.baseIdeal s).blowupToBase
  -- Cancel the identification of the resolved line bundle, then move the transport into the
  -- inclusion of the exceptional ideal.
  have hι : (eqToHom (congrArg (·.sheaf) h) ▷ M.obj ≫ (L.resolvedLineBundleIso s).inv) ≫
      (L.resolvedLineBundleIso s).hom ≫ E.sheafιUnit ▷ M.obj ≫ (λ_ M.obj).hom =
      (M.dualEvaluation ev).imageIdealSheaf.sheafιUnit ▷ M.obj ≫ (λ_ M.obj).hom := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc,
      Scheme.IdealSheafData.eqToHom_sheafιUnit h]
  -- Unfolding both definitions, the composite is `q ≫ (g ≫ e⁻¹) ≫ e ≫ ι ▷ M ≫ λ`, where `q` is
  -- the factorization of `ev` through `J ⊗ M`.
  have hassoc : L.resolvedSectionEvaluation s ≫ L.resolvedLineBundleι s =
      M.toImageIdealSheafTensor ev ≫ (eqToHom (congrArg (·.sheaf) h) ▷ M.obj ≫
        (L.resolvedLineBundleIso s).inv) ≫ (L.resolvedLineBundleIso s).hom ≫
        E.sheafιUnit ▷ M.obj ≫ (λ_ M.obj).hom :=
    Category.assoc _ _ _
  rw [hassoc, hι]
  exact M.toImageIdealSheafTensor_comp ev

/-- The resolved family of sections of the resolved line bundle. -/
def resolvedSections (i : ι) : Γ((L.resolvedLineBundle s).obj, ⊤) :=
  (L.resolvedLineBundle s).obj.unitHomEquivTop
    (SheafOfModules.ιFree i ≫ L.resolvedSectionEvaluation s)

/-- The evaluation of the resolved sections is the resolved evaluation. -/
@[simp]
theorem sectionEvaluation_resolvedSections :
    (L.resolvedLineBundle s).obj.sectionEvaluation (L.resolvedSections s) =
      L.resolvedSectionEvaluation s :=
  sectionEvaluation_unitHomEquivTop _ _

/-- The resolved sections generate the resolved line bundle everywhere. -/
theorem iSup_nonvanishingLocus_resolvedSections :
    ⨆ i, (L.resolvedLineBundle s).obj.nonvanishingLocus (L.resolvedSections s i) = ⊤ := by
  rw [← baseIdeal_eq_top_iff, baseIdeal_eq_top_iff_epi_sectionEvaluation,
    sectionEvaluation_resolvedSections]
  infer_instance

end TauCeti.AlgebraicGeometry.InvertibleSheaf
