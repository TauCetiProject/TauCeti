/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.SectionEvaluation
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

/-!
# Points of projective space given by sections of a line bundle

For a finite type `I`, the projective bundle `P(𝒪_S^I)` of the free module on `I` over a scheme
`S` is projective space over `S` with homogeneous coordinates indexed by `I`.

For a morphism `f : T ⟶ S`, a line bundle `L` on `T` and global sections `s : I → Γ(L, ⊤)` with
no common zero (`⨆ i, L.nonvanishingLocus (s i) = ⊤`), the map `f^* 𝒪_S^I ≅ 𝒪_T^I ⟶ L` sending
the `i`-th basis section to `s i`, the evaluation `Scheme.Modules.sectionEvaluation L s`, is an
epimorphism (`Scheme.Modules.epi_freeHomEquiv_symm_of_iSup_nonvanishingLocus_eq_top`), so
`projectiveBundle.classifyingMap` gives the point `projectiveBundle.ofSections f L s hs` of
`P(𝒪_S^I)` over `f` (`projectiveBundle.ofSections_projection`). For the trivial line bundle, with
sections the functions `v : I → Γ(T, ⊤)` without common zero, this is the point
`projectiveBundle.ofCoords f v hv` with homogeneous coordinates `v`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionQuotient f L s`: the map
  `f^* 𝒪_S^I ⟶ L` sending the `i`-th basis section to `s i`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.ofSections f L s hs`: the point of
  `P(𝒪_S^I)` over `f` given by the sections `s`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.ofCoords f v hv`: the point of
  `P(𝒪_S^I)` over `f` with homogeneous coordinates `v`.

## Attribution

`ofCoords` plays the role of `New.Variety.exists_isHomogeneousCoords` for `ProjSpace` in
`src/Lib/General/Geometry/ProjectiveSpace.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where projective space is a scheme over `ℤ`
with a chosen hyperplane bundle and points are given by homogeneous coordinates for it.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

universe u

variable {S T : Scheme.{u}} {I : Type u} [Finite I] (f : T ⟶ S) (L : InvertibleSheaf T)

/-- The map `f^* 𝒪_S^I ≅ 𝒪_T^I ⟶ L` sending the `i`-th basis section to the global section
`s i` of `L`: the evaluation `Scheme.Modules.sectionEvaluation L s` after the identification of
`f^* 𝒪_S^I` with `𝒪_T^I`. -/
def sectionQuotient (s : I → Γ(L.obj, ⊤)) :
    ((QuasicoherentSheaf.pullback f).obj (QuasicoherentSheaf.free S I)).obj ⟶ L.obj :=
  eqToHom (QuasicoherentSheaf.pullback_obj_obj f _) ≫
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ≫ L.obj.sectionEvaluation s

/-- `sectionQuotient f L s` is the evaluation of `s` after the identification of `f^* 𝒪_S^I` with
`𝒪_T^I`. -/
theorem sectionQuotient_def (s : I → Γ(L.obj, ⊤)) :
    sectionQuotient f L s = eqToHom (QuasicoherentSheaf.pullback_obj_obj f _) ≫
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ≫
        L.obj.sectionEvaluation s :=
  (rfl)

/-- After the identification of `f^* 𝒪_S^I` with the pullback of modules, `sectionQuotient f L s`
is the evaluation of `s` precomposed with the identification of the pullback of `𝒪_S^I` with
`𝒪_T^I`. -/
theorem eqToHom_sectionQuotient (s : I → Γ(L.obj, ⊤)) :
    eqToHom (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free S I)).symm ≫
        sectionQuotient f L s =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ≫
        L.obj.sectionEvaluation s := by
  rw [sectionQuotient_def]
  -- `rw` does not match `eqToHom_trans_assoc` here, as the two `eqToHom`s are composed in
  -- `SheafOfModules` and in `T.Modules`.
  exact (eqToHom_trans_assoc _ _ _).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))

/-- `sectionQuotient f L s` sends the pullback of the `i`-th basis section to `s i`. -/
@[simp]
theorem pullback_map_ιFree_sectionQuotient (s : I → Γ(L.obj, ⊤)) (i : I) :
    (SheafOfModules.pullback f.toRingCatSheafHom).map (SheafOfModules.ιFree i) ≫
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f (QuasicoherentSheaf.free S I)).symm ≫
        sectionQuotient f L s =
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫
        L.obj.unitHomEquivTop.symm (s i) := by
  -- Mathlib's rule for the generators is stated with the composition of `SheafOfModules`, which
  -- `rw` does not match against the composition of `T.Modules`, so it enters as a `calc` step.
  calc _ = (SheafOfModules.pullback f.toRingCatSheafHom).map (SheafOfModules.ιFree i) ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ≫
          L.obj.sectionEvaluation s := whisker_eq _ (eqToHom_sectionQuotient f L s)
    _ = SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫ SheafOfModules.ιFree i ≫
          L.obj.sectionEvaluation s :=
        SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom_assoc _ i _
    _ = _ := by rw [Scheme.Modules.ιFree_sectionEvaluation]

/-- If the sections `s i` have no common zero, `sectionQuotient f L s` is an epimorphism. -/
theorem epi_sectionQuotient {s : I → Γ(L.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) : Epi (sectionQuotient f L s) := by
  have : Epi (L.obj.sectionEvaluation s) :=
    epi_freeHomEquiv_symm_of_iSup_nonvanishingLocus_eq_top s hs
  -- The composite is taken in `T.Modules`; its first two factors are isomorphisms.
  change @Epi T.Modules _ _ _ _
  exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom
    (eqToIso (QuasicoherentSheaf.pullback_obj_obj f _))))
    (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)) this)

/-- **The point of projective space given by sections of a line bundle.** For global sections
`s : I → Γ(L, ⊤)` of a line bundle `L` on `T` with no common zero, the morphism `T ⟶ P(𝒪_S^I)`
over `f` classifying the invertible quotient `sectionQuotient f L s` of `f^* 𝒪_S^I`. -/
def ofSections (s : I → Γ(L.obj, ⊤)) (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj :=
  have := epi_sectionQuotient f L hs
  classifyingMap f _ L (sectionQuotient f L s)

/-- The point given by the sections `s` is the morphism classifying `sectionQuotient f L s`. -/
theorem ofSections_def (s : I → Γ(L.obj, ⊤)) (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    have := epi_sectionQuotient f L hs
    ofSections f L s hs = classifyingMap f _ L (sectionQuotient f L s) :=
  (rfl)

/-- The point given by the sections `s` lies over `f`. -/
@[reassoc (attr := simp)]
theorem ofSections_projection (s : I → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ofSections f L s hs ≫ projection S _ = f := by
  have := epi_sectionQuotient f L hs
  exact classifyingMap_projection f _ L (sectionQuotient f L s)

omit [Finite I] in
/-- Functions without common zero are sections of the trivial line bundle without common zero. -/
theorem iSup_nonvanishingLocus_tensorUnit {v : I → Γ(T, ⊤)}
    (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    ⨆ i, (𝟙_ (InvertibleSheaf T)).obj.nonvanishingLocus (v i) = ⊤ := by
  refine (iSup_congr fun i ↦ ?_).trans hv
  exact Scheme.Modules.nonvanishingLocus_unit (v i)

/-- **The point of projective space with homogeneous coordinates `v`.** For functions
`v : I → Γ(T, ⊤)` with no common zero, the point of `P(𝒪_S^I)` over `f` given by `v` as sections
of the trivial line bundle. -/
def ofCoords (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj :=
  ofSections f (𝟙_ (InvertibleSheaf T)) v (iSup_nonvanishingLocus_tensorUnit hv)

/-- The point with homogeneous coordinates `v` is the point given by `v` as sections of the
trivial line bundle. -/
theorem ofCoords_def (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    ofCoords f v hv =
      ofSections f (𝟙_ (InvertibleSheaf T)) v (iSup_nonvanishingLocus_tensorUnit hv) :=
  (rfl)

/-- The point with homogeneous coordinates `v` lies over `f`. -/
@[reassoc (attr := simp)]
theorem ofCoords_projection (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    ofCoords f v hv ≫ projection S _ = f :=
  ofSections_projection f (𝟙_ (InvertibleSheaf T)) v _

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
