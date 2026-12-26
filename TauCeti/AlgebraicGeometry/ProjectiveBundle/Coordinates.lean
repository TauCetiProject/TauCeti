/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.SectionEvaluation
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BasicOpen
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.UniversalProperty

/-!
# Points of projective space given by sections of a line bundle

For a finite type `I`, the projective bundle `P(𝒪_S^I)` of the free module on `I` over a scheme
`S` is projective space over `S` with homogeneous coordinates indexed by `I`.

For a morphism `f : T ⟶ S`, a line bundle `L` on `T` and global sections `s : I → Γ(L, ⊤)` with
no common zero (`⨆ i, L.nonvanishingLocus (s i) = ⊤`), the map `f^* 𝒪_S^I ≅ 𝒪_T^I ⟶ L` sending
the `i`-th basis section to `s i`, the evaluation `Scheme.Modules.sectionEvaluation L s`, is an
epimorphism (`epi_freeHomEquiv_symm_of_iSup_nonvanishingLocus_eq_top`), so
`projectiveBundle.classifyingMap` gives the point `projectiveBundle.ofSections f L s hs` of
`P(𝒪_S^I)` over `f` (`projectiveBundle.ofSections_projection`). For the trivial line bundle, with
sections the functions `v : I → Γ(T, ⊤)` without common zero, this is the point
`projectiveBundle.ofCoords f v hv` with homogeneous coordinates `v`.

By the universal property of `P(𝒪_S^I)`, a point `a` over `f` is the point given by the sections `s`
exactly when some lift of `a` from `𝒪(1)` to `L` (`AlgebraicGeometry.Scheme.Hom.IsSectionLift`),
that is pullback of sections followed by an isomorphism `a^* 𝒪(1) ≅ L`, sends the homogeneous
coordinates to the `s i`. For the trivial line bundle this says that `v` is a vector of homogeneous
coordinates of `a` in the sense of `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates`. Every
point is given by sections, namely by the pullbacks of the homogeneous coordinates. The equality
criteria, the compatibility with precomposition and the preimages of the standard opens below follow
from the corresponding statements for lifts of sections and for homogeneous coordinates.

## Main definitions

* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.sectionQuotient f L s`: the map
  `f^* 𝒪_S^I ⟶ L` sending the `i`-th basis section to `s i`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.ofSections f L s hs`: the point of
  `P(𝒪_S^I)` over `f` given by the sections `s`.
* `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.ofCoords f v hv`: the point of
  `P(𝒪_S^I)` over `f` with homogeneous coordinates `v`.

## Main results

* `projectiveBundle.eq_ofSections_iff`, `projectiveBundle.eq_ofSections_iff_exists_isSectionLift`:
  the characterization of the point given by sections by its invertible quotient, and by the lifts
  of the point to sections of `𝒪(1)`.
* `projectiveBundle.eq_ofCoords_iff`: a point is `ofCoords f v hv` exactly when `v` is a vector of
  homogeneous coordinates of it for the homogeneous coordinate sections of `𝒪(1)`.
* `projectiveBundle.exists_eq_ofSections`: every point of `P(𝒪_S^I)` over `f` is given by sections,
  as the standard opens of the basis sections cover `P(𝒪_S^I)`
  (`projectiveBundle.iSup_basicOpen_freeSection_eq_top`).
* `projectiveBundle.ofSections_eq_ofSections_iff`, `projectiveBundle.ofCoords_eq_ofCoords_iff`: two
  families of sections give the same point exactly when an isomorphism of line bundles matches
  them, and two vectors of homogeneous coordinates exactly when they differ by a unit.
* `projectiveBundle.comp_ofSections`, `projectiveBundle.comp_ofCoords`: precomposing with a morphism
  pulls the sections and the coordinates back.
* `projectiveBundle.ofSections_preimage_basicOpen`, `projectiveBundle.ofCoords_preimage_basicOpen`:
  the preimages of the standard opens of the basis sections.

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

/-- `sectionQuotient f L s`, as a morphism out of the pullback of modules `f^* 𝒪_S^I`, sends the
pullback of the `i`-th basis section to `s i`. -/
-- Not `@[simp]`: simp first rewrites `pullbackCompιIso` on the left-hand side to an `eqToHom`.
theorem pullbackCompιIso_inv_sectionQuotient_app_pullbackSections (s : I → Γ(L.obj, ⊤)) (i : I) :
    Scheme.Modules.Hom.app (M := (Scheme.Modules.pullback f).obj (QuasicoherentSheaf.free S I).obj)
        ((QuasicoherentSheaf.pullbackCompιIso f).inv.app (QuasicoherentSheaf.free S I) ≫
          sectionQuotient f L s) ⊤
      (f.pullbackSections _ ⊤ ((SheafOfModules.freeSection i).eval (.op ⊤))) = s i := by
  have hι : (Scheme.Modules.unitHomEquivTop (QuasicoherentSheaf.free S I).obj).symm
      ((SheafOfModules.freeSection i).eval (.op ⊤)) = SheafOfModules.ιFree i :=
    (Equiv.symm_apply_eq _).2 (Scheme.Modules.unitHomEquivTop_ιFree i).symm
  refine (Scheme.Modules.app_pullbackSections_eq_unitHomEquivTop_comp f _ _ _).trans
    ((Equiv.eq_symm_apply _).1 ?_)
  refine (congrArg (fun t ↦ (Scheme.Modules.pullbackObjUnitIso f).inv ≫
    (Scheme.Modules.pullback f).map t ≫ _) hι).trans ?_
  -- `pullbackCompιIso` is the transport along `pullback_obj_obj`.
  rw [QuasicoherentSheaf.pullbackCompιIso_inv_app]
  -- The rule for the generators is stated with `SheafOfModules.pullback f.toRingCatSheafHom` and
  -- the composition of `SheafOfModules`. By definition these are `Scheme.Modules.pullback f` and
  -- the composition of `T.Modules` in the goal, but `rw` does not match them, so it enters by
  -- `refine`.
  refine (whisker_eq _ (pullback_map_ιFree_sectionQuotient f L s i)).trans ?_
  exact (whisker_eq _ (eq_whisker (Scheme.Modules.pullbackObjUnitIso_hom f).symm _)).trans
    (Iso.inv_hom_id_assoc (Scheme.Modules.pullbackObjUnitIso f) _)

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

/-- A point `a` of `P(𝒪_S^I)` over `f` is the point given by the sections `s` exactly when its
invertible quotient of `f^* 𝒪_S^I` identifies with `sectionQuotient f L s`. -/
theorem eq_ofSections_iff {a : T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj}
    (ha : a ≫ projection S _ = f) (s : I → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    a = ofSections f L s hs ↔
      ∃ e : (quotientLine (QuasicoherentSheaf.free S I) a).obj ≅ L.obj,
        quotientOfMap (QuasicoherentSheaf.free S I) ha ≫ e.hom =
          (QuasicoherentSheaf.pullbackCompιIso f).inv.app _ ≫ sectionQuotient f L s :=
  have := epi_sectionQuotient f L hs
  eq_classifyingMap_iff _ ha L (sectionQuotient f L s)

/-- **A point is given by the pullbacks of the homogeneous coordinates.** A point `a` of
`P(𝒪_S^I)` over `f` is the point given by the sections `s` of `L` exactly when some lift of `a` from
`𝒪(1)` to `L`, that is pullback of sections followed by an isomorphism `a^* 𝒪(1) ≅ L`, sends the
`i`-th homogeneous coordinate, the tautological section of the `i`-th basis section of `𝒪_S^I`, to
`s i`. -/
theorem eq_ofSections_iff_exists_isSectionLift
    {a : T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj}
    (ha : a ≫ projection S _ = f) (s : I → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    a = ofSections f L s hs ↔
      ∃ Φ, a.IsSectionLift (twistingSheaf S _ 1).obj L.obj Φ ∧ ∀ i,
        Φ (tautologicalSection S (QuasicoherentSheaf.free S I).obj ⊤
          ((SheafOfModules.freeSection i).eval (.op ⊤))) = s i := by
  rw [eq_ofSections_iff f L ha s hs]
  have key (e : (quotientLine (QuasicoherentSheaf.free S I) a).obj ≅ L.obj) (i : I) :
      (quotientOfMap (QuasicoherentSheaf.free S I) ha ≫ e.hom).app ⊤
        (f.pullbackSections _ ⊤ ((SheafOfModules.freeSection i).eval (.op ⊤))) =
      e.hom.app ⊤ (a.pullbackSectionsLE (twistingSheaf S _ 1).obj ⊤ ⊤ a.preimage_top.ge
        (tautologicalSection S (QuasicoherentSheaf.free S I).obj ⊤
          ((SheafOfModules.freeSection i).eval (.op ⊤)))) := by
    have h := quotientOfMap_app_pullbackSectionsLE (QuasicoherentSheaf.free S I) ha ⊤
      (V := ⊤) f.preimage_top.ge ((SheafOfModules.freeSection i).eval (.op ⊤))
    exact congrArg (e.hom.app ⊤) (((congrArg ((quotientOfMap _ ha).app ⊤)
      (f.pullbackSectionsLE_top _ _)).symm.trans h).trans
        (congrArg (a.pullbackSectionsLE _ ⊤ ⊤ a.preimage_top.ge)
          (tautologicalSection_def S _ ⊤ _).symm))
  constructor
  · rintro ⟨e, h⟩
    refine ⟨_, a.isSectionLift_of_iso e, fun i ↦ ?_⟩
    exact (key e i).symm.trans ((congrArg (fun φ : (Scheme.Modules.pullback f).obj
      (QuasicoherentSheaf.free S I).obj ⟶ L.obj ↦ φ.app ⊤ (f.pullbackSections _ ⊤
        ((SheafOfModules.freeSection i).eval (.op ⊤)))) h).trans
          (pullbackCompιIso_inv_sectionQuotient_app_pullbackSections f L s i))
  · rintro ⟨Φ, hΦ, h⟩
    obtain ⟨e, he⟩ := Scheme.Hom.isSectionLift_iff.1 hΦ
    -- `(QuasicoherentSheaf.free S I).obj` is by definition the free module `SheafOfModules.free I`.
    refine ⟨e, Scheme.Modules.pullback_free_hom_ext fun i ↦ ?_⟩
    exact (key e i).trans (((he _).symm.trans (h i)).trans
      (pullbackCompιIso_inv_sectionQuotient_app_pullbackSections f L s i).symm)

variable (S I) in
/-- **The standard opens of the homogeneous coordinates cover projective space.** The standard
opens `D₊(eᵢ)` of the basis sections `eᵢ` of `𝒪_S^I` cover `P(𝒪_S^I)`. -/
theorem iSup_basicOpen_freeSection_eq_top :
    ⨆ i : I, basicOpen S (QuasicoherentSheaf.free S I).obj ⊤
      ((SheafOfModules.freeSection i).eval (.op ⊤)) = ⊤ := by
  have := Fintype.ofFinite I
  let E : S.Modules := (QuasicoherentSheaf.free S I).obj
  refine top_le_iff.1 ((iSup_basicOpen_eq_top S E).ge.trans (iSup₂_le fun U e ↦ ?_))
  let x (k : I) : Γ(E, U.toOpens) := (SheafOfModules.freeSection k).eval (.op U.toOpens)
  -- `e` is a combination of the restrictions `x k` of the basis sections.
  have he : e ∈ Submodule.span Γ(S, U.toOpens) (Set.range x) := by
    obtain ⟨a, ha⟩ := TauCeti.SheafOfModules.exists_eq_sum_smul_freeSection
      (R := S.ringCatSheaf) (I := I) (Y := .op U.toOpens) e
    rw [ha]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine (basicOpen_le_iSup_of_mem_span S E x he).trans (iSup_mono fun k ↦ ?_)
  -- `x k` is the restriction of the global basis section `y`.
  let y : Γ(E, ⊤) := (SheafOfModules.freeSection k).eval (.op ⊤)
  -- The restriction maps of `E` are those of the underlying presheaf of modules.
  have hx : x k = E.presheaf.map (homOfLE le_top : U.toOpens ⟶ ⊤).op y :=
    ((SheafOfModules.freeSection k).property (homOfLE le_top : U.toOpens ⟶ ⊤).op).symm
  rw [hx, basicOpen_res]
  exact inf_le_right

/-- **Every point of projective space is given by sections.** Every point `a` of `P(𝒪_S^I)`
over `f` is `ofSections f L s hs` for some line bundle `L` on `T` and global sections `s` of `L`
without common zero. -/
theorem exists_eq_ofSections {a : T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj}
    (ha : a ≫ projection S _ = f) :
    ∃ (L : InvertibleSheaf T) (s : I → Γ(L.obj, ⊤))
      (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤), a = ofSections f L s hs := by
  -- The underlying module of `quotientLine _ a` is by definition the pullback `a^* 𝒪(1)`.
  have hΦ : a.IsSectionLift (twistingSheaf S (QuasicoherentSheaf.free S I).obj 1).obj
      (quotientLine (QuasicoherentSheaf.free S I) a).obj _ := a.isSectionLift_of_iso (Iso.refl _)
  -- The preimages of the standard opens of the basis sections cover `T`.
  have h := congrArg (a ⁻¹ᵁ ·) (iSup_basicOpen_freeSection_eq_top S I)
  rw [Scheme.Hom.preimage_iSup, Scheme.Hom.preimage_top] at h
  exact ⟨_, _, (iSup_congr fun i ↦ (hΦ.nonvanishingLocus_apply _).trans
    (congrArg (a ⁻¹ᵁ ·) (basicOpen_def S _ ⊤ _).symm)).trans h,
    (eq_ofSections_iff_exists_isSectionLift f _ ha _ _).2 ⟨_, hΦ, fun _ ↦ rfl⟩⟩

/-- Sections `s` of `L` and `s'` of `L'` give the same point of `P(𝒪_S^I)` exactly when some
isomorphism `L ≅ L'` sends each `s i` to `s' i`. -/
theorem ofSections_eq_ofSections_iff {L' : InvertibleSheaf T} (s : I → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (s' : I → Γ(L'.obj, ⊤))
    (hs' : ⨆ i, L'.obj.nonvanishingLocus (s' i) = ⊤) :
    ofSections f L s hs = ofSections f L' s' hs' ↔
      ∃ e : L.obj ≅ L'.obj, ∀ i, e.hom.app ⊤ (s i) = s' i := by
  obtain ⟨Φ, hΦ, h⟩ :=
    (eq_ofSections_iff_exists_isSectionLift f L (ofSections_projection f L s hs) s hs).1 rfl
  refine (eq_ofSections_iff_exists_isSectionLift f L' (ofSections_projection f L s hs) s' hs').trans
    ⟨fun ⟨Ψ, hΨ, h'⟩ ↦ ?_, fun ⟨e, he⟩ ↦
      ⟨_, hΦ.comp_iso e, fun i ↦ (congrArg (e.hom.app ⊤) (h i)).trans (he i)⟩⟩
  obtain ⟨e, he⟩ := hΦ.exists_iso hΨ
  exact ⟨e, fun i ↦ (congrArg (e.hom.app ⊤) (h i)).symm.trans ((he _).trans (h' i))⟩

/-- The preimage under the point given by the sections `s` of the standard open of the `i`-th basis
section of `𝒪_S^I` is the locus where `s i` does not vanish. -/
@[simp]
theorem ofSections_preimage_basicOpen (s : I → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (i : I) :
    ofSections f L s hs ⁻¹ᵁ basicOpen S (QuasicoherentSheaf.free S I).obj ⊤
        ((SheafOfModules.freeSection i).eval (.op ⊤)) = L.obj.nonvanishingLocus (s i) := by
  obtain ⟨Φ, hΦ, h⟩ :=
    (eq_ofSections_iff_exists_isSectionLift f L (ofSections_projection f L s hs) s hs).1 rfl
  exact (congrArg (ofSections f L s hs ⁻¹ᵁ ·) (basicOpen_def S _ ⊤ _)).trans
    ((hΦ.nonvanishingLocus_apply _).symm.trans (congrArg L.obj.nonvanishingLocus (h i)))

/-- Precomposing the point given by the sections `s` of `L` with `g` gives the point given by the
pullbacks `g^* s` of the sections. -/
@[reassoc]
theorem comp_ofSections {T' : Scheme.{u}} (g : T' ⟶ T) (s : I → Γ(L.obj, ⊤))
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    g ≫ ofSections f L s hs =
      ofSections (g ≫ f) ((InvertibleSheaf.pullback g).obj L)
        (fun i ↦ g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge (s i))
        (InvertibleSheaf.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top L s hs g) := by
  obtain ⟨Φ, hΦ, h⟩ :=
    (eq_ofSections_iff_exists_isSectionLift f L (ofSections_projection f L s hs) s hs).1 rfl
  -- The underlying module of `(InvertibleSheaf.pullback g).obj L` is by definition `g^* L`, so
  -- pullback of sections along `g` is a lift of `g` to it, with the identity as isomorphism.
  exact (eq_ofSections_iff_exists_isSectionLift (g ≫ f) _
    (by rw [Category.assoc, ofSections_projection]) _ _).2
      ⟨_, hΦ.comp (g.isSectionLift_of_iso (Iso.refl _)), fun i ↦
        congrArg (g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge) (h i)⟩

/-- **The point of projective space with homogeneous coordinates `v`.** For functions
`v : I → Γ(T, ⊤)` with no common zero, the point of `P(𝒪_S^I)` over `f` given by `v` as sections
of the trivial line bundle. -/
def ofCoords (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj :=
  ofSections f (𝟙_ (InvertibleSheaf T)) v
    (InvertibleSheaf.iSup_nonvanishingLocus_tensorUnit_eq_top hv)

/-- The point with homogeneous coordinates `v` is the point given by `v` as sections of the
trivial line bundle. -/
theorem ofCoords_def (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    ofCoords f v hv = ofSections f (𝟙_ (InvertibleSheaf T)) v
      (InvertibleSheaf.iSup_nonvanishingLocus_tensorUnit_eq_top hv) :=
  (rfl)

/-- The point with homogeneous coordinates `v` lies over `f`. -/
@[reassoc (attr := simp)]
theorem ofCoords_projection (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    ofCoords f v hv ≫ projection S _ = f :=
  ofSections_projection f (𝟙_ (InvertibleSheaf T)) v _

/-- **The point with homogeneous coordinates `v` is characterized by them.** A point `a` of
`P(𝒪_S^I)` over `f` is `ofCoords f v hv` exactly when `v` is a vector of homogeneous coordinates of
`a` for the homogeneous coordinate sections of `𝒪(1)`, the tautological sections of the basis
sections of `𝒪_S^I`. -/
theorem eq_ofCoords_iff {a : T ⟶ projectiveBundle S (QuasicoherentSheaf.free S I).obj}
    (ha : a ≫ projection S _ = f) (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    a = ofCoords f v hv ↔
      a.IsHomogeneousCoordinates (twistingSheaf S _ 1).obj
        (fun i ↦ tautologicalSection S (QuasicoherentSheaf.free S I).obj ⊤
          ((SheafOfModules.freeSection i).eval (.op ⊤))) v :=
  -- The underlying module of the unit line bundle `𝟙_ (InvertibleSheaf T)` is by definition the
  -- unit `𝟙_ T.Modules`, whose global sections are the functions `Γ(T, ⊤)`.
  (eq_ofSections_iff_exists_isSectionLift f (𝟙_ (InvertibleSheaf T)) ha v
    (InvertibleSheaf.iSup_nonvanishingLocus_tensorUnit_eq_top hv)).trans
      Scheme.Hom.isHomogeneousCoordinates_iff.symm

/-- **Homogeneous coordinates are unique up to a unit.** The vectors `v` and `w` of functions
without common zero are homogeneous coordinates of the same point of `P(𝒪_S^I)` over `f` exactly
when they differ by a unit of `Γ(T, ⊤)`. -/
theorem ofCoords_eq_ofCoords_iff (v w : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤)
    (hw : ⨆ i, T.basicOpen (w i) = ⊤) :
    ofCoords f v hv = ofCoords f w hw ↔ ∃ u : Γ(T, ⊤)ˣ, w = u • v :=
  have h := (eq_ofCoords_iff f (ofCoords_projection f v hv) v hv).1 rfl
  ((eq_ofCoords_iff f (ofCoords_projection f v hv) w hw).trans
    h.isHomogeneousCoordinates_iff_exists_units_eq_mul).trans
      -- `(u • v) i` is by definition the product `u * v i`.
      (exists_congr fun _ ↦ funext_iff.symm)

/-- The preimage under the point with homogeneous coordinates `v` of the standard open of the `i`-th
basis section of `𝒪_S^I` is the locus where `v i` is invertible. -/
@[simp]
theorem ofCoords_preimage_basicOpen (v : I → Γ(T, ⊤)) (hv : ⨆ i, T.basicOpen (v i) = ⊤) (i : I) :
    ofCoords f v hv ⁻¹ᵁ basicOpen S (QuasicoherentSheaf.free S I).obj ⊤
        ((SheafOfModules.freeSection i).eval (.op ⊤)) = T.basicOpen (v i) :=
  (congrArg (ofCoords f v hv ⁻¹ᵁ ·) (basicOpen_def S _ ⊤ _)).trans
    (((eq_ofCoords_iff f (ofCoords_projection f v hv) v hv).1 rfl).preimage_nonvanishingLocus i)

/-- Precomposing the point with homogeneous coordinates `v` with `g` gives the point with
homogeneous coordinates the pulled-back functions `g^♯ v`. -/
@[reassoc]
theorem comp_ofCoords {T' : Scheme.{u}} (g : T' ⟶ T) (v : I → Γ(T, ⊤))
    (hv : ⨆ i, T.basicOpen (v i) = ⊤) :
    g ≫ ofCoords f v hv = ofCoords (g ≫ f) (fun i ↦ g.appTop (v i))
      (by simpa only [Scheme.Hom.preimage_basicOpen_top] using g.iSup_preimage_eq_top hv) :=
  (eq_ofCoords_iff (g ≫ f) (by rw [Category.assoc, ofCoords_projection]) _ _).2
    (((eq_ofCoords_iff f (ofCoords_projection f v hv) v hv).1 rfl).comp g)

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
