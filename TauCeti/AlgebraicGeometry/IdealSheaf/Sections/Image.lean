/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr

/-!
# Pushforward of sections from the schematic image

For a closed immersion, sections of a module restricted to its schematic image agree with
sections on the source of the immersion. The identification is compatible with restriction,
including at the identity test morphism (`closedFamilySectionIso`).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X P S : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i] (p : P ⟶ S)
  {M : P.Modules} {N : X.Modules} (e : (pullback i).obj M ≅ N)

/-- Sections on the closed subscheme defined by the kernel of a closed immersion, identified
with sections on the original scheme by the isomorphism to its schematic image. -/
def imageSectionIso :
    (pushforward (i.imageι ≫ p)).obj ((pullback i.imageι).obj M) ≅
      (pushforward p).obj ((pushforward i).obj N) :=
  ((pushforwardComp i.imageι p).app _).symm ≪≫
    (pushforward p).mapIso (
      (pushforward i.imageι).mapIso
        (asIso ((pullbackPushforwardAdjunction i.toImage).unit.app ((pullback i.imageι).obj M))) ≪≫
        (pushforwardComp i.toImage i.imageι).app _ ≪≫
        (pushforwardCongr i.toImage_imageι).app _ ≪≫
        (pushforward i).mapIso (((pullbackComp i.toImage i.imageι).app M) ≪≫
          (pullbackCongr i.toImage_imageι).app M ≪≫ e))

/-- The section comparison uses the pushforward composition isomorphisms and the unit of the
isomorphism to the schematic image. -/
theorem imageSectionIso_def : i.imageSectionIso p e =
    ((pushforwardComp i.imageι p).app _).symm ≪≫
      (pushforward p).mapIso (
        (pushforward i.imageι).mapIso
          (asIso ((pullbackPushforwardAdjunction i.toImage).unit.app
            ((pullback i.imageι).obj M))) ≪≫
          (pushforwardComp i.toImage i.imageι).app _ ≪≫
          (pushforwardCongr i.toImage_imageι).app _ ≪≫
          (pushforward i).mapIso (((pullbackComp i.toImage i.imageι).app M) ≪≫
            (pullbackCongr i.toImage_imageι).app M ≪≫ e)) := (rfl)

/-- Restricting to the schematic image and then identifying sections gives the original
restriction along the closed immersion. -/
@[reassoc (attr := simp)]
theorem map_unit_comp_imageSectionIso_hom :
    (pushforward p).map ((pullbackPushforwardAdjunction i.imageι).unit.app M) ≫
        (pushforwardComp i.imageι p).hom.app _ ≫ (i.imageSectionIso p e).hom =
      (pushforward p).map ((pullbackPushforwardAdjunction i).unit.app M ≫
        (pushforward i).map e.hom) := by
  simp only [imageSectionIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, asIso_hom, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  congr 1
  have hi := unit_comp_pushforward_map_pullbackCongr_hom_app_assoc i.toImage_imageι e.hom
    ((pushforwardCongr i.toImage_imageι).hom.app N)
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at hi
  let a := (pullbackComp i.toImage i.imageι).hom.app M
  let b := (pullbackCongr i.toImage_imageι).hom.app M
  let q := (pushforwardCongr i.toImage_imageι).hom
  let F := pushforward (i.toImage ≫ i.imageι)
  have hn : q.app _ ≫ (pushforward i).map a ≫ (pushforward i).map b ≫ (pushforward i).map e.hom =
      F.map a ≫ F.map b ≫ F.map e.hom ≫ q.app N := by
    simpa only [Functor.map_comp, Category.assoc] using (q.naturality (a ≫ b ≫ e.hom)).symm
  dsimp only [a, b, q, F, Functor.comp_obj] at hn
  simp only [Functor.map_comp]
  rw [← unit_comp_pushforward_map_pullbackComp_inv_app_assoc i.toImage i.imageι M, hn,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, hi]

/-- Identify the sections of the restriction at the identity test map with the sections on
the original scheme of the closed immersion. -/
def closedFamilySectionIso (M : P.Modules) {N : X.Modules}
    (e : (pullback i).obj M ≅ N) :
    (pushforward (i.ker.subschemeι ≫ p)).obj
      ((pullback i.ker.subschemeι).obj ((pullback (𝟙 P)).obj M)) ≅
    (pushforward p).obj ((pushforward i).obj N) :=
  (pushforward (i.imageι ≫ p)).mapIso ((pullback i.imageι).mapIso ((pullbackId P).app M)) ≪≫
    i.imageSectionIso p e

/-- The comparison first cancels the identity pullback, then identifies the schematic image. -/
theorem closedFamilySectionIso_def (M : P.Modules) {N : X.Modules}
    (e : (pullback i).obj M ≅ N) : i.closedFamilySectionIso p M e =
    (pushforward (i.imageι ≫ p)).mapIso ((pullback i.imageι).mapIso ((pullbackId P).app M)) ≪≫
      i.imageSectionIso p e := (rfl)

/-- The comparison of sections intertwines the two restriction maps. -/
@[reassoc (attr := simp)]
theorem closedFamilySectionRestriction_comp_closedFamilySectionIso_hom
    (M : P.Modules) {N : X.Modules} (e : (pullback i).obj M ≅ N) :
    i.ker.closedFamilySectionRestriction (IsPullback.of_id_fst (f := p)).toCommSq M ≫
      (i.closedFamilySectionIso p M e).hom =
    (pullbackId S).hom.app ((pushforward p).obj M) ≫
      (pushforward p).map ((pullbackPushforwardAdjunction i).unit.app M ≫
        (pushforward i).map e.hom) := by
  let j := i.imageι
  let a := (pullbackId P).hom.app M
  let η := (pullbackPushforwardAdjunction j).unit
  let B := (pushforwardBaseChange (IsPullback.of_id_fst (f := p)).toCommSq).app M
  have h := (pushforwardComp j p).hom.naturality ((pullback j).map a)
  simp only [Functor.comp_map] at h
  have hu : η.app ((pullback (𝟙 P)).obj M) ≫ (pushforward j).map ((pullback j).map a) =
      a ≫ η.app M := (pullbackPushforwardAdjunction j).unit_naturality a
  calc
    _ = B ≫ (pushforward p).map (η.app _) ≫ (pushforwardComp j p).hom.app _ ≫
        (pushforward (j ≫ p)).map ((pullback j).map a) ≫ (i.imageSectionIso p e).hom := by
      simp only [Scheme.IdealSheafData.closedFamilySectionRestriction_def, closedFamilySectionIso,
        Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc, B, η, a, j]
    _ = B ≫ (pushforward p).map (a ≫ η.app M) ≫ (pushforwardComp j p).hom.app _ ≫
        (i.imageSectionIso p e).hom := by
      rw [← reassoc_of% h, ← Functor.map_comp_assoc, hu]
    _ = (pullbackId S).hom.app ((pushforward p).obj M) ≫
        (pushforward p).map (η.app M) ≫ (pushforwardComp j p).hom.app _ ≫
          (i.imageSectionIso p e).hom := by
      simp only [Functor.map_comp, Category.assoc, B, a,
        pushforwardBaseChange_id_app_comp_pushforward_map_pullbackId_hom_app_assoc]
    _ = _ := congrArg ((pullbackId S).hom.app ((pushforward p).obj M) ≫ ·)
      (i.map_unit_comp_imageSectionIso_hom p e)

end AlgebraicGeometry.Scheme.Hom
