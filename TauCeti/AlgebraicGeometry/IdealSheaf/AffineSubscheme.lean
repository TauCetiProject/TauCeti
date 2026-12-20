/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Closed subschemes of affine schemes

The closed subscheme of a spectrum associated to an ideal is the spectrum of its quotient.
Contracting an ideal along a ring map induces a dominant map on these closed subschemes.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- Identify the subscheme defined by an ideal on a spectrum with the spectrum of its quotient. -/
noncomputable def ofIdealSpecSubschemeIso {A : CommRingCat.{u}} (I : Ideal A) :
    (IdealSheafData.ofIdealSpec I).subscheme ≅ Spec (.of (A ⧸ I)) :=
  let q : Spec (.of (A ⧸ I)) ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hker : q.ker = IdealSheafData.ofIdealSpec I := by
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  have h : q.ker = (ofIdealSpec I).subschemeι.ker := by rw [ker_subschemeι, hker]
  have := IsClosedImmersion.isIso_lift _ _ h
  asIso (IsClosedImmersion.lift q (ofIdealSpec I).subschemeι h.le)

@[reassoc (attr := simp)]
lemma ofIdealSpecSubschemeIso_hom_specMap {A : CommRingCat.{u}} (I : Ideal A) :
    (ofIdealSpecSubschemeIso I).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      (ofIdealSpec I).subschemeι :=
  IsClosedImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
lemma ofIdealSpecSubschemeIso_inv_subschemeι {A : CommRingCat.{u}} (I : Ideal A) :
    (ofIdealSpecSubschemeIso I).inv ≫ (ofIdealSpec I).subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  rw [Iso.inv_comp_eq, ofIdealSpecSubschemeIso_hom_specMap]

lemma isDominant_subschemeMap_of_comap_eq {A B : CommRingCat.{u}} {f : A ⟶ B}
    {I : Ideal A} {J : Ideal B} (hIJ : J.comap f.hom = I)
    (hle : IdealSheafData.ofIdealSpec I ≤ (IdealSheafData.ofIdealSpec J).map (Spec.map f)) :
    IsDominant (IdealSheafData.subschemeMap (IdealSheafData.ofIdealSpec J)
      (IdealSheafData.ofIdealSpec I) (Spec.map f) hle) := by
  let g := Ideal.quotientMap J f.hom hIJ.ge
  have hginj : Function.Injective g := Ideal.quotientMap_injective' hIJ.le
  let φ := IdealSheafData.subschemeMap
    (IdealSheafData.ofIdealSpec J) (IdealSheafData.ofIdealSpec I) (Spec.map f) hle
  have hcomm : (ofIdealSpecSubschemeIso J).inv ≫ φ ≫ (ofIdealSpecSubschemeIso I).hom =
      Spec.map (CommRingCat.ofHom g) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))]
    rw [Category.assoc, Category.assoc, ofIdealSpecSubschemeIso_hom_specMap,
      IdealSheafData.subschemeMap_subschemeι, ← Category.assoc,
      ofIdealSpecSubschemeIso_inv_subschemeι, ← Spec.map_comp, ← Spec.map_comp]; congr 1
  have hd : IsDominant ((ofIdealSpecSubschemeIso J).inv ≫ φ ≫ (ofIdealSpecSubschemeIso I).hom) := by
    rw [hcomm]
    exact ⟨RingHom.denseRange_comap_of_injective g hginj⟩
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsDominant),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsDominant)] at hd
  exact hd

lemma isIntegral_ofIdealSpec_subscheme {A : CommRingCat.{u}} (I : Ideal A) [I.IsPrime] :
    IsIntegral (IdealSheafData.ofIdealSpec I).subscheme :=
  IsIntegral.of_isIso (ofIdealSpecSubschemeIso I).inv

lemma nonempty_subscheme_iff_ne_top {X : Scheme.{u}} (I : X.IdealSheafData) :
    Nonempty I.subscheme ↔ I ≠ ⊤ := by
  rw [← not_isEmpty_iff, ← I.subschemeι.ker_eq_top_iff_isEmpty, I.ker_subschemeι]

end AlgebraicGeometry.Scheme.IdealSheafData
