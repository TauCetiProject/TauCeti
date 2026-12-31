/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Schematic images of closed subschemes and restriction to opens

This file collects facts about closed subschemes under schematic image and under restriction
to an open subscheme, used to extend the centre of a blowup.

A universally closed subscheme over the base stays closed after composition with a
preimmersion into an ambient scheme separated over the base. Such a closed composite identifies
the subscheme with its schematic image, whose support lies in the range of the ambient map, and
preserves finiteness, flatness, and rank over the base.

When the image of an open immersion contains the entire support of a closed subscheme,
restriction gives an isomorphic closed subscheme, extending it back recovers the original ideal
sheaf, and restriction preserves finiteness and the rank of a finite flat closed subscheme.

Taking the schematic closure of a closed subscheme that is quasi-compact over the target preserves
avoidance of an open subset (`Scheme.IdealSheafData.disjoint_support_map_iff`). Combined with the
fact that the closure across a quasi-compact open immersion restricts back to the original
closed subscheme (`Scheme.IdealSheafData.comap_map_of_flat_of_mono`, proved in
`TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange` along any flat monomorphism
whose composite with the subscheme inclusion is quasi-compact), this allows one to extend the
centre of a blowup without introducing a centre on an open subset that must remain unchanged.

## References

* The Stacks Project, Section 29.6, *Scheme theoretic image* (tag 01R5).
* The Stacks Project, Section 38.33, *Nagata compactification* (tag 0F41).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

section Image

variable (I : X.IdealSheafData) (j : X ⟶ Y)

/-- A universally closed subscheme over the base remains closed after composition with a
preimmersion into an ambient scheme separated over the base. -/
lemma isClosedImmersion_subschemeι_comp_of_universallyClosed {S : Scheme.{u}}
    [IsPreimmersion j] (g : Y ⟶ S) [IsSeparated g]
    [UniversallyClosed (I.subschemeι ≫ j ≫ g)] : IsClosedImmersion (I.subschemeι ≫ j) := by
  have : UniversallyClosed ((I.subschemeι ≫ j) ≫ g) := by
    rw [Category.assoc]
    infer_instance
  have := UniversallyClosed.of_comp_of_isSeparated (I.subschemeι ≫ j) g
  exact .of_isPreimmersion _ (Scheme.Hom.isClosedMap _).isClosed_range

/-- The support of a closed schematic image is contained in the range of the ambient map. -/
lemma support_map_subset_range_of_isClosedImmersion_comp
    [IsClosedImmersion (I.subschemeι ≫ j)] :
    ((I.map j).support : Set Y) ⊆ Set.range j := by
  rw [map, Scheme.Hom.support_ker,
    (Scheme.Hom.isClosedMap (I.subschemeι ≫ j)).isClosed_range.closure_eq]
  rintro _ ⟨z, rfl⟩
  exact ⟨I.subschemeι z, rfl⟩

/-- A closed schematic image of a finite subscheme over the base is finite over the base. -/
lemma isFinite_map_subschemeι_comp_of_isClosedImmersion_comp {S : Scheme.{u}}
    (g : Y ⟶ S) [IsClosedImmersion (I.subschemeι ≫ j)] [IsFinite (I.subschemeι ≫ j ≫ g)] :
    IsFinite ((I.map j).subschemeι ≫ g) := by
  have : IsFinite ((I.subschemeι ≫ j) ≫ g) := by
    rw [Category.assoc]
    infer_instance
  rw [map]
  exact (I.subschemeι ≫ j).isFinite_ker_subschemeι_comp g

/-- A closed schematic image of a flat subscheme over the base is flat over the base. -/
lemma flat_map_subschemeι_comp_of_isClosedImmersion_comp {S : Scheme.{u}}
    (g : Y ⟶ S) [IsClosedImmersion (I.subschemeι ≫ j)] [Flat (I.subschemeι ≫ j ≫ g)] :
    Flat ((I.map j).subschemeι ≫ g) := by
  have : Flat ((I.subschemeι ≫ j) ≫ g) := by
    rw [Category.assoc]
    infer_instance
  rw [map]
  exact (I.subschemeι ≫ j).flat_ker_subschemeι_comp g

/-- The closed schematic image of a finite flat subscheme has the same rank over the base. -/
lemma finrank_map_subschemeι_comp_of_isClosedImmersion_comp {S : Scheme.{u}}
    (g : Y ⟶ S) [IsClosedImmersion (I.subschemeι ≫ j)] [Flat (I.subschemeι ≫ j ≫ g)]
    [IsFinite (I.subschemeι ≫ j ≫ g)] :
    ((I.map j).subschemeι ≫ g).finrank = (I.subschemeι ≫ j ≫ g).finrank := by
  have : Flat ((I.subschemeι ≫ j) ≫ g) := by
    rw [Category.assoc]
    infer_instance
  have : IsFinite ((I.subschemeι ≫ j) ≫ g) := by
    rw [Category.assoc]
    infer_instance
  rw [map, (I.subschemeι ≫ j).finrank_ker_subschemeι_comp g, Category.assoc]

end Image

section Restriction

variable (J : Y.IdealSheafData) (j : X ⟶ Y) [IsOpenImmersion j]

/-- Restriction to an open containing the support gives an isomorphic closed subscheme. -/
lemma isIso_pullback_snd_of_support_subset_range (h : (J.support : Set Y) ⊆ Set.range j) :
    IsIso (pullback.snd j J.subschemeι) := by
  rw [← (IsOpenImmersion.isPullback_lift_id J.subschemeι j
    (J.range_subschemeι.symm ▸ h)).isoPullback_inv_snd, Category.comp_id]
  infer_instance

/-- The closed subscheme restricted to an open that contains its support is canonically
isomorphic to the original subscheme. -/
noncomputable def comapSubschemeIso (h : (J.support : Set Y) ⊆ Set.range j) :
    (J.comap j).subscheme ≅ J.subscheme :=
  have := J.isIso_pullback_snd_of_support_subset_range j h
  J.comapIso j ≪≫ asIso (pullback.snd j J.subschemeι)

/-- The restriction isomorphism commutes with the two maps into the ambient scheme. -/
@[reassoc]
lemma comapSubschemeIso_hom_subschemeι (h : (J.support : Set Y) ⊆ Set.range j) :
    (J.comapSubschemeIso j h).hom ≫ J.subschemeι = (J.comap j).subschemeι ≫ j := by
  simp only [comapSubschemeIso, Iso.trans_hom, asIso_hom, Category.assoc, ← pullback.condition,
    comapIso_hom_fst_assoc]

/-- The map from the inverse image of a closed subscheme along an open immersion is an
isomorphism when the open immersion contains its support. -/
lemma isIso_subschemeMap_of_comap_eq {I : X.IdealSheafData} (hcomap : J.comap j = I)
    (h : (J.support : Set Y) ⊆ Set.range j) :
    IsIso (subschemeMap I J j (le_map_iff_comap_le.mpr hcomap.le)) := by
  subst I
  rw [← comapIso_hom_snd J j]
  have := J.isIso_pullback_snd_of_support_subset_range j h
  infer_instance

/-- Restricting to an open containing the support and then extending recovers the original
ideal sheaf. -/
lemma map_comap_of_support_subset_range (h : (J.support : Set Y) ⊆ Set.range j) :
    (J.comap j).map j = J := by
  rw [map, ← J.comapSubschemeIso_hom_subschemeι j h, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]

/-- A finite closed subscheme stays finite over the base after restriction to an open
containing its support. -/
lemma isFinite_comap_subschemeι_comp_of_support_subset_range {S : Scheme.{u}}
    (h : (J.support : Set Y) ⊆ Set.range j) (g : Y ⟶ S)
    [IsFinite (J.subschemeι ≫ g)] : IsFinite ((J.comap j).subschemeι ≫ j ≫ g) := by
  rw [← J.comapSubschemeIso_hom_subschemeι_assoc j h g]
  infer_instance

/-- Restriction to an open containing the support preserves the rank of a finite flat
closed subscheme. -/
lemma finrank_comap_subschemeι_comp_of_support_subset_range {S : Scheme.{u}}
    (g : Y ⟶ S) [IsFinite (J.subschemeι ≫ g)] [Flat (J.subschemeι ≫ g)]
    (h : (J.support : Set Y) ⊆ Set.range j) :
    ((J.comap j).subschemeι ≫ j ≫ g).finrank = (J.subschemeι ≫ g).finrank := by
  rw [← J.comapSubschemeIso_hom_subschemeι_assoc j h g, Scheme.Hom.finrank_comp_left_of_isIso]

end Restriction

/-- A schematic image avoids an open subset precisely when the original closed subscheme
avoids its inverse image. The morphism need not be an immersion, and only its restriction to the
closed subscheme has to be quasi-compact. -/
theorem disjoint_support_map_iff (I : X.IdealSheafData) (f : X ⟶ Y)
    [QuasiCompact (I.subschemeι ≫ f)] (U : Y.Opens) :
    Disjoint (U : Set Y) ((I.map f).support : Set Y) ↔
      Disjoint (f ⁻¹' (U : Set Y)) (I.support : Set X) := by
  rw [map, Scheme.Hom.support_ker, range_subschemeι_comp]
  constructor
  · intro h
    exact Set.disjoint_image_right.mp (h.mono_right subset_closure)
  · intro h
    exact (Set.disjoint_image_right.mpr h).closure_right U.isOpen

end AlgebraicGeometry.Scheme.IdealSheafData
