/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Rational maps at the generic point

General facts about Mathlib's partial and rational maps from an irreducible scheme `X`, read at
the generic point of `X`: the domain of a partial map is nonempty and contains the generic point,
the morphism `Spec K(X) ⟶ Y` of a rational map commutes with postcomposition by a morphism, and
for an `S`-rational map it is a morphism over `S`. The rational map of a morphism is defined
everywhere. A partial map from a preirreducible scheme that meets an open `W` of the target
corestricts to a partial map into `W`, defined on the inverse image of `W`.

For a reduced source and a separated target, a partial map representing a rational map agrees on
its domain with the canonical representative `RationalMap.toPartialMap` on the domain of
definition, and a rational map defined everywhere is the rational map of a morphism
`RationalMap.toHom`.

## Main definitions

* `AlgebraicGeometry.Scheme.RationalMap.toHom`: a rational map from a reduced scheme to a separated
  scheme that is defined everywhere, as a morphism.
* `AlgebraicGeometry.Scheme.PartialMap.restrictPreimage`: the corestriction of a partial map from a
  preirreducible scheme to an open of the target that it meets, defined on the inverse image of
  that open.

## Main results

* `AlgebraicGeometry.Scheme.PartialMap.nonempty_domain` and
  `AlgebraicGeometry.Scheme.PartialMap.genericPoint_mem_domain`: the domain of a partial map from
  a nonempty scheme is nonempty, and from an irreducible scheme it contains the generic point.
* `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_compHom`: postcomposing a rational map
  with a morphism postcomposes its morphism `Spec K(X) ⟶ Y`.
* `AlgebraicGeometry.Scheme.RationalMap.fromFunctionField_comp_over`: the morphism
  `Spec K(X) ⟶ Y` of an `S`-rational map is over `S`.
* `AlgebraicGeometry.Scheme.Hom.isOver_toRationalMap`: the rational map of an `S`-morphism is an
  `S`-rational map.
* `AlgebraicGeometry.Scheme.Hom.domain_toRationalMap`: the rational map of a morphism is defined
  everywhere.
* `AlgebraicGeometry.Scheme.PartialMap.hom_eq_homOfLE_comp_toPartialMap` and
  `AlgebraicGeometry.Scheme.RationalMap.representative_hom_eq`: for a reduced source and a
  separated target, any partial map representing a rational map, in particular its
  representative, is the restriction of `toPartialMap` on the domain of definition.
* `AlgebraicGeometry.Scheme.PartialMap.restrictPreimage_hom_ι` and
  `AlgebraicGeometry.Scheme.PartialMap.restrictPreimage_toRationalMap_compHom`: followed by the
  inclusion of the open, the corestriction is the restriction of the partial map, and has the
  same rational map.
* `AlgebraicGeometry.Scheme.RationalMap.toRationalMap_toHom` and
  `AlgebraicGeometry.Scheme.Hom.toHom_toRationalMap`: `toHom` represents the rational map, and
  recovers a morphism from its rational map.
* `AlgebraicGeometry.Scheme.RationalMap.toHom_eq_iff`: `toHom` is the only morphism representing the
  rational map.
* `AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_iff`: for `X` reduced and `Y` separated, a
  rational map is defined everywhere exactly when it is the rational map of a morphism.
* `AlgebraicGeometry.Scheme.Hom.isDominant_toRationalMap_iff`: the rational map of a morphism is
  dominant exactly when the morphism is.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

/-- The domain of a partial map from a nonempty scheme is nonempty, since it is dense. -/
instance PartialMap.nonempty_domain [Nonempty X] (f : X.PartialMap Y) : Nonempty f.domain :=
  f.dense_domain.nonempty.to_subtype

/-- The domain of a partial map from an irreducible scheme contains the generic point, since it
is a dense open. -/
theorem PartialMap.genericPoint_mem_domain [IrreducibleSpace X] (f : X.PartialMap Y) :
    genericPoint X ∈ f.domain :=
  TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem f.domain

/-- The morphism `Spec K(X) ⟶ Z` of a rational map followed by a morphism `g` is that of the
rational map followed by `g`. -/
theorem RationalMap.fromFunctionField_compHom [IrreducibleSpace X] (f : X ⤏ Y) (g : Y ⟶ Z) :
    (f.compHom g).fromFunctionField = f.fromFunctionField ≫ g := by
  obtain ⟨f, rfl⟩ := f.exists_rep
  rw [← compHom_toRationalMap, fromFunctionField_toRationalMap, fromFunctionField_toRationalMap]
  exact PartialMap.fromSpecStalkOfMem_compHom f g _ _

/-- For an `S`-rational map `f : X ⤏ Y` from an irreducible scheme, the morphism
`Spec K(X) ⟶ Y` of `f` is a morphism over `S`. -/
theorem RationalMap.fromFunctionField_comp_over [IrreducibleSpace X] {S : Scheme.{u}}
    (f : X ⤏ Y) (sX : X ⟶ S) (sY : Y ⟶ S) [f.IsOver sX sY] :
    f.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX := by
  rw [← fromFunctionField_compHom, RationalMap.isOver_iff.mp ‹_›,
    fromFunctionField_toRationalMap, PartialMap.fromFunctionField,
    PartialMap.fromSpecStalkOfMem_toPartialMap]

/-- The rational map of an `S`-morphism is an `S`-rational map. -/
instance Hom.isOver_toRationalMap {S : Scheme.{u}} [X.Over S] [Y.Over S] (g : X ⟶ Y)
    [g.IsOver S] : g.toRationalMap.IsOver (X ↘ S) (Y ↘ S) :=
  haveI := Hom.isOver_toPartialMap (comp_over g S)
  inferInstance

/-- The rational map of a morphism is defined everywhere. -/
@[simp]
theorem Hom.domain_toRationalMap (g : X ⟶ Y) : g.toRationalMap.domain = ⊤ :=
  top_le_iff.1 g.toPartialMap.le_domain_toRationalMap

/-- The domain of the representative `RationalMap.toPartialMap` is the domain of definition. -/
theorem RationalMap.toPartialMap_domain [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) :
    f.toPartialMap.domain = f.domain := (rfl)

/-- A partial map from a reduced scheme to a separated scheme is the restriction to its domain of
`toPartialMap` of its rational map. -/
theorem PartialMap.hom_eq_homOfLE_comp_toPartialMap [IsReduced X] [Y.IsSeparated]
    (P : X.PartialMap Y) {f : X ⤏ Y} (hP : P.toRationalMap = f)
    (h : P.domain ≤ f.toPartialMap.domain) :
    P.hom = X.homOfLE h ≫ f.toPartialMap.hom := by
  subst hP
  exact P.toPartialMap_toRationalMap_restrict.symm.trans (PartialMap.restrict_hom _ _ _ _)

/-- The domain of the representative of a rational map lies in its domain of definition. -/
theorem RationalMap.representative_domain_le_domain (f : X ⤏ Y) :
    f.representative.domain ≤ f.domain :=
  f.representative.le_domain_toRationalMap.trans_eq
    (congrArg RationalMap.domain f.toRationalMap_representative)

/-- The representative of a rational map from a reduced scheme to a separated scheme lies in the
domain of definition, where it is the restriction of `toPartialMap`. -/
theorem RationalMap.representative_hom_eq [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) :
    f.representative.hom = X.homOfLE (f.representative_domain_le_domain.trans_eq
      f.toPartialMap_domain.symm) ≫ f.toPartialMap.hom :=
  f.representative.hom_eq_homOfLE_comp_toPartialMap f.toRationalMap_representative _

/-! ### Corestriction to an open of the target -/

section RestrictPreimage

variable [PreirreducibleSpace X] (f : X.PartialMap Y) (W : Y.Opens)

/-- The corestriction of a partial map `f` from a preirreducible scheme to an open `W` of the
target that `f` meets, defined on the inverse image of `W`, which is nonempty and hence dense.
When `f.hom` is dominant, `Y` is nonempty and `hW : Dense (W : Set Y)`, the hypothesis is
Mathlib's `f.hom.denseRange.exists_mem_open W.isOpen hW.nonempty`. -/
noncomputable def PartialMap.restrictPreimage (hW : ∃ p, f.hom p ∈ W) : X.PartialMap W where
  domain := f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W)
  dense_domain := (f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W)).isOpen.dense <| by
    obtain ⟨p, hp⟩ := hW
    exact ⟨f.domain.ι p, f.domain.ι.apply_mem_image_iff.mpr hp⟩
  hom := (f.domain.ι.isoImage _).inv ≫ f.hom ∣_ W

/-- The corestriction of `f` to `W` is defined on the inverse image of `W` under `f`. -/
theorem PartialMap.restrictPreimage_domain (hW : ∃ p, f.hom p ∈ W) :
    (f.restrictPreimage W hW).domain = f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ W) := (rfl)

/-- A point of the domain of `f` lies in the domain of the corestriction of `f` to `W` exactly
when `f` sends it into `W`. -/
@[simp]
theorem PartialMap.mem_restrictPreimage_domain_iff (hW : ∃ p, f.hom p ∈ W)
    {q : f.domain.toScheme} : f.domain.ι q ∈ (f.restrictPreimage W hW).domain ↔ f.hom q ∈ W := by
  rw [restrictPreimage_domain]
  exact f.domain.ι.apply_mem_image_iff

/-- The domain of the corestriction of `f` to `W` lies in the domain of `f`. -/
theorem PartialMap.restrictPreimage_domain_le (hW : ∃ p, f.hom p ∈ W) :
    (f.restrictPreimage W hW).domain ≤ f.domain := by
  rw [restrictPreimage_domain]
  exact Scheme.Opens.ι_image_le _ _

/-- The corestriction of `f` to `W`, followed by the inclusion of `W`, is the restriction of
`f`. -/
@[reassoc (attr := simp)]
theorem PartialMap.restrictPreimage_hom_ι (hW : ∃ p, f.hom p ∈ W) :
    (f.restrictPreimage W hW).hom ≫ W.ι =
      X.homOfLE (f.restrictPreimage_domain_le W hW) ≫ f.hom := by
  simp only [restrictPreimage]
  rw [Category.assoc, morphismRestrict_ι, Scheme.Opens.isoImage_ι_inv_ι_assoc]

/-- The corestriction of `f` to `W`, followed by the inclusion of `W`, has the same rational map
as `f`. -/
@[simp]
theorem PartialMap.restrictPreimage_toRationalMap_compHom (hW : ∃ p, f.hom p ∈ W) :
    (f.restrictPreimage W hW).toRationalMap.compHom W.ι = f.toRationalMap := by
  rw [← RationalMap.compHom_toRationalMap, toRationalMap_eq_iff]
  refine ⟨(f.restrictPreimage W hW).domain, (f.restrictPreimage W hW).dense_domain, le_rfl,
    f.restrictPreimage_domain_le W hW, ?_⟩
  simp only [restrict_hom, compHom_hom, restrictPreimage_hom_ι, Scheme.homOfLE_homOfLE_assoc]

end RestrictPreimage

/-! ### Rational maps defined everywhere -/

/-- A rational map from a reduced scheme to a separated scheme which is defined everywhere, as a
morphism: its representative on its domain of definition `⊤`. -/
noncomputable def RationalMap.toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) : X ⟶ Y :=
  X.topIso.inv ≫ X.homOfLE (f.toPartialMap_domain.trans hf).ge ≫ f.toPartialMap.hom

/-- Unfolding lemma for `RationalMap.toHom`. -/
theorem RationalMap.toHom_def [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) (hf : f.domain = ⊤) :
    f.toHom hf =
      X.topIso.inv ≫ X.homOfLE (f.toPartialMap_domain.trans hf).ge ≫ f.toPartialMap.hom :=
  (rfl)

/-- On the spectrum of the stalk at a point, `RationalMap.toHom` is the representative of the
rational map on its domain of definition. -/
@[reassoc]
theorem RationalMap.fromSpecStalk_toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) (x : X) :
    X.fromSpecStalk x ≫ f.toHom hf = f.toPartialMap.fromSpecStalkOfMem
      ((f.toPartialMap_domain.trans hf).ge (Set.mem_univ x)) := by
  rw [toHom, PartialMap.fromSpecStalkOfMem, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (Opens.ι _)]
  simp

/-- At the generic point, `RationalMap.toHom` is the morphism `Spec K(X) ⟶ Y` of the rational
map. -/
@[reassoc]
theorem RationalMap.fromSpecStalk_genericPoint_toHom [IsIntegral X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) :
    X.fromSpecStalk (genericPoint X) ≫ f.toHom hf = f.fromFunctionField := by
  rw [fromSpecStalk_toHom]
  conv_rhs => rw [← f.toRationalMap_toPartialMap, fromFunctionField_toRationalMap]

/-- On the domain of the representative, `RationalMap.toHom` is the representative. -/
@[reassoc]
theorem RationalMap.representative_domain_ι_toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) : f.representative.domain.ι ≫ f.toHom hf = f.representative.hom := by
  rw [representative_hom_eq, toHom_def, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (Opens.ι _), homOfLE_ι, Category.assoc, homOfLE_ι, ← Scheme.topIso_hom]
  simp

/-- The morphism `RationalMap.toHom` represents the rational map. -/
@[simp]
theorem RationalMap.toRationalMap_toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y)
    (hf : f.domain = ⊤) : (f.toHom hf).toRationalMap = f := by
  conv_rhs => rw [← f.toRationalMap_representative]
  rw [Hom.toRationalMap, PartialMap.toRationalMap_eq_iff]
  refine ⟨f.representative.domain, f.representative.dense_domain, by simp, le_rfl, ?_⟩
  simp only [PartialMap.restrict_hom, Hom.toPartialMap_hom, ← representative_domain_ι_toHom f hf,
    homOfLE_rfl, Category.id_comp]
  exact X.homOfLE_ι_assoc le_top _

/-- `RationalMap.toHom` of the rational map of a morphism is the morphism. -/
@[simp]
theorem Hom.toHom_toRationalMap [IsReduced X] [Y.IsSeparated] (g : X ⟶ Y) :
    g.toRationalMap.toHom g.domain_toRationalMap = g := by
  have h := (PartialMap.equiv_toPartialMap_iff_of_isSeparated (terminal.from X) (terminal.from Y)
    (g := g) (terminal.hom_ext _ _)).1
    (PartialMap.toRationalMap_eq_iff.1 g.toRationalMap.toRationalMap_toPartialMap)
  rw [RationalMap.toHom_def, h, homOfLE_ι_assoc, ← Scheme.topIso_hom, Iso.inv_hom_id_assoc]

/-- `RationalMap.toHom f` is the only morphism whose rational map is `f`. -/
theorem RationalMap.toHom_eq_iff [IsReduced X] [Y.IsSeparated] {f : X ⤏ Y} (hf : f.domain = ⊤)
    {g : X ⟶ Y} : f.toHom hf = g ↔ g.toRationalMap = f := by
  refine ⟨fun h ↦ h ▸ f.toRationalMap_toHom hf, ?_⟩
  rintro rfl
  exact g.toHom_toRationalMap

/-- A rational map from a reduced scheme to a separated scheme is defined everywhere exactly
when it is the rational map of a morphism. -/
theorem RationalMap.domain_eq_top_iff [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) :
    f.domain = ⊤ ↔ ∃ g : X ⟶ Y, g.toRationalMap = f :=
  ⟨fun hf => ⟨f.toHom hf, f.toRationalMap_toHom hf⟩, fun ⟨g, hg⟩ => hg ▸ g.domain_toRationalMap⟩

/-- The rational map of a morphism is dominant if and only if the morphism is. As a `simp` lemma it
has high priority, to apply before `PartialMap.isDominant_toRationalMap_iff`. -/
@[simp high]
theorem Hom.isDominant_toRationalMap_iff (g : X ⟶ Y) :
    g.toRationalMap.IsDominant ↔ IsDominant g := by
  rw [PartialMap.isDominant_toRationalMap_iff, Hom.toPartialMap_hom]
  exact IsDominant.comp_iff _ _

/-- The morphism of a dominant rational map defined everywhere is dominant. -/
instance RationalMap.isDominant_toHom [IsReduced X] [Y.IsSeparated] (f : X ⤏ Y) [f.IsDominant]
    (hf : f.domain = ⊤) : IsDominant (f.toHom hf) := by
  rwa [← Hom.isDominant_toRationalMap_iff, toRationalMap_toHom]

end AlgebraicGeometry.Scheme
