/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
public import TauCeti.Condensed.AffinePoints
public import TauCeti.Condensed.RelativelyDiscrete
public import TauCeti.Condensed.TopComparison

/-!
# Condensed points with relatively discrete coefficients

Let `R` be a topological ring, and let `B` and `A` be commutative `R`-algebras, without a topology.
The condensed points of `Spec B` with values in the relatively discrete condensed algebra of `A`
(`TauCeti.condensedPoints`, `TauCeti.relativelyDiscrete`) are the condensed set of Fargues and
Scholze that is written `G(A)` for `B` the coordinate ring of an affine group `G`. This file
describes them by families of points in the sense of `TauCeti.IsCondensedFamily`:

* the sections over a compact Hausdorff space `S` are the condensed families of points of `Spec B`
  with values in `A`, indexed by `S`;
* the morphisms from the condensed set of a Hausdorff space `X` are the condensed families indexed
  by `X`.

## Main definitions

* `TauCeti.relativelyDiscretePoints B A`: the condensed set of points.
* `TauCeti.relativelyDiscretePoints.sectionsEquiv`: its sections.
* `TauCeti.relativelyDiscretePoints.homEquiv`: the morphisms to it from the condensed set of a
  Hausdorff space.
* `TauCeti.relativelyDiscretePoints.sectionFamily`: the values of such a morphism on sections, in
  the group of condensed families, for `B` a commutative Hopf algebra.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

universe w u

open CategoryTheory Opposite WithConv

namespace TauCeti

variable {R : Type w} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

variable (R) in
/-- The condensed set of points of `Spec B` with values in the relatively discrete condensed algebra
of `A`. -/
noncomputable abbrev relativelyDiscretePoints (B A : Type (u + 1)) [CommRing B] [Algebra R B]
    [CommRing A] [Algebra R A] : CondensedSet.{u} :=
  ((condensedPoints R).obj (op (.of R B))).obj ((relativelyDiscrete R).obj (.of R A))

variable {B A A' : Type (u + 1)} [CommRing B] [Algebra R B] [CommRing A] [Algebra R A]
  [CommRing A'] [Algebra R A']

namespace relativelyDiscretePoints

section Sections

variable {S T : CompHaus.{u}}

variable (R B A S) in
/-- **Sections of the condensed points.** The sections over a compact Hausdorff space `S` are the
condensed families of points of `Spec B` with values in `A`, indexed by `S`. -/
noncomputable def sectionsEquiv :
    (relativelyDiscretePoints R B A).obj.obj (op S) ≃
      {x : S → WithConv (B →ₐ[R] A) // IsCondensedFamily x} :=
  (condensedPointsSectionsEquiv _ _ _).trans <|
    (AlgEquiv.refl.arrowCongr (relativelyDiscreteSectionsEquiv (.of R A) S)).trans <|
      (WithConv.equiv _).symm.trans (fgContinuousPointsEquiv R B A S)

/-- The coordinates of the family of a section are the values of the FG-continuous functions that
the section, as a homomorphism of algebras, assigns to the elements of `B`. -/
theorem ofConv_sectionsEquiv_apply
    (x : (relativelyDiscretePoints R B A).obj.obj (op S)) (s : S) (b : B) :
    ((sectionsEquiv R B A S x).val s).ofConv b =
      (relativelyDiscreteSectionsEquiv (.of R A) S
        (condensedPointsSectionsEquiv (.of R B) _ _ x b)).val s := by
  simp [sectionsEquiv]

/-- Restriction of sections along `π : T ⟶ S` is composition of families with `π`. -/
@[simp]
theorem sectionsEquiv_map (π : T ⟶ S)
    (x : (relativelyDiscretePoints R B A).obj.obj (op S)) (t : T) :
    (sectionsEquiv R B A T
      ((relativelyDiscretePoints R B A).obj.map π.op x)).val t =
      (sectionsEquiv R B A S x).val (π t) := by
  ext b
  rw [ofConv_sectionsEquiv_apply, ofConv_sectionsEquiv_apply, condensedPointsSectionsEquiv_map,
    AlgHom.comp_apply, relativelyDiscreteSectionsEquiv_map, fgContinuousComap_apply]
  -- By the definition of the concrete category `CompHaus`, `π t` is `π.hom.hom t`.
  rfl

/-- A homomorphism `f : A →ₐ[R] A'` acts on sections by composition of points with `f`. -/
@[simp]
theorem sectionsEquiv_map_app (f : A →ₐ[R] A')
    (x : (relativelyDiscretePoints R B A).obj.obj (op S)) (s : S) :
    (sectionsEquiv R B A' S ((((condensedPoints R).obj (op (.of R B))).map
      ((relativelyDiscrete R).map (CommAlgCat.ofHom f))).hom.app (op S) x)).val s =
      toConv (f.comp ((sectionsEquiv R B A S x).val s).ofConv) := by
  ext b
  rw [ofConv_sectionsEquiv_apply, condensedPointsSectionsEquiv_obj_map, AlgHom.comp_apply,
    relativelyDiscreteSectionsEquiv_map_app]
  simp [ofConv_sectionsEquiv_apply]

end Sections

section Hom

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The family of points of a morphism from the condensed set of `X`: its member at `t` is the value
of the morphism at the point `t`, a section over the one-point space. -/
noncomputable def familyOfHom
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) (t : X) :
    WithConv (B →ₐ[R] A) :=
  (sectionsEquiv R B A (CompHaus.of PUnit)
    (F.hom.app _ (toCondensedSetSectionEquiv (.const _ t)))).val PUnit.unit

/-- A morphism from the condensed set of `X` sends a continuous map `g : S → X` to the composite of
its family of points with `g`. -/
@[simp]
theorem sectionsEquiv_app
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A)
    {S : CompHaus.{u}} (g : C(S, X)) (s : S) :
    (sectionsEquiv R B A S (F.hom.app _ (toCondensedSetSectionEquiv g))).val s =
      familyOfHom F (g s) := by
  -- The value at `s` is the restriction along the inclusion of the point `s`.
  have h := NatTrans.naturality_apply F.hom ((CompHaus.of PUnit).const s).op
    (toCondensedSetSectionEquiv g)
  -- By definition, the map underlying `CompHausLike.const` is `ContinuousMap.const`.
  have hg : g.comp ((CompHaus.of PUnit).const s).hom.hom = .const _ (g s) := g.comp_const s
  rw [map_toCondensedSetSectionEquiv, hg] at h
  rw [familyOfHom, h, sectionsEquiv_map, CompHausLike.const, CompHausLike.hom_ofHom,
    ContinuousMap.const_apply]

/-- The composite of the family of points of a morphism from the condensed set of `X` with a
continuous map from a compact Hausdorff space to `X` is condensed. -/
theorem isCondensedFamily_familyOfHom_comp
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A)
    {S : CompHaus.{u}} (g : C(S, X)) : IsCondensedFamily fun s ↦ familyOfHom F (g s) :=
  funext (sectionsEquiv_app F g) ▸ (sectionsEquiv R B A S _).property

/-- The family of points of a morphism from the condensed set of a Hausdorff space is condensed. -/
theorem isCondensedFamily_familyOfHom [T2Space X]
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) :
    IsCondensedFamily (familyOfHom F) := by
  refine isCondensedFamily_iff.2 fun b ↦ fgContinuousOnCompacts_iff_forall_comp.2 fun S _ _ _ g ↦ ?_
  exact fgContinuousOnCompacts_iff_fgContinuous.1
    (isCondensedFamily_iff.1 (isCondensedFamily_familyOfHom_comp (S := .of S) F g) b)

/-- The morphism from the condensed set of `X` given by a family `x` of points whose composite with
each continuous map from a compact Hausdorff space to `X` is condensed, for instance by a condensed
family: it sends a continuous map `g : S → X` to `x ∘ g`. -/
noncomputable def homOfFamily {x : X → WithConv (B →ₐ[R] A)}
    (hx : ∀ (S : CompHaus.{u}) (g : C(S, X)), IsCondensedFamily fun s ↦ x (g s)) :
    (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A :=
  ⟨{app S := ↾fun g ↦ (sectionsEquiv R B A S.unop).symm
      ⟨fun s ↦ x (toCondensedSetSectionEquiv.symm g s), hx _ _⟩
    naturality S T π := by
      refine ConcreteCategory.hom_ext _ _ fun g ↦ ?_
      obtain ⟨g, rfl⟩ := toCondensedSetSectionEquiv.surjective g
      apply (sectionsEquiv R B A T.unop).injective
      ext t : 2
      rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, ← π.op_unop,
        map_toCondensedSetSectionEquiv, sectionsEquiv_map]
      simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply, ContinuousMap.comp_apply]
      -- By the definition of the concrete category `CompHaus`, `π.unop t` is `π.unop.hom.hom t`.
      rfl }⟩

/-- The morphism given by a family `x` sends a continuous map `g : S → X` to the family
`x ∘ g`. -/
-- Not a simp lemma: `simp` proves it from `sectionsEquiv_app` and `familyOfHom_homOfFamily`.
theorem sectionsEquiv_homOfFamily_app {x : X → WithConv (B →ₐ[R] A)}
    (hx : ∀ (S : CompHaus.{u}) (g : C(S, X)), IsCondensedFamily fun s ↦ x (g s))
    {S : CompHaus.{u}} (g : C(S, X)) (s : S) :
    (sectionsEquiv R B A S ((homOfFamily hx).hom.app _ (toCondensedSetSectionEquiv g))).val s =
      x (g s) := by
  simp [homOfFamily]

@[simp]
theorem familyOfHom_homOfFamily {x : X → WithConv (B →ₐ[R] A)}
    (hx : ∀ (S : CompHaus.{u}) (g : C(S, X)), IsCondensedFamily fun s ↦ x (g s)) :
    familyOfHom (homOfFamily hx) = x := by
  ext t : 1
  rw [familyOfHom, sectionsEquiv_homOfFamily_app, ContinuousMap.const_apply]

/-- A morphism from the condensed set of `X` is determined by its family of points. -/
theorem familyOfHom_injective :
    Function.Injective (familyOfHom (R := R) (B := B) (A := A) (X := X)) := by
  intro F G h
  refine Sheaf.hom_ext (NatTrans.ext (funext fun S ↦ ConcreteCategory.hom_ext _ _ fun g ↦ ?_))
  obtain ⟨g, rfl⟩ := toCondensedSetSectionEquiv.surjective g
  apply (sectionsEquiv R B A S.unop).injective
  ext s : 2
  rw [sectionsEquiv_app, sectionsEquiv_app, h]

/-- The family of a morphism is natural in the algebra of values. -/
@[simp]
theorem familyOfHom_comp_map (f : A →ₐ[R] A')
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) (t : X) :
    familyOfHom (F ≫ ((condensedPoints R).obj (op (.of R B))).map
      ((relativelyDiscrete R).map (CommAlgCat.ofHom f))) t =
      toConv (f.comp (familyOfHom F t).ofConv) := by
  rw [familyOfHom, familyOfHom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    CategoryTheory.comp_apply, sectionsEquiv_map_app]

/-- The family of a morphism is natural in the space: the family of the composite with the morphism
of condensed sets of a continuous map `f : Y → X` is the composite of the family with `f`. -/
@[simp]
theorem familyOfHom_toCondensedSetMap_comp (f : C(Y, X))
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) (t : Y) :
    familyOfHom (f.toCondensedSetMap ≫ F) t = familyOfHom F (f t) := by
  rw [familyOfHom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    CategoryTheory.comp_apply, ContinuousMap.toCondensedSetMap_app, sectionsEquiv_app,
    ContinuousMap.comp_apply, ContinuousMap.const_apply]

variable (R B A X) in
/-- **Morphisms to the condensed points.** The morphisms from the condensed set of a Hausdorff space
`X` to the condensed points of `Spec B` with values in the relatively discrete algebra of `A` are
the condensed families of points indexed by `X`. -/
noncomputable def homEquiv [T2Space X] :
    ((TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) ≃
      {x : X → WithConv (B →ₐ[R] A) // IsCondensedFamily x} where
  toFun F := ⟨familyOfHom F, isCondensedFamily_familyOfHom F⟩
  invFun x := homOfFamily fun _ g ↦ x.property.comp g.continuous
  left_inv _ := familyOfHom_injective (familyOfHom_homOfFamily _)
  right_inv _ := Subtype.ext (familyOfHom_homOfFamily _)

@[simp]
theorem coe_homEquiv_apply [T2Space X]
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R B A) :
    (homEquiv R B A X F).val = familyOfHom F := (rfl)

@[simp]
theorem homEquiv_symm_apply [T2Space X]
    (x : {x : X → WithConv (B →ₐ[R] A) // IsCondensedFamily x}) :
    (homEquiv R B A X).symm x = homOfFamily fun _ g ↦ x.property.comp g.continuous := (rfl)

end Hom

section Group

variable {X : Type u} [TopologicalSpace X] {H : Type (u + 1)} [CommRing H] [HopfAlgebra R H]

/-- The value of a morphism from the condensed set of `X` to the condensed group of points at a
continuous map `g : S → X`, as an element of the group of condensed families indexed by `S`. -/
noncomputable def sectionFamily
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R H A)
    {S : CompHaus.{u}} (g : C(S, X)) : condensedFamilies R H A S :=
  let x := sectionsEquiv R H A S (F.hom.app _ (toCondensedSetSectionEquiv g))
  ⟨x.val, mem_condensedFamilies.2 x.property⟩

@[simp]
theorem coe_sectionFamily_apply
    (F : (TopCat.of (ULift.{u + 1} X)).toCondensedSet ⟶ relativelyDiscretePoints R H A)
    {S : CompHaus.{u}} (g : C(S, X)) (s : S) :
    (sectionFamily F g).val s = familyOfHom F (g s) :=
  sectionsEquiv_app F g s

end Group

end relativelyDiscretePoints

end TauCeti
