/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Final.Type

/-!
# Limits of groups and additive groups

Mathlib's `GrpCat.sectionsGroup` makes the sections of a functor `F : J ⥤ GrpCat` a group, with
the pointwise operations. This file records these operations and their additive analogues.
A natural transformation
also induces `GrpCat.sectionsMap`, bundling Mathlib’s `Functor.sectionsFunctor` with the
pointwise group laws, and precomposition with a functor induces `GrpCat.sectionsPrecomp`, bundling
Mathlib's `Functor.sectionsPrecomp`.

## Main results

* `GrpCat.sections_mul_val`: the value of a product of sections is the product of the values.
* `GrpCat.sections_inv_val`: the value of the inverse of a section is the inverse of its value.
* `GrpCat.sectionsMulEquivOfIsInitial`: at an initial object, the compatible sections are the
  group of values there.
* `GrpCat.existsUnique_sections_iff`: exactness of `1 → A → B → Q` objectwise gives exactness
  of `1 → sections A → sections B → sections Q`.
-/

public section

open CategoryTheory

universe v u w

variable {J : Type v} [Category.{w} J] {F : J ⥤ GrpCat.{u}}

namespace GrpCat

/-- The identity section takes the value `1` at each object. -/
@[to_additive (attr := simp) /-- The zero section takes the value `0` at each object. -/]
lemma sections_one_val (j : J) : (1 : (F ⋙ forget GrpCat).sections).val j = 1 :=
  (rfl)

/-- The value of a product of sections is the product of their values. -/
@[to_additive (attr := simp) /-- The value of a sum of sections is the sum of their values. -/]
lemma sections_mul_val (s t : (F ⋙ forget GrpCat).sections) (j : J) :
    (s * t).val j = s.val j * t.val j :=
  (rfl)

/-- The value of the inverse of a section is the inverse of its value. -/
@[to_additive (attr := simp)
/-- The value of the negation of a section is the negation of its value. -/]
lemma sections_inv_val (s : (F ⋙ forget GrpCat).sections) (j : J) : s⁻¹.val j = (s.val j)⁻¹ :=
  (rfl)

/-- The value of a quotient of sections is the quotient of their values. -/
@[to_additive (attr := simp)
/-- The value of a difference of sections is the difference of their values. -/]
lemma sections_div_val (s t : (F ⋙ forget GrpCat).sections) (j : J) :
    (s / t).val j = s.val j / t.val j :=
  (rfl)

/-- Projecting a section to an object gives its value there. -/
@[to_additive (attr := simp) /-- Projecting a section to an object gives its value there. -/]
lemma sectionsπMonoidHom_apply (j : J) (s : (F ⋙ forget GrpCat).sections) :
    sectionsπMonoidHom F j s = s.val j :=
  (rfl)

variable {G H : J ⥤ GrpCat.{u}}

/-- The homomorphism on compatible sections induced by a natural transformation. -/
@[to_additive /-- The homomorphism on compatible sections induced by a natural transformation. -/]
def sectionsMap (α : F ⟶ G) : (F ⋙ forget GrpCat).sections →* (G ⋙ forget GrpCat).sections where
  toFun := (Functor.sectionsFunctor J).map (Functor.whiskerRight α (forget GrpCat))
  map_one' := by ext U; exact map_one (α.app U).hom
  map_mul' s t := by ext U; exact map_mul (α.app U).hom (s.val U) (t.val U)

@[to_additive (attr := simp)]
lemma sectionsMap_apply (α : F ⟶ G) (s : (F ⋙ forget GrpCat).sections) (U : J) :
    (sectionsMap α s).val U = α.app U (s.val U) := (rfl)

@[to_additive (attr := simp)]
lemma sectionsMap_id : sectionsMap (𝟙 F) = MonoidHom.id _ := by ext s U; rfl

@[to_additive (attr := simp)]
lemma sectionsMap_comp (α : F ⟶ G) (β : G ⟶ H) :
    sectionsMap (α ≫ β) = (sectionsMap β).comp (sectionsMap α) := by ext s U; rfl

/-- The homomorphism restricting compatible sections along a functor `u`. -/
@[to_additive /-- The homomorphism restricting compatible sections along a functor `u`. -/]
def sectionsPrecomp {K : Type*} [Category* K] (u : K ⥤ J) :
    (F ⋙ forget GrpCat).sections →* ((u ⋙ F) ⋙ forget GrpCat).sections where
  toFun := u.sectionsPrecomp
  map_one' := by ext k; rfl
  map_mul' s t := by ext k; rfl

/-- The restriction of a section along `u` takes at `k` the value of the section at `u k`. -/
@[to_additive (attr := simp)
/-- The restriction of a section along `u` takes at `k` the value of the section at `u k`. -/]
lemma sectionsPrecomp_apply {K : Type*} [Category* K] (u : K ⥤ J)
    (s : (F ⋙ forget GrpCat).sections) (k : K) :
    (sectionsPrecomp u s).val k = s.val (u.obj k) := (rfl)

/-- Restricting sections along the identity functor does nothing. -/
@[to_additive (attr := simp)
/-- Restricting sections along the identity functor does nothing. -/]
lemma sectionsPrecomp_id : sectionsPrecomp (F := F) (𝟭 J) = MonoidHom.id _ := by ext s k; rfl

/-- Restricting sections along a composite functor is restricting along each in turn. -/
@[to_additive (attr := simp)
/-- Restricting sections along a composite functor is restricting along each in turn. -/]
lemma sectionsPrecomp_comp {K L : Type*} [Category* K] [Category* L] (v : L ⥤ K) (u : K ⥤ J) :
    sectionsPrecomp (F := F) (v ⋙ u) = (sectionsPrecomp v).comp (sectionsPrecomp u) := by
  ext s k; rfl

/-- Restricting sections along a functor commutes with the maps induced by a natural
transformation. -/
@[to_additive
/-- Restricting sections along a functor commutes with the maps induced by a natural
transformation. -/]
lemma sectionsMap_whiskerLeft_sectionsPrecomp {K : Type*} [Category* K] (u : K ⥤ J) (α : F ⟶ G)
    (s : (F ⋙ forget GrpCat).sections) :
    sectionsMap (Functor.whiskerLeft u α) (sectionsPrecomp u s) =
      sectionsPrecomp u (sectionsMap α s) := by
  ext k
  simp

/-- At an initial object `i`, taking the value at `i` is an isomorphism from the group of
compatible sections of `F` to `F i`: the section with value `g` at `i` takes at `j` the image of
`g` along the unique arrow `i ⟶ j`. This is Mathlib's bijection `Limits.Types.isLimitEquivSections`
for the limit cone `Limits.limitOfDiagramInitial`, with the group laws. -/
@[to_additive /-- At an initial object `i`, taking the value at `i` is an isomorphism from the
group of compatible sections of `F` to `F i`: the section with value `g` at `i` takes at `j` the
image of `g` along the unique arrow `i ⟶ j`. -/]
noncomputable def sectionsMulEquivOfIsInitial {i : J} (hi : Limits.IsInitial i) :
    (F ⋙ forget GrpCat).sections ≃* F.obj i where
  __ := (Limits.Types.isLimitEquivSections
    (Limits.limitOfDiagramInitial hi (F ⋙ forget GrpCat))).symm
  map_mul' _ _ := rfl

/-- The isomorphism `sectionsMulEquivOfIsInitial` takes the value of a section at `i`. -/
@[to_additive (attr := simp)
/-- The isomorphism `sectionsAddEquivOfIsInitial` takes the value of a section at `i`. -/]
lemma sectionsMulEquivOfIsInitial_apply {i : J} (hi : Limits.IsInitial i)
    (s : (F ⋙ forget GrpCat).sections) : sectionsMulEquivOfIsInitial hi s = s.val i := (rfl)

/-- The section with value `g` at the initial object `i` takes at `j` the image of `g` along the
unique arrow `i ⟶ j`. -/
@[to_additive (attr := simp)
/-- The section with value `g` at the initial object `i` takes at `j` the image of `g` along the
unique arrow `i ⟶ j`. -/]
lemma sectionsMulEquivOfIsInitial_symm_apply_val {i : J} (hi : Limits.IsInitial i) (g : F.obj i)
    (j : J) : ((sectionsMulEquivOfIsInitial hi).symm g).val j = F.map (hi.to j) g := (rfl)

/-- Exactness of `1 → A(C) → B(C) → Q(C)` on compatible sections: a section of `B` maps to the
unit section of `Q` if and only if it comes from a unique section of `A`, provided `1 → A → B → Q`
is exact at every object. -/
@[to_additive /-- Exactness of `0 → A(C) → B(C) → Q(C)` on compatible sections: a section of `B`
maps to the zero section of `Q` if and only if it comes from a unique section of `A`, provided
`0 → A → B → Q` is exact at every object. -/]
theorem existsUnique_sections_iff {A B Q : J ⥤ GrpCat.{u}} {i : A ⟶ B} {π : B ⟶ Q}
    (hi : ∀ j, Function.Injective (i.app j))
    (hker : ∀ j, (i.app j).hom.range = (π.app j).hom.ker)
    (b : (B ⋙ forget GrpCat).sections) :
    (∃! a : (A ⋙ forget GrpCat).sections, sectionsMap i a = b) ↔ sectionsMap π b = 1 := by
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨a, rfl, -⟩
    exact Subtype.ext (funext fun j ↦ (hker j).le ⟨a.val j, rfl⟩)
  choose a ha using fun j ↦ (hker j).ge (congrArg (fun s ↦ s.val j) hb)
  refine ⟨⟨a, fun {j k} f ↦ hi k ?_⟩, Subtype.ext (funext ha), fun a' ha' ↦ ?_⟩
  · -- `i` commutes with the transition maps, and `b` is compatible.
    exact (NatTrans.naturality_apply i f (a j)).trans
      ((congrArg _ (ha j)).trans ((b.property f).trans (ha k).symm))
  · exact Subtype.ext (funext fun j ↦ hi j ((congrArg (fun s ↦ s.val j) ha').trans (ha j).symm))

end GrpCat
