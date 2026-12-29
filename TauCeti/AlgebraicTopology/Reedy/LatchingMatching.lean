/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Latching and matching objects of a diagram

Let `W` be a class of morphisms of a category `J` and let `X : J ⥤ A` be a diagram. The *latching
object* of `X` at `j` is the colimit of `X` over the non-invertible maps of `W` with target `j`,
and the *matching object* of `X` at `j` is the limit of `X` over the non-invertible maps of `W`
with source `j`. They come with the *latching map* `L_j X ⟶ X(j)` and the *matching map*
`X(j) ⟶ M_j X`. For a morphism of diagrams `f : X ⟶ Y` the *relative latching map* goes from the
pushout of `X(j)` and `L_j Y` over `L_j X` to `Y(j)`, and the *relative matching map* goes from
`X(j)` to the pullback of `Y(j)` and `M_j X` over `M_j Y`.

For a Reedy category `J`, latching objects are taken for the class of degree-increasing maps and
matching objects for the class of degree-decreasing maps. The definitions depend on one class of
morphisms only, so no Reedy structure is assumed here.

## Main definitions

* `CategoryTheory.MorphismProperty.latchingIndex`,
  `CategoryTheory.MorphismProperty.matchingIndex`: the indexing categories, as full subcategories
  of `Over j` and `Under j`.
* `CategoryTheory.MorphismProperty.latchingObj`, `CategoryTheory.MorphismProperty.matchingObj`,
  with the functors `CategoryTheory.MorphismProperty.latchingFunctor` and
  `CategoryTheory.MorphismProperty.matchingFunctor`.
* `CategoryTheory.MorphismProperty.latchingMap`, `CategoryTheory.MorphismProperty.matchingMap`,
  with the natural transformations `CategoryTheory.MorphismProperty.latchingNatTrans` and
  `CategoryTheory.MorphismProperty.matchingNatTrans`.
* `CategoryTheory.MorphismProperty.relativeLatchingMap`,
  `CategoryTheory.MorphismProperty.relativeMatchingMap`, with the functors
  `CategoryTheory.MorphismProperty.relativeLatchingFunctor` and
  `CategoryTheory.MorphismProperty.relativeMatchingFunctor` on categories of arrows.

## Main results

* `CategoryTheory.MorphismProperty.isInitialLatchingObj`,
  `CategoryTheory.MorphismProperty.isTerminalMatchingObj`: if every map of `W` into `j` is
  invertible, the latching object at `j` is initial, and dually.
* `CategoryTheory.MorphismProperty.arrowIsoRelativeLatchingMap`,
  `CategoryTheory.MorphismProperty.arrowIsoRelativeMatchingMap`: if `f` induces an isomorphism on
  latching objects at `j`, for instance when these are initial, the relative latching map of `f`
  at `j` is isomorphic to `f.app j`, and dually.

## Implementation notes

In Riehl's Definitions 4.17 and 4.18, the latching object is the colimit of `X` weighted by the
boundary of the representable functor of `j`. The matching object is the dual weighted limit. The
definitions here use the smaller indexing categories. For a Reedy category the two agree by a
finality argument, which is not proved in this file.

## References

* C. Berger and I. Moerdijk, *On an extension of the notion of Reedy category*, Lemmas 6.2, 4.4
  and 4.7.
* E. Riehl, *Inductive presentations of generalized Reedy categories*, Definitions 4.17 and 4.18.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.MorphismProperty

variable {J : Type*} [Category* J] {A : Type*} [Category* A] (W : MorphismProperty J)

/-! ### Indexing categories -/

section Index

variable (j : J)

/-- The non-invertible maps of `W` with target `j`, as a property of objects of `Over j`. The
corresponding full subcategory is the indexing category of the latching object at `j`. -/
def latchingIndex : ObjectProperty (Over j) :=
  fun f ↦ W f.hom ∧ ¬ IsIso f.hom

/-- The non-invertible maps of `W` with source `j`, as a property of objects of `Under j`. The
corresponding full subcategory is the indexing category of the matching object at `j`. -/
def matchingIndex : ObjectProperty (Under j) :=
  fun f ↦ W f.hom ∧ ¬ IsIso f.hom

/-- A map `u : i ⟶ j` indexes the latching object at `j` if it is in `W` and not invertible. -/
@[simp]
lemma latchingIndex_iff (f : Over j) : latchingIndex W j f ↔ W f.hom ∧ ¬ IsIso f.hom := Iff.rfl

/-- A map `u : j ⟶ k` indexes the matching object at `j` if it is in `W` and not invertible. -/
@[simp]
lemma matchingIndex_iff (f : Under j) : matchingIndex W j f ↔ W f.hom ∧ ¬ IsIso f.hom := Iff.rfl

/-- There is no non-invertible map of `W` into `j` exactly when every map of `W` into `j` is
invertible. This holds for the degree-increasing maps if `j` has minimal degree. -/
lemma isEmpty_latchingIndex_iff :
    IsEmpty (latchingIndex W j).FullSubcategory ↔ ∀ ⦃i : J⦄ (f : i ⟶ j), W f → IsIso f :=
  ⟨fun h _ f hf ↦ by_contra fun hf' ↦ h.false ⟨Over.mk f, hf, hf'⟩,
    fun h ↦ ⟨fun f ↦ f.property.2 (h _ f.property.1)⟩⟩

/-- There is no non-invertible map of `W` out of `j` exactly when every map of `W` out of `j` is
invertible. This holds for the degree-decreasing maps if `j` has minimal degree. -/
lemma isEmpty_matchingIndex_iff :
    IsEmpty (matchingIndex W j).FullSubcategory ↔ ∀ ⦃k : J⦄ (f : j ⟶ k), W f → IsIso f :=
  ⟨fun h _ f hf ↦ by_contra fun hf' ↦ h.false ⟨Under.mk f, hf, hf'⟩,
    fun h ↦ ⟨fun f ↦ f.property.2 (h _ f.property.1)⟩⟩

/-- In a groupoid the indexing category of every latching object is empty. -/
instance [IsGroupoid J] : IsEmpty (latchingIndex W j).FullSubcategory :=
  (isEmpty_latchingIndex_iff W j).2 fun _ _ _ ↦ inferInstance

/-- In a groupoid the indexing category of every matching object is empty. -/
instance [IsGroupoid J] : IsEmpty (matchingIndex W j).FullSubcategory :=
  (isEmpty_matchingIndex_iff W j).2 fun _ _ _ ↦ inferInstance

/-- The functor to `J` sending a non-invertible map `i ⟶ j` of `W` to its source `i`. -/
abbrev latchingDiagram : (latchingIndex W j).FullSubcategory ⥤ J :=
  (latchingIndex W j).ι ⋙ Over.forget j

/-- The functor to `J` sending a non-invertible map `j ⟶ k` of `W` to its target `k`. -/
abbrev matchingDiagram : (matchingIndex W j).FullSubcategory ⥤ J :=
  (matchingIndex W j).ι ⋙ Under.forget j

end Index

/-! ### Latching objects -/

section Latching

variable (X : J ⥤ A) {Y Z : J ⥤ A} (j : J)

/-- The latching object `L_j X`: the colimit of `X` over the non-invertible maps of `W` with
target `j`. -/
noncomputable abbrev latchingObj [HasColimit (latchingDiagram W j ⋙ X)] : A :=
  colimit (latchingDiagram W j ⋙ X)

/-- The latching map `L_j X ⟶ X(j)`, whose component at `u : i ⟶ j` is `X(u)`. -/
noncomputable def latchingMap [HasColimit (latchingDiagram W j ⋙ X)] :
    latchingObj W X j ⟶ X.obj j :=
  colimit.desc _ (X.mapCocone ((Over.forgetCocone j).whisker (latchingIndex W j).ι))

/-- The component of the latching map at `u : i ⟶ j` is `X(u)`. -/
@[reassoc (attr := simp)]
lemma ι_latchingMap [HasColimit (latchingDiagram W j ⋙ X)]
    (u : (latchingIndex W j).FullSubcategory) :
    colimit.ι (latchingDiagram W j ⋙ X) u ≫ latchingMap W X j = X.map u.obj.hom :=
  colimit.ι_desc _ _

variable {X}

/-- The map `L_j X ⟶ L_j Y` induced by a morphism of diagrams `X ⟶ Y`. -/
noncomputable def latchingObjMap (f : X ⟶ Y) [HasColimit (latchingDiagram W j ⋙ X)]
    [HasColimit (latchingDiagram W j ⋙ Y)] : latchingObj W X j ⟶ latchingObj W Y j :=
  colimMap (Functor.whiskerLeft _ f)

/-- The component of `L_j f` at `u : i ⟶ j` is `f` at `i`. -/
@[reassoc (attr := simp)]
lemma ι_latchingObjMap (f : X ⟶ Y) [HasColimit (latchingDiagram W j ⋙ X)]
    [HasColimit (latchingDiagram W j ⋙ Y)] (u : (latchingIndex W j).FullSubcategory) :
    colimit.ι (latchingDiagram W j ⋙ X) u ≫ latchingObjMap W j f =
      f.app u.obj.left ≫ colimit.ι (latchingDiagram W j ⋙ Y) u :=
  ι_colimMap _ _

/-- The latching map is natural in the diagram. -/
@[reassoc (attr := simp)]
lemma latchingObjMap_comp_latchingMap (f : X ⟶ Y) [HasColimit (latchingDiagram W j ⋙ X)]
    [HasColimit (latchingDiagram W j ⋙ Y)] :
    latchingObjMap W j f ≫ latchingMap W Y j = latchingMap W X j ≫ f.app j := by
  ext; simp

variable (X) in
/-- `L_j` preserves identities. -/
@[simp]
lemma latchingObjMap_id [HasColimit (latchingDiagram W j ⋙ X)] :
    latchingObjMap W j (𝟙 X) = 𝟙 _ := by
  ext; simp

/-- `L_j` preserves composition. -/
@[reassoc, simp]
lemma latchingObjMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [HasColimit (latchingDiagram W j ⋙ X)]
    [HasColimit (latchingDiagram W j ⋙ Y)] [HasColimit (latchingDiagram W j ⋙ Z)] :
    latchingObjMap W j (f ≫ g) = latchingObjMap W j f ≫ latchingObjMap W j g := by
  ext; simp

variable (A) in
/-- The latching object at `j`, as a functor of the diagram. -/
@[expose, simps]
noncomputable def latchingFunctor [HasColimitsOfShape (latchingIndex W j).FullSubcategory A] :
    (J ⥤ A) ⥤ A where
  obj X := latchingObj W X j
  map f := latchingObjMap W j f
  map_comp f g := latchingObjMap_comp W j f g

variable (A) in
/-- The latching map at `j`, as a natural transformation from the latching object to evaluation
at `j`. -/
@[expose, simps]
noncomputable def latchingNatTrans [HasColimitsOfShape (latchingIndex W j).FullSubcategory A] :
    latchingFunctor A W j ⟶ (evaluation J A).obj j where
  app X := latchingMap W X j
  naturality _ _ f := latchingObjMap_comp_latchingMap W j f

variable (X) in
/-- If every map of `W` into `j` is invertible, the latching object at `j` is initial. -/
noncomputable def isInitialLatchingObj [HasColimit (latchingDiagram W j ⋙ X)]
    [IsEmpty (latchingIndex W j).FullSubcategory] : IsInitial (latchingObj W X j) :=
  isColimitEquivIsInitialOfIsEmpty _ _ (colimit.isColimit (latchingDiagram W j ⋙ X))

/-- If every map of `W` into `j` is invertible, every `L_j f` is an isomorphism. -/
instance (f : X ⟶ Y) [HasColimit (latchingDiagram W j ⋙ X)]
    [HasColimit (latchingDiagram W j ⋙ Y)] [IsEmpty (latchingIndex W j).FullSubcategory] :
    IsIso (latchingObjMap W j f) :=
  isIso_of_isInitial (isInitialLatchingObj W X j) (isInitialLatchingObj W Y j) _

/-- `L_j` preserves isomorphisms. -/
instance (f : X ⟶ Y) [IsIso f] [HasColimit (latchingDiagram W j ⋙ X)]
    [HasColimit (latchingDiagram W j ⋙ Y)] : IsIso (latchingObjMap W j f) :=
  inferInstanceAs (IsIso (colimMap (Functor.whiskerLeft (latchingDiagram W j) f)))

section Relative

variable (f : X ⟶ Y) [HasColimit (latchingDiagram W j ⋙ X)] [HasColimit (latchingDiagram W j ⋙ Y)]

/-- The source of the relative latching map of `f : X ⟶ Y` at `j`: the pushout of `X(j)` and
`L_j Y` over `L_j X`. -/
noncomputable abbrev relativeLatchingObj [HasPushout (latchingMap W X j) (latchingObjMap W j f)] :
    A :=
  pushout (latchingMap W X j) (latchingObjMap W j f)

/-- The relative latching map of `f : X ⟶ Y` at `j`, from the pushout of `X(j)` and `L_j Y` over
`L_j X` to `Y(j)`. -/
noncomputable def relativeLatchingMap [HasPushout (latchingMap W X j) (latchingObjMap W j f)] :
    relativeLatchingObj W j f ⟶ Y.obj j :=
  pushout.desc (f.app j) (latchingMap W Y j) (by simp)

/-- The relative latching map restricts to `f.app j` on `X(j)`. -/
@[reassoc (attr := simp)]
lemma inl_relativeLatchingMap [HasPushout (latchingMap W X j) (latchingObjMap W j f)] :
    pushout.inl _ _ ≫ relativeLatchingMap W j f = f.app j :=
  pushout.inl_desc _ _ _

/-- The relative latching map restricts to the latching map of `Y` on `L_j Y`. -/
@[reassoc (attr := simp)]
lemma inr_relativeLatchingMap [HasPushout (latchingMap W X j) (latchingObjMap W j f)] :
    pushout.inr _ _ ≫ relativeLatchingMap W j f = latchingMap W Y j :=
  pushout.inr_desc _ _ _

variable {W j f} in
/-- The relative latching map is determined by its composites with the two legs of the pushout. -/
lemma eq_relativeLatchingMap [HasPushout (latchingMap W X j) (latchingObjMap W j f)]
    {g : relativeLatchingObj W j f ⟶ Y.obj j} (h₁ : pushout.inl _ _ ≫ g = f.app j)
    (h₂ : pushout.inr _ _ ≫ g = latchingMap W Y j) : g = relativeLatchingMap W j f :=
  pushout.hom_ext (by simp [h₁]) (by simp [h₂])

attribute [local instance] hasPushout_of_right_iso in
/-- If `f` induces an isomorphism on latching objects at `j`, for instance if every map of `W`
into `j` is invertible, its relative latching map at `j` is isomorphic to `f.app j`. -/
@[expose, simps!]
noncomputable def arrowIsoRelativeLatchingMap [IsIso (latchingObjMap W j f)] :
    Arrow.mk (f.app j) ≅ Arrow.mk (relativeLatchingMap W j f) :=
  Arrow.isoMk (asIso (pushout.inl _ _)) (Iso.refl _)

end Relative

variable (A) in
/-- The relative latching map at `j`, as a functor from arrows of diagrams to arrows. -/
@[expose]
noncomputable def relativeLatchingFunctor [HasPushouts A]
    [HasColimitsOfShape (latchingIndex W j).FullSubcategory A] : Arrow (J ⥤ A) ⥤ Arrow A :=
  (𝟭 ((J ⥤ A) ⥤ A)).leibnizPushout.obj (Arrow.mk (latchingNatTrans A W j))

/-- The arrow assigned to a natural transformation is its relative latching map. -/
@[simp]
lemma relativeLatchingFunctor_obj [HasPushouts A]
    [HasColimitsOfShape (latchingIndex W j).FullSubcategory A] (f : Arrow (J ⥤ A)) :
    (relativeLatchingFunctor A W j).obj f = Arrow.mk (relativeLatchingMap W j f.hom) := (rfl)

@[simp]
lemma relativeLatchingFunctor_map_right [HasPushouts A]
    [HasColimitsOfShape (latchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g) :
    ((relativeLatchingFunctor A W j).map φ).right = φ.right.app j := rfl

-- For the four Leibniz legs, reassoc leaves the composite on the left of the final map
-- parenthesized. State the right-associated forms explicitly so simp matches f ≫ g ≫ h.
@[simp]
lemma inl_relativeLatchingFunctor_map_left [HasPushouts A]
    [HasColimitsOfShape (latchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g) :
    pushout.inl (latchingMap W f.left j) (latchingObjMap W j f.hom) ≫
        ((relativeLatchingFunctor A W j).map φ).left =
      φ.left.app j ≫
        pushout.inl (latchingMap W g.left j) (latchingObjMap W j g.hom) := by
  -- Unfolding the Leibniz pushout and mapArrowRight identifies the left component
  -- with the desc chosen by ofHasPushout.
  apply IsPushout.inl_desc

/-- The inl formula for the relative latching functor followed by a morphism. -/
@[simp]
lemma inl_relativeLatchingFunctor_map_left_assoc [HasPushouts A]
    [HasColimitsOfShape (latchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g)
    {Z : A} (h : ((relativeLatchingFunctor A W j).obj g).left ⟶ Z) :
    pushout.inl (latchingMap W f.left j) (latchingObjMap W j f.hom) ≫
        ((relativeLatchingFunctor A W j).map φ).left ≫ h =
      φ.left.app j ≫
        pushout.inl (latchingMap W g.left j) (latchingObjMap W j g.hom) ≫ h := by
  exact (Category.assoc _ _ h).symm.trans
    ((congrArg (· ≫ h) (inl_relativeLatchingFunctor_map_left W j φ)).trans (Category.assoc _ _ h))

@[simp]
lemma inr_relativeLatchingFunctor_map_left [HasPushouts A]
    [HasColimitsOfShape (latchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g) :
    pushout.inr (latchingMap W f.left j) (latchingObjMap W j f.hom) ≫
        ((relativeLatchingFunctor A W j).map φ).left =
      latchingObjMap W j φ.right ≫
        pushout.inr (latchingMap W g.left j) (latchingObjMap W j g.hom) := by
  -- Unfolding the Leibniz pushout and mapArrowRight identifies the left component
  -- with the desc chosen by ofHasPushout.
  apply IsPushout.inr_desc

/-- The inr formula for the relative latching functor followed by a morphism. -/
@[simp]
lemma inr_relativeLatchingFunctor_map_left_assoc [HasPushouts A]
    [HasColimitsOfShape (latchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g)
    {Z : A} (h : ((relativeLatchingFunctor A W j).obj g).left ⟶ Z) :
    pushout.inr (latchingMap W f.left j) (latchingObjMap W j f.hom) ≫
        ((relativeLatchingFunctor A W j).map φ).left ≫ h =
      latchingObjMap W j φ.right ≫
        pushout.inr (latchingMap W g.left j) (latchingObjMap W j g.hom) ≫ h := by
  exact (Category.assoc _ _ h).symm.trans
    ((congrArg (· ≫ h) (inr_relativeLatchingFunctor_map_left W j φ)).trans (Category.assoc _ _ h))

end Latching

/-! ### Matching objects -/

section Matching

variable (X : J ⥤ A) {Y Z : J ⥤ A} (j : J)

/-- The matching object `M_j X`: the limit of `X` over the non-invertible maps of `W` with
source `j`. -/
noncomputable abbrev matchingObj [HasLimit (matchingDiagram W j ⋙ X)] : A :=
  limit (matchingDiagram W j ⋙ X)

/-- The matching map `X(j) ⟶ M_j X`, whose component at `u : j ⟶ k` is `X(u)`. -/
noncomputable def matchingMap [HasLimit (matchingDiagram W j ⋙ X)] :
    X.obj j ⟶ matchingObj W X j :=
  limit.lift _ (X.mapCone ((Under.forgetCone j).whisker (matchingIndex W j).ι))

/-- The component of the matching map at `u : j ⟶ k` is `X(u)`. -/
@[reassoc (attr := simp)]
lemma matchingMap_π [HasLimit (matchingDiagram W j ⋙ X)]
    (u : (matchingIndex W j).FullSubcategory) :
    matchingMap W X j ≫ limit.π (matchingDiagram W j ⋙ X) u = X.map u.obj.hom :=
  limit.lift_π _ _

variable {X}

/-- The map `M_j X ⟶ M_j Y` induced by a morphism of diagrams `X ⟶ Y`. -/
noncomputable def matchingObjMap (f : X ⟶ Y) [HasLimit (matchingDiagram W j ⋙ X)]
    [HasLimit (matchingDiagram W j ⋙ Y)] : matchingObj W X j ⟶ matchingObj W Y j :=
  limMap (Functor.whiskerLeft _ f)

/-- The component of `M_j f` at `u : j ⟶ k` is `f` at `k`. -/
@[reassoc (attr := simp)]
lemma matchingObjMap_π (f : X ⟶ Y) [HasLimit (matchingDiagram W j ⋙ X)]
    [HasLimit (matchingDiagram W j ⋙ Y)] (u : (matchingIndex W j).FullSubcategory) :
    matchingObjMap W j f ≫ limit.π (matchingDiagram W j ⋙ Y) u =
      limit.π (matchingDiagram W j ⋙ X) u ≫ f.app u.obj.right :=
  limMap_π _ _

/-- The matching map is natural in the diagram. -/
@[reassoc (attr := simp)]
lemma matchingMap_comp_matchingObjMap (f : X ⟶ Y) [HasLimit (matchingDiagram W j ⋙ X)]
    [HasLimit (matchingDiagram W j ⋙ Y)] :
    matchingMap W X j ≫ matchingObjMap W j f = f.app j ≫ matchingMap W Y j := by
  ext; simp

variable (X) in
/-- `M_j` preserves identities. -/
@[simp]
lemma matchingObjMap_id [HasLimit (matchingDiagram W j ⋙ X)] :
    matchingObjMap W j (𝟙 X) = 𝟙 _ := by
  ext; simp

/-- `M_j` preserves composition. -/
@[reassoc, simp]
lemma matchingObjMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) [HasLimit (matchingDiagram W j ⋙ X)]
    [HasLimit (matchingDiagram W j ⋙ Y)] [HasLimit (matchingDiagram W j ⋙ Z)] :
    matchingObjMap W j (f ≫ g) = matchingObjMap W j f ≫ matchingObjMap W j g := by
  ext; simp

variable (A) in
/-- The matching object at `j`, as a functor of the diagram. -/
@[expose, simps]
noncomputable def matchingFunctor [HasLimitsOfShape (matchingIndex W j).FullSubcategory A] :
    (J ⥤ A) ⥤ A where
  obj X := matchingObj W X j
  map f := matchingObjMap W j f
  map_comp f g := matchingObjMap_comp W j f g

variable (A) in
/-- The matching map at `j`, as a natural transformation from evaluation at `j` to the matching
object. -/
@[expose, simps]
noncomputable def matchingNatTrans [HasLimitsOfShape (matchingIndex W j).FullSubcategory A] :
    (evaluation J A).obj j ⟶ matchingFunctor A W j where
  app X := matchingMap W X j
  naturality _ _ f := (matchingMap_comp_matchingObjMap W j f).symm

variable (X) in
/-- If every map of `W` out of `j` is invertible, the matching object at `j` is terminal. -/
noncomputable def isTerminalMatchingObj [HasLimit (matchingDiagram W j ⋙ X)]
    [IsEmpty (matchingIndex W j).FullSubcategory] : IsTerminal (matchingObj W X j) :=
  isLimitEquivIsTerminalOfIsEmpty _ _ (limit.isLimit (matchingDiagram W j ⋙ X))

/-- If every map of `W` out of `j` is invertible, every `M_j f` is an isomorphism. -/
instance (f : X ⟶ Y) [HasLimit (matchingDiagram W j ⋙ X)]
    [HasLimit (matchingDiagram W j ⋙ Y)] [IsEmpty (matchingIndex W j).FullSubcategory] :
    IsIso (matchingObjMap W j f) :=
  isIso_of_isTerminal (isTerminalMatchingObj W X j) (isTerminalMatchingObj W Y j) _

/-- `M_j` preserves isomorphisms. -/
instance (f : X ⟶ Y) [IsIso f] [HasLimit (matchingDiagram W j ⋙ X)]
    [HasLimit (matchingDiagram W j ⋙ Y)] : IsIso (matchingObjMap W j f) :=
  inferInstanceAs (IsIso (limMap (Functor.whiskerLeft (matchingDiagram W j) f)))

section Relative

variable (f : X ⟶ Y) [HasLimit (matchingDiagram W j ⋙ X)] [HasLimit (matchingDiagram W j ⋙ Y)]

/-- The target of the relative matching map of `f : X ⟶ Y` at `j`: the pullback of `Y(j)` and
`M_j X` over `M_j Y`. -/
noncomputable abbrev relativeMatchingObj [HasPullback (matchingMap W Y j) (matchingObjMap W j f)] :
    A :=
  pullback (matchingMap W Y j) (matchingObjMap W j f)

/-- The relative matching map of `f : X ⟶ Y` at `j`, from `X(j)` to the pullback of `Y(j)` and
`M_j X` over `M_j Y`. -/
noncomputable def relativeMatchingMap [HasPullback (matchingMap W Y j) (matchingObjMap W j f)] :
    X.obj j ⟶ relativeMatchingObj W j f :=
  pullback.lift (f.app j) (matchingMap W X j) (by simp)

/-- The component of the relative matching map in `Y(j)` is `f.app j`. -/
@[reassoc (attr := simp)]
lemma relativeMatchingMap_fst [HasPullback (matchingMap W Y j) (matchingObjMap W j f)] :
    relativeMatchingMap W j f ≫ pullback.fst _ _ = f.app j :=
  pullback.lift_fst _ _ _

/-- The component of the relative matching map in `M_j X` is the matching map of `X`. -/
@[reassoc (attr := simp)]
lemma relativeMatchingMap_snd [HasPullback (matchingMap W Y j) (matchingObjMap W j f)] :
    relativeMatchingMap W j f ≫ pullback.snd _ _ = matchingMap W X j :=
  pullback.lift_snd _ _ _

variable {W j f} in
/-- The relative matching map is determined by its composites with the two legs of the
pullback. -/
lemma eq_relativeMatchingMap [HasPullback (matchingMap W Y j) (matchingObjMap W j f)]
    {g : X.obj j ⟶ relativeMatchingObj W j f} (h₁ : g ≫ pullback.fst _ _ = f.app j)
    (h₂ : g ≫ pullback.snd _ _ = matchingMap W X j) : g = relativeMatchingMap W j f :=
  pullback.hom_ext (by simp [h₁]) (by simp [h₂])

attribute [local instance] hasPullback_of_right_iso in
/-- If `f` induces an isomorphism on matching objects at `j`, for instance if every map of `W`
out of `j` is invertible, its relative matching map at `j` is isomorphic to `f.app j`. -/
@[expose, simps!]
noncomputable def arrowIsoRelativeMatchingMap [IsIso (matchingObjMap W j f)] :
    Arrow.mk (relativeMatchingMap W j f) ≅ Arrow.mk (f.app j) :=
  Arrow.isoMk (Iso.refl _) (asIso (pullback.fst _ _))

end Relative

variable (A) in
/-- The relative matching map at `j`, as a functor from arrows of diagrams to arrows. -/
@[expose]
noncomputable def relativeMatchingFunctor [HasPullbacks A]
    [HasLimitsOfShape (matchingIndex W j).FullSubcategory A] : Arrow (J ⥤ A) ⥤ Arrow A :=
  Comma.opFunctor (𝟭 (J ⥤ A)) (𝟭 (J ⥤ A)) ⋙
    (unopUnop (J ⥤ A) ⋙ evaluation (J ⥤ A) A).leibnizPullback.flip.obj
      (Arrow.mk (matchingNatTrans A W j))

/-- The arrow assigned to a natural transformation is its relative matching map. -/
@[simp]
lemma relativeMatchingFunctor_obj [HasPullbacks A]
    [HasLimitsOfShape (matchingIndex W j).FullSubcategory A] (f : Arrow (J ⥤ A)) :
    (relativeMatchingFunctor A W j).obj f = Arrow.mk (relativeMatchingMap W j f.hom) := (rfl)

@[simp]
lemma relativeMatchingFunctor_map_left [HasPullbacks A]
    [HasLimitsOfShape (matchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g) :
    ((relativeMatchingFunctor A W j).map φ).left = φ.left.app j := rfl

@[simp]
lemma relativeMatchingFunctor_map_right_fst [HasPullbacks A]
    [HasLimitsOfShape (matchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g) :
    ((relativeMatchingFunctor A W j).map φ).right ≫
        pullback.fst (matchingMap W g.right j) (matchingObjMap W j g.hom) =
      pullback.fst (matchingMap W f.right j) (matchingObjMap W j f.hom) ≫ φ.right.app j := by
  -- Unfolding the Leibniz pullback and mapArrowLeft identifies the right component
  -- with the lift chosen by ofHasPullback.
  apply IsPullback.lift_fst

/-- The fst formula for the relative matching functor followed by a morphism. -/
@[simp]
lemma relativeMatchingFunctor_map_right_fst_assoc [HasPullbacks A]
    [HasLimitsOfShape (matchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g)
    {Z : A} (h : g.right.obj j ⟶ Z) :
    ((relativeMatchingFunctor A W j).map φ).right ≫
        pullback.fst (matchingMap W g.right j) (matchingObjMap W j g.hom) ≫ h =
      pullback.fst (matchingMap W f.right j) (matchingObjMap W j f.hom) ≫ φ.right.app j ≫ h := by
  exact (Category.assoc _ _ h).symm.trans
    ((congrArg (· ≫ h) (relativeMatchingFunctor_map_right_fst W j φ)).trans
      (Category.assoc _ _ h))

@[simp]
lemma relativeMatchingFunctor_map_right_snd [HasPullbacks A]
    [HasLimitsOfShape (matchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g) :
    ((relativeMatchingFunctor A W j).map φ).right ≫
        pullback.snd (matchingMap W g.right j) (matchingObjMap W j g.hom) =
      pullback.snd (matchingMap W f.right j) (matchingObjMap W j f.hom) ≫
        matchingObjMap W j φ.left := by
  -- Unfolding the Leibniz pullback and mapArrowLeft identifies the right component
  -- with the lift chosen by ofHasPullback.
  apply IsPullback.lift_snd

/-- The snd formula for the relative matching functor followed by a morphism. -/
@[simp]
lemma relativeMatchingFunctor_map_right_snd_assoc [HasPullbacks A]
    [HasLimitsOfShape (matchingIndex W j).FullSubcategory A]
    {f g : Arrow (J ⥤ A)} (φ : f ⟶ g)
    {Z : A} (h : matchingObj W g.left j ⟶ Z) :
    ((relativeMatchingFunctor A W j).map φ).right ≫
        pullback.snd (matchingMap W g.right j) (matchingObjMap W j g.hom) ≫ h =
      pullback.snd (matchingMap W f.right j) (matchingObjMap W j f.hom) ≫
        matchingObjMap W j φ.left ≫ h := by
  exact (Category.assoc _ _ h).symm.trans
    ((congrArg (· ≫ h) (relativeMatchingFunctor_map_right_snd W j φ)).trans
      (Category.assoc _ _ h))

end Matching

end CategoryTheory.MorphismProperty
