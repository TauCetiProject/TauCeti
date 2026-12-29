/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.FromFunctor
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor

/-!
# Locally full semistrict monoidal restrictions

Select objects and 1-morphisms in a Gray monoid, closed under identities,
composition, the tensor unit, object tensor and both partial tensors. A selected
1-morphism has selected endpoints, and the closure laws only concern such 1-morphisms.
The locally induced bicategory retains every ambient 2-morphism between selected
1-morphisms. In particular, the tensorator and its inverse require no additional selection.

The selected 1-morphisms form the wide subcategory `WideSubcategory S.arrows` of the full
subcategory on the selected objects. The underlying bicategory and its strict, locally
fully faithful inclusion use `CategoryTheory.Functor.toBicategoryInductionData` of the
ordinary inclusion. Object and arrow predicates may both be proper; no braiding or
condition on 2-morphisms is imposed.

## References

* J. Baez, M. Neuchl, Higher-Dimensional Algebra I, §2.1, Lemmas 3–4.
* E. Riehl, Category Theory in Context, Definition 1.5.7 and Remark 1.5.8.
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal.LocallyFull

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SemistrictMonoidal B]

/-- Object and arrow predicates closed under the operations of a Gray monoid.
A selected arrow has selected endpoints, so a selection is determined by its objects and
its arrows between selected objects (`Selection.ext`), and the closure laws only concern
those arrows. There is deliberately no predicate on 2-morphisms. -/
structure Selection (B : Type u) [Bicategory.{w, v} B] [SemistrictMonoidal B] where
  /-- The selected ambient objects. -/
  object : ObjectProperty B
  /-- The selected ambient arrows. -/
  arrow : MorphismProperty B
  /-- A selected arrow has a selected source. -/
  source : ∀ {a b : B} {f : a ⟶ b}, arrow f → object a
  /-- A selected arrow has a selected target. -/
  target : ∀ {a b : B} {f : a ⟶ b}, arrow f → object b
  /-- Selected objects have selected identity arrows. -/
  identity : ∀ {a}, object a → arrow (𝟙 a)
  /-- Selected arrows are closed under composition. -/
  composition : ∀ {a b c : B} {f : a ⟶ b} {g : b ⟶ c},
    arrow f → arrow g → arrow (f ≫ g)
  /-- The tensor unit is selected. -/
  unit : object tensorUnit
  /-- Selected objects are closed under tensor. -/
  tensor : ∀ {a b : B}, object a → object b → object (a ⊠ b)
  /-- Left tensoring by a selected object preserves selected arrows. -/
  left : ∀ {a b c : B} {g : b ⟶ c}, object a → arrow g → arrow (tensorLeftMap a g)
  /-- Right tensoring by a selected object preserves selected arrows. -/
  right : ∀ {a b c : B} {f : a ⟶ b}, arrow f → object c → arrow (tensorRightMap f c)

namespace Selection

/-- A selection is determined by its objects and by its arrows between selected objects. -/
@[ext]
theorem ext {S T : Selection B} (hobject : S.object = T.object)
    (harrow : ∀ ⦃a b : B⦄ (f : a ⟶ b), S.object a → S.object b → (S.arrow f ↔ T.arrow f)) :
    S = T := by
  cases S with
  | mk P p ps pt =>
  cases T with
  | mk Q q qs qt =>
  cases hobject
  obtain rfl : p = q :=
    MorphismProperty.ext p q fun _ _ f ↦
      ⟨fun h ↦ (harrow f (ps h) (pt h)).1 h, fun h ↦ (harrow f (qs h) (qt h)).2 h⟩
  rfl

/-- The selection of the arrows satisfying a predicate between selected objects, from closure
laws that are only required among selected objects. Arrows with an unselected endpoint are
discarded. -/
def ofRelative (object : ObjectProperty B) (arrow : MorphismProperty B)
    (identity : ∀ {a}, object a → arrow (𝟙 a))
    (composition : ∀ {a b c : B} {f : a ⟶ b} {g : b ⟶ c}, object a → object b → object c →
      arrow f → arrow g → arrow (f ≫ g))
    (unit : object tensorUnit) (tensor : ∀ {a b : B}, object a → object b → object (a ⊠ b))
    (left : ∀ {a b c : B} {g : b ⟶ c}, object a → object b → object c →
      arrow g → arrow (tensorLeftMap a g))
    (right : ∀ {a b c : B} {f : a ⟶ b}, object a → object b → object c →
      arrow f → arrow (tensorRightMap f c)) :
    Selection B where
  object := object
  arrow := fun a b f ↦ object a ∧ object b ∧ arrow f
  source h := h.1
  target h := h.2.1
  identity ha := ⟨ha, ha, identity ha⟩
  composition hf hg := ⟨hf.1, hg.2.1, composition hf.1 hf.2.1 hg.2.1 hf.2.2 hg.2.2⟩
  unit := unit
  tensor := tensor
  left ha hg := ⟨tensor ha hg.1, tensor ha hg.2.1, left ha hg.1 hg.2.1 hg.2.2⟩
  right hf hc := ⟨tensor hf.1 hc, tensor hf.2.1 hc, right hf.1 hf.2.1 hc hf.2.2⟩

/-- The objects selected by `ofRelative` are the given ones. -/
@[simp]
theorem ofRelative_object {object : ObjectProperty B} {arrow : MorphismProperty B}
    {identity composition unit tensor left right} :
    (ofRelative object arrow identity composition unit tensor left right).object = object :=
  (rfl)

/-- An arrow is selected by `ofRelative` when its endpoints are selected objects and it
satisfies the predicate. -/
@[simp]
theorem ofRelative_arrow {object : ObjectProperty B} {arrow : MorphismProperty B}
    {identity composition unit tensor left right} {a b : B} (f : a ⟶ b) :
    (ofRelative object arrow identity composition unit tensor left right).arrow f ↔
      object a ∧ object b ∧ arrow f :=
  (Iff.rfl)

variable (S : Selection B)

/-- The selected arrows, as the inverse image of `S.arrow` along the inclusion of the full
subcategory of selected objects. The body is exposed so that membership of a morphism of the
wide subcategory is the ambient membership of its underlying arrow. -/
@[expose]
def arrows : MorphismProperty S.object.FullSubcategory := S.arrow.inverseImage S.object.ι

/-- A morphism of selected objects lies in `S.arrows` when its ambient arrow is selected. -/
@[simp]
theorem arrows_iff {X Y : S.object.FullSubcategory} (f : X ⟶ Y) :
    S.arrows f ↔ S.arrow f.hom :=
  Iff.rfl

instance : S.arrows.IsMultiplicative where
  id_mem X := S.identity X.property
  comp_mem _ _ hf hg := S.composition hf hg

end Selection

variable (S : Selection B)

/-- The ordinary inclusion of selected objects and arrows: the wide subcategory of selected
arrows in the full subcategory of selected objects. -/
@[expose]
def inclusion : WideSubcategory S.arrows ⥤ B :=
  wideSubcategoryInclusion S.arrows ⋙ S.object.ι

/-- The inclusion sends a selected object to its ambient object. -/
@[simp]
theorem inclusion_obj (X : WideSubcategory S.arrows) : (inclusion S).obj X = X.obj.obj :=
  rfl

/-- The inclusion sends a selected arrow to its ambient arrow. -/
@[simp]
theorem inclusion_map {X Y : WideSubcategory S.arrows} (f : X ⟶ Y) :
    (inclusion S).map f = f.hom.hom :=
  rfl

/-- The inclusion is faithful, as a composite of the inclusions of a wide and a full
subcategory. -/
instance : (inclusion S).Faithful :=
  inferInstanceAs (wideSubcategoryInclusion S.arrows ⋙ S.object.ι).Faithful

/-- The locally induced bicategory, with all ambient parallel 2-morphisms. -/
abbrev Obj := (inclusion S).toBicategoryInductionData.Obj

/-- The underlying strict, locally fully faithful inclusion. -/
abbrev strictInclusion := (inclusion S).inducedBicategoryStrictPseudofunctor

/-- Tensor of selected objects, used to state the private coherence lemmas below. The
canonical `tensorObj` of the instance inlines this body. -/
private def restrictedTensor (a b : Obj S) : Obj S :=
  ⟨⟨⟨a.obj.obj.obj ⊠ b.obj.obj.obj, S.tensor a.obj.obj.property b.obj.obj.property⟩⟩⟩

/-- The selected tensor unit, used to state the private coherence lemmas below. The canonical
`tensorUnit` of the instance inlines this body. -/
private def restrictedUnit : Obj S := ⟨⟨⟨tensorUnit, S.unit⟩⟩⟩

/-- Left tensoring of a selected arrow, used to state the private coherence lemmas below. The
canonical `tensorLeftMap` of the instance inlines this body. -/
private def restrictLeft (a : Obj S) {b c : Obj S} (g : b ⟶ c) :
    restrictedTensor S a b ⟶ restrictedTensor S a c :=
  ⟨ObjectProperty.homMk (tensorLeftMap a.obj.obj.obj g.hom.hom),
    S.left a.obj.obj.property g.property⟩

/-- Right tensoring of a selected arrow, used to state the private coherence lemmas below. The
canonical `tensorRightMap` of the instance inlines this body. -/
private def restrictRight {a b : Obj S} (f : a ⟶ b) (c : Obj S) :
    restrictedTensor S a c ⟶ restrictedTensor S b c :=
  ⟨ObjectProperty.homMk (tensorRightMap f.hom.hom c.obj.obj.obj),
    S.right f.property c.obj.obj.property⟩

/-- Left tensoring of any ambient 2-morphism at selected endpoints. -/
private def restrictLeft₂ (a : Obj S) {b c : Obj S} {g h : b ⟶ c} (η : g ⟶ h) :
    restrictLeft S a g ⟶ restrictLeft S a h :=
  InducedCategory.homMk (tensorLeftMap₂ a.obj.obj.obj η.hom)

/-- Right tensoring of any ambient 2-morphism at selected endpoints. -/
private def restrictRight₂ {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) (c : Obj S) :
    restrictRight S f c ⟶ restrictRight S g c :=
  InducedCategory.homMk (tensorRightMap₂ η.hom c.obj.obj.obj)

/-- The ambient exchange, including its inverse, at selected endpoints. -/
private def restrictedTensorator {a b c d : Obj S} (f : a ⟶ b) (g : c ⟶ d) :
    restrictLeft S a g ≫ restrictRight S f d ≅ restrictRight S f c ≫ restrictLeft S b g :=
  InducedCategory.isoMk (tensorator f.hom.hom g.hom.hom)

private theorem restrictLeft₂_hom (a : Obj S) {b c : Obj S} {g h : b ⟶ c} (η : g ⟶ h) :
    (restrictLeft₂ S a η).hom = tensorLeftMap₂ a.obj.obj.obj η.hom :=
  rfl

private theorem restrictRight₂_hom {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) (c : Obj S) :
    (restrictRight₂ S η c).hom = tensorRightMap₂ η.hom c.obj.obj.obj :=
  rfl

private theorem restrictedTensorator_hom_hom {a b c d : Obj S} (f : a ⟶ b) (g : c ⟶ d) :
    (restrictedTensorator S f g).hom.hom = (tensorator f.hom.hom g.hom.hom).hom :=
  rfl

private theorem cell_comp {a b : Obj S} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (η ≫ θ).hom = η.hom ≫ θ.hom :=
  rfl

private theorem cell_eqToHom {a b : Obj S} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).hom = eqToHom (congrArg (fun k : a ⟶ b ↦ k.hom.hom) h) := by
  subst h
  rfl

private theorem cell_whiskerLeft {a b c : Obj S} (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) : (f ◁ η).hom = f.hom.hom ◁ η.hom := by
  rw [BicategoryInductionData.whiskerLeft_hom]
  -- By `Functor.toBicategoryInductionData_mapMul` both comparisons are transports along
  -- `(inclusion S).map_comp`. Composition in the wide subcategory is ambient composition, so
  -- the conjugated whiskering is the ambient one.
  exact ((conj_eqToHom_iff_heq' (f.hom.hom ◁ η.hom) (f.hom.hom ◁ η.hom)
    ((inclusion S).map_comp f g) ((inclusion S).map_comp f h).symm).2 HEq.rfl).symm

private theorem cell_whiskerRight {a b c : Obj S} {f g : a ⟶ b}
    (η : f ⟶ g) (h : b ⟶ c) : (η ▷ h).hom = η.hom ▷ h.hom.hom := by
  rw [BicategoryInductionData.whiskerRight_hom]
  -- By `Functor.toBicategoryInductionData_mapMul` both comparisons are transports along
  -- `(inclusion S).map_comp`. Composition in the wide subcategory is ambient composition, so
  -- the conjugated whiskering is the ambient one.
  exact ((conj_eqToHom_iff_heq' (η.hom ▷ h.hom.hom) (η.hom ▷ h.hom.hom)
    ((inclusion S).map_comp f h) ((inclusion S).map_comp g h).symm).2 HEq.rfl).symm

private theorem arrow_ext {a b : Obj S} {f g : a ⟶ b} (h : f.hom.hom = g.hom.hom) : f = g :=
  (inclusion S).map_injective (X := a.obj) (Y := b.obj) h

private theorem obj_ext {a b : Obj S} (h : a.obj.obj.obj = b.obj.obj.obj) : a = b :=
  BicategoryInductionData.Obj.ext (WideSubcategory.ext (ObjectProperty.FullSubcategory.ext h))

private theorem reflectArrowHEq {a b c d : Obj S} (ea : a = c) (eb : b = d)
    (f : a ⟶ b) (g : c ⟶ d) (hf : f.hom.hom ≍ g.hom.hom) : f ≍ g := by
  cases ea
  cases eb
  exact heq_of_eq (arrow_ext S (eq_of_heq hf))

private theorem reflectCellHEq {a b c d : Obj S} (ea : a = c) (eb : b = d)
    {f g : a ⟶ b} {h i : c ⟶ d} (hf : f ≍ h) (hg : g ≍ i)
    (α : f ⟶ g) (β : h ⟶ i) (hh : α.hom ≍ β.hom) : α ≍ β := by
  cases ea
  cases eb
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact heq_of_eq (InducedCategory.hom_ext (eq_of_heq hh))

private theorem restrictedTensor_assoc (a b c : Obj S) :
    restrictedTensor S (restrictedTensor S a b) c =
      restrictedTensor S a (restrictedTensor S b c) :=
  obj_ext S (tensorObj_assoc a.obj.obj.obj b.obj.obj.obj c.obj.obj.obj)

private theorem restrictedUnit_left (a : Obj S) :
    restrictedTensor S (restrictedUnit S) a = a :=
  obj_ext S (tensorUnit_tensorObj a.obj.obj.obj)

private theorem restrictedUnit_right (a : Obj S) :
    restrictedTensor S a (restrictedUnit S) = a :=
  obj_ext S (tensorObj_tensorUnit a.obj.obj.obj)

private theorem restrictLeft_id (a b : Obj S) :
    restrictLeft S a (𝟙 b) = 𝟙 (restrictedTensor S a b) :=
  arrow_ext S (tensorLeftMap_id a.obj.obj.obj b.obj.obj.obj)

private theorem restrictLeft_comp (a : Obj S) {b c d : Obj S}
    (f : b ⟶ c) (g : c ⟶ d) :
    restrictLeft S a (f ≫ g) = restrictLeft S a f ≫ restrictLeft S a g :=
  arrow_ext S (tensorLeftMap_comp a.obj.obj.obj f.hom.hom g.hom.hom)

private theorem restrictRight_id (a b : Obj S) :
    restrictRight S (𝟙 a) b = 𝟙 (restrictedTensor S a b) :=
  arrow_ext S (tensorRightMap_id a.obj.obj.obj b.obj.obj.obj)

private theorem restrictRight_comp {a b c : Obj S} (f : a ⟶ b) (g : b ⟶ c)
    (d : Obj S) : restrictRight S (f ≫ g) d = restrictRight S f d ≫ restrictRight S g d :=
  arrow_ext S (tensorRightMap_comp f.hom.hom g.hom.hom d.obj.obj.obj)

private theorem restrictLeft_unit {a b : Obj S} (f : a ⟶ b) :
    restrictLeft S (restrictedUnit S) f ≍ f :=
  reflectArrowHEq S (restrictedUnit_left S a) (restrictedUnit_left S b) _ _
    (tensorLeftMap_tensorUnit f.hom.hom)

private theorem restrictRight_unit {a b : Obj S} (f : a ⟶ b) :
    restrictRight S f (restrictedUnit S) ≍ f :=
  reflectArrowHEq S (restrictedUnit_right S a) (restrictedUnit_right S b) _ _
    (tensorRightMap_tensorUnit f.hom.hom)

private theorem restrictLeft₂_unit {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) :
    restrictLeft₂ S (restrictedUnit S) η ≍ η :=
  reflectCellHEq S (restrictedUnit_left S a) (restrictedUnit_left S b)
    (restrictLeft_unit S f) (restrictLeft_unit S g) _ _
    (tensorLeftMap₂_tensorUnit η.hom)

private theorem restrictRight₂_unit {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) :
    restrictRight₂ S η (restrictedUnit S) ≍ η :=
  reflectCellHEq S (restrictedUnit_right S a) (restrictedUnit_right S b)
    (restrictRight_unit S f) (restrictRight_unit S g) _ _
    (tensorRightMap₂_tensorUnit η.hom)

private theorem restrictLeft_tensor (a b : Obj S) {c d : Obj S} (f : c ⟶ d) :
    restrictLeft S (restrictedTensor S a b) f ≍ restrictLeft S a (restrictLeft S b f) :=
  reflectArrowHEq S (restrictedTensor_assoc S a b c) (restrictedTensor_assoc S a b d) _ _
    (tensorLeftMap_tensorObj a.obj.obj.obj b.obj.obj.obj f.hom.hom)

private theorem restrictRight_tensor {a b : Obj S} (f : a ⟶ b) (c d : Obj S) :
    restrictRight S f (restrictedTensor S c d) ≍ restrictRight S (restrictRight S f c) d :=
  reflectArrowHEq S (restrictedTensor_assoc S a c d).symm
    (restrictedTensor_assoc S b c d).symm _ _
    (tensorRightMap_tensorObj f.hom.hom c.obj.obj.obj d.obj.obj.obj)

private theorem restrictLeft_right (a : Obj S) {b c : Obj S} (f : b ⟶ c) (d : Obj S) :
    restrictLeft S a (restrictRight S f d) ≍ restrictRight S (restrictLeft S a f) d :=
  reflectArrowHEq S (restrictedTensor_assoc S a b d).symm
    (restrictedTensor_assoc S a c d).symm _ _
    (tensorLeftMap_tensorRightMap a.obj.obj.obj f.hom.hom d.obj.obj.obj)

private theorem restrictLeft₂_tensor (a b : Obj S) {c d : Obj S} {f g : c ⟶ d}
    (η : f ⟶ g) :
    restrictLeft₂ S (restrictedTensor S a b) η ≍ restrictLeft₂ S a (restrictLeft₂ S b η) :=
  reflectCellHEq S (restrictedTensor_assoc S a b c) (restrictedTensor_assoc S a b d)
    (restrictLeft_tensor S a b f) (restrictLeft_tensor S a b g) _ _
    (tensorLeftMap₂_tensorObj a.obj.obj.obj b.obj.obj.obj η.hom)

private theorem restrictRight₂_tensor {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g)
    (c d : Obj S) :
    restrictRight₂ S η (restrictedTensor S c d) ≍ restrictRight₂ S (restrictRight₂ S η c) d :=
  reflectCellHEq S (restrictedTensor_assoc S a c d).symm
    (restrictedTensor_assoc S b c d).symm (restrictRight_tensor S f c d)
    (restrictRight_tensor S g c d) _ _
    (tensorRightMap₂_tensorObj η.hom c.obj.obj.obj d.obj.obj.obj)

private theorem restrictLeft₂_right₂ (a : Obj S) {b c : Obj S} {f g : b ⟶ c}
    (η : f ⟶ g) (d : Obj S) :
    restrictLeft₂ S a (restrictRight₂ S η d) ≍ restrictRight₂ S (restrictLeft₂ S a η) d :=
  reflectCellHEq S (restrictedTensor_assoc S a b d).symm
    (restrictedTensor_assoc S a c d).symm (restrictLeft_right S a f d)
    (restrictLeft_right S a g d) _ _
    (tensorLeftMap₂_tensorRightMap₂ a.obj.obj.obj η.hom d.obj.obj.obj)

private theorem restrictLeft₂_id (a : Obj S) {b c : Obj S} (f : b ⟶ c) :
    restrictLeft₂ S a (𝟙 f) = 𝟙 _ :=
  InducedCategory.hom_ext (tensorLeftMap₂_id a.obj.obj.obj f.hom.hom)

private theorem restrictLeft₂_comp (a : Obj S) {b c : Obj S} {f g h : b ⟶ c}
    (η : f ⟶ g) (θ : g ⟶ h) :
    restrictLeft₂ S a (η ≫ θ) = restrictLeft₂ S a η ≫ restrictLeft₂ S a θ :=
  InducedCategory.hom_ext (tensorLeftMap₂_comp a.obj.obj.obj η.hom θ.hom)

private theorem restrictRight₂_id {a b : Obj S} (f : a ⟶ b) (c : Obj S) :
    restrictRight₂ S (𝟙 f) c = 𝟙 _ :=
  InducedCategory.hom_ext (tensorRightMap₂_id f.hom.hom c.obj.obj.obj)

private theorem restrictRight₂_comp {a b : Obj S} {f g h : a ⟶ b}
    (η : f ⟶ g) (θ : g ⟶ h) (c : Obj S) :
    restrictRight₂ S (η ≫ θ) c = restrictRight₂ S η c ≫ restrictRight₂ S θ c :=
  InducedCategory.hom_ext (tensorRightMap₂_comp η.hom θ.hom c.obj.obj.obj)

private theorem restrictLeft₂_whiskerLeft (a : Obj S) {b c d : Obj S}
    (f : b ⟶ c) {g h : c ⟶ d} (η : g ⟶ h) :
    restrictLeft₂ S a (f ◁ η) = eqToHom (restrictLeft_comp S a f g) ≫
      restrictLeft S a f ◁ restrictLeft₂ S a η ≫ eqToHom (restrictLeft_comp S a f h).symm := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering and transport into the ambient
  -- category, then apply the ambient law.
  simp only [cell_comp, cell_eqToHom, cell_whiskerLeft, restrictLeft₂_hom]
  exact tensorLeftMap₂_whiskerLeft a.obj.obj.obj f.hom.hom η.hom

private theorem restrictLeft₂_whiskerRight (a : Obj S) {b c d : Obj S}
    {f g : b ⟶ c} (η : f ⟶ g) (h : c ⟶ d) :
    restrictLeft₂ S a (η ▷ h) = eqToHom (restrictLeft_comp S a f h) ≫
      restrictLeft₂ S a η ▷ restrictLeft S a h ≫ eqToHom (restrictLeft_comp S a g h).symm := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering and transport into the ambient
  -- category, then apply the ambient law.
  simp only [cell_comp, cell_eqToHom, cell_whiskerRight, restrictLeft₂_hom]
  exact tensorLeftMap₂_whiskerRight a.obj.obj.obj η.hom h.hom.hom

private theorem restrictRight₂_whiskerLeft {a b c : Obj S}
    (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) (d : Obj S) :
    restrictRight₂ S (f ◁ η) d = eqToHom (restrictRight_comp S f g d) ≫
      restrictRight S f d ◁ restrictRight₂ S η d ≫ eqToHom (restrictRight_comp S f h d).symm := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering and transport into the ambient
  -- category, then apply the ambient law.
  simp only [cell_comp, cell_eqToHom, cell_whiskerLeft, restrictRight₂_hom]
  exact tensorRightMap₂_whiskerLeft f.hom.hom η.hom d.obj.obj.obj

private theorem restrictRight₂_whiskerRight {a b c : Obj S}
    {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) (d : Obj S) :
    restrictRight₂ S (η ▷ h) d = eqToHom (restrictRight_comp S f h d) ≫
      restrictRight₂ S η d ▷ restrictRight S h d ≫ eqToHom (restrictRight_comp S g h d).symm := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering and transport into the ambient
  -- category, then apply the ambient law.
  simp only [cell_comp, cell_eqToHom, cell_whiskerRight, restrictRight₂_hom]
  exact tensorRightMap₂_whiskerRight η.hom h.hom.hom d.obj.obj.obj

private theorem restrictedTensorator_naturality_left {a b c d : Obj S}
    {f f' : a ⟶ b} (η : f ⟶ f') (g : c ⟶ d) :
    restrictLeft S a g ◁ restrictRight₂ S η d ≫ (restrictedTensorator S f' g).hom =
      (restrictedTensorator S f g).hom ≫ restrictRight₂ S η c ▷ restrictLeft S b g := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering and transport into the ambient
  -- category, then apply the ambient law.
  simp only [cell_comp, cell_whiskerLeft, cell_whiskerRight, restrictRight₂_hom,
    restrictedTensorator_hom_hom]
  exact tensorator_hom_naturality_left η.hom g.hom.hom

private theorem restrictedTensorator_naturality_right {a b c d : Obj S}
    (f : a ⟶ b) {g g' : c ⟶ d} (η : g ⟶ g') :
    restrictLeft₂ S a η ▷ restrictRight S f d ≫ (restrictedTensorator S f g').hom =
      (restrictedTensorator S f g).hom ≫ restrictRight S f c ◁ restrictLeft₂ S b η := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering and transport into the ambient
  -- category, then apply the ambient law.
  simp only [cell_comp, cell_whiskerLeft, cell_whiskerRight, restrictLeft₂_hom,
    restrictedTensorator_hom_hom]
  exact tensorator_hom_naturality_right f.hom.hom η.hom

private theorem cell_associator_hom {a b c d : Obj S}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).hom.hom = (α_ f.hom.hom g.hom.hom h.hom.hom).hom := by
  simp only [Strict.associator_eqToIso]
  exact InducedCategory.eqToHom_hom (Strict.assoc f g h)

private theorem cell_associator_inv {a b c d : Obj S}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (α_ f g h).inv.hom = (α_ f.hom.hom g.hom.hom h.hom.hom).inv := by
  simp only [Strict.associator_eqToIso]
  exact InducedCategory.eqToHom_hom (Strict.assoc f g h).symm

private theorem restrictedTensorator_comp_left {a b c a' b' : Obj S}
    (f₁ : a ⟶ b) (f₂ : b ⟶ c) (g : a' ⟶ b') :
    (restrictedTensorator S (f₁ ≫ f₂) g).hom =
      restrictLeft S a g ◁ eqToHom (restrictRight_comp S f₁ f₂ b') ≫
        (α_ _ _ _).inv ≫ (restrictedTensorator S f₁ g).hom ▷ restrictRight S f₂ b' ≫
          (α_ _ _ _).hom ≫ restrictRight S f₁ a' ◁ (restrictedTensorator S f₂ g).hom ≫
            (α_ _ _ _).inv ≫ eqToHom (restrictRight_comp S f₁ f₂ a').symm ▷
              restrictLeft S c g := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering, associator, transport and
  -- tensorator component into the ambient category, then apply the ambient coherence law.
  simp only [cell_comp, cell_eqToHom, cell_whiskerLeft, cell_whiskerRight, cell_associator_hom,
    cell_associator_inv, restrictedTensorator_hom_hom]
  exact tensorator_hom_comp_left f₁.hom.hom f₂.hom.hom g.hom.hom

private theorem restrictedTensorator_comp_right {a b a' b' c' : Obj S}
    (f : a ⟶ b) (g₁ : a' ⟶ b') (g₂ : b' ⟶ c') :
    (restrictedTensorator S f (g₁ ≫ g₂)).hom =
      eqToHom (restrictLeft_comp S a g₁ g₂) ▷ restrictRight S f c' ≫
        (α_ _ _ _).hom ≫ restrictLeft S a g₁ ◁ (restrictedTensorator S f g₂).hom ≫
          (α_ _ _ _).inv ≫ (restrictedTensorator S f g₁).hom ▷ restrictLeft S b g₂ ≫
            (α_ _ _ _).hom ≫ restrictRight S f a' ◁
              eqToHom (restrictLeft_comp S b g₁ g₂).symm := by
  apply InducedCategory.hom_ext
  -- Normalize every projection of a composite, whiskering, associator, transport and
  -- tensorator component into the ambient category, then apply the ambient coherence law.
  simp only [cell_comp, cell_eqToHom, cell_whiskerLeft, cell_whiskerRight, cell_associator_hom,
    cell_associator_inv, restrictedTensorator_hom_hom]
  exact tensorator_hom_comp_right f.hom.hom g₁.hom.hom g₂.hom.hom

private theorem restrictedTensorator_left (a : Obj S) {s t s' t' : Obj S}
    (f : s ⟶ t) (g : s' ⟶ t') :
    (restrictedTensorator S (restrictLeft S a f) g).hom ≍
      restrictLeft₂ S a (restrictedTensorator S f g).hom := by
  apply reflectCellHEq S (restrictedTensor_assoc S a s s') (restrictedTensor_assoc S a t t')
  · exact (heq_comp (restrictedTensor_assoc S a s s')
      (restrictedTensor_assoc S a s t') (restrictedTensor_assoc S a t t')
      (restrictLeft_tensor S a s g) (restrictLeft_right S a f t').symm).trans
        (heq_of_eq (restrictLeft_comp S a (restrictLeft S s g) (restrictRight S f t')).symm)
  · exact (heq_comp (restrictedTensor_assoc S a s s')
      (restrictedTensor_assoc S a t s') (restrictedTensor_assoc S a t t')
      (restrictLeft_right S a f s').symm (restrictLeft_tensor S a t g)).trans
        (heq_of_eq (restrictLeft_comp S a (restrictRight S f s') (restrictLeft S t g)).symm)
  · rw [restrictedTensorator_hom_hom, restrictLeft₂_hom, restrictedTensorator_hom_hom]
    exact tensorator_hom_tensorLeftMap a.obj.obj.obj f.hom.hom g.hom.hom

private theorem restrictedTensorator_middle {s t : Obj S} (f : s ⟶ t) (b : Obj S)
    {s' t' : Obj S} (g : s' ⟶ t') :
    (restrictedTensorator S (restrictRight S f b) g).hom ≍
      (restrictedTensorator S f (restrictLeft S b g)).hom := by
  apply reflectCellHEq S (restrictedTensor_assoc S s b s') (restrictedTensor_assoc S t b t')
  · exact heq_comp (restrictedTensor_assoc S s b s')
      (restrictedTensor_assoc S s b t') (restrictedTensor_assoc S t b t')
      (restrictLeft_tensor S s b g) (restrictRight_tensor S f b t').symm
  · exact heq_comp (restrictedTensor_assoc S s b s')
      (restrictedTensor_assoc S t b s') (restrictedTensor_assoc S t b t')
      (restrictRight_tensor S f b s').symm (restrictLeft_tensor S t b g)
  · rw [restrictedTensorator_hom_hom, restrictedTensorator_hom_hom]
    exact tensorator_hom_tensorRightMap_left f.hom.hom b.obj.obj.obj g.hom.hom

private theorem restrictedTensorator_right {s t s' t' : Obj S}
    (f : s ⟶ t) (g : s' ⟶ t') (b : Obj S) :
    (restrictedTensorator S f (restrictRight S g b)).hom ≍
      restrictRight₂ S (restrictedTensorator S f g).hom b := by
  apply reflectCellHEq S (restrictedTensor_assoc S s s' b).symm
    (restrictedTensor_assoc S t t' b).symm
  · exact (heq_comp (restrictedTensor_assoc S s s' b).symm
      (restrictedTensor_assoc S s t' b).symm (restrictedTensor_assoc S t t' b).symm
      (restrictLeft_right S s g b) (restrictRight_tensor S f t' b)).trans
        (heq_of_eq (restrictRight_comp S (restrictLeft S s g) (restrictRight S f t') b).symm)
  · exact (heq_comp (restrictedTensor_assoc S s s' b).symm
      (restrictedTensor_assoc S t s' b).symm (restrictedTensor_assoc S t t' b).symm
      (restrictRight_tensor S f s' b) (restrictLeft_right S t g b)).trans
        (heq_of_eq (restrictRight_comp S (restrictRight S f s') (restrictLeft S t g) b).symm)
  · rw [restrictedTensorator_hom_hom, restrictRight₂_hom, restrictedTensorator_hom_hom]
    exact tensorator_hom_tensorRightMap_right f.hom.hom g.hom.hom b.obj.obj.obj

/-- The selected objects and arrows inherit all semistrict monoidal coherence.
Every parallel ambient 2-morphism, including both exchange components, is retained. -/
instance : SemistrictMonoidal (Obj S) where
  toStrict := inferInstance
  -- The construction helpers are private; their bodies are inlined here so that the canonical
  -- semistrict fields, and hence the endpoints of the restricted 2-morphisms, compute directly.
  tensorObj a b :=
    ⟨⟨⟨a.obj.obj.obj ⊠ b.obj.obj.obj, S.tensor a.obj.obj.property b.obj.obj.property⟩⟩⟩
  tensorUnit := ⟨⟨⟨tensorUnit, S.unit⟩⟩⟩
  tensorLeftMap a {_ _} g := ⟨ObjectProperty.homMk (tensorLeftMap a.obj.obj.obj g.hom.hom),
    S.left a.obj.obj.property g.property⟩
  tensorRightMap {_ _} f c := ⟨ObjectProperty.homMk (tensorRightMap f.hom.hom c.obj.obj.obj),
    S.right f.property c.obj.obj.property⟩
  tensorLeftMap₂ a {_ _} {_ _} η := InducedCategory.homMk (tensorLeftMap₂ a.obj.obj.obj η.hom)
  tensorRightMap₂ {_ _} {_ _} η c := InducedCategory.homMk (tensorRightMap₂ η.hom c.obj.obj.obj)
  tensorator {_ _ _ _} f g := InducedCategory.isoMk (tensorator f.hom.hom g.hom.hom)
  tensorLeftMap₂_id := by exact restrictLeft₂_id S
  tensorLeftMap₂_comp := by exact restrictLeft₂_comp S
  tensorLeftMap_id := by exact restrictLeft_id S
  tensorLeftMap_comp := by exact restrictLeft_comp S
  tensorLeftMap₂_whiskerLeft := by exact restrictLeft₂_whiskerLeft S
  tensorLeftMap₂_whiskerRight := by exact restrictLeft₂_whiskerRight S
  tensorRightMap₂_id := by exact restrictRight₂_id S
  tensorRightMap₂_comp := by exact restrictRight₂_comp S
  tensorRightMap_id := by exact restrictRight_id S
  tensorRightMap_comp := by exact restrictRight_comp S
  tensorRightMap₂_whiskerLeft := by exact restrictRight₂_whiskerLeft S
  tensorRightMap₂_whiskerRight := by exact restrictRight₂_whiskerRight S
  tensorObj_assoc := by exact restrictedTensor_assoc S
  tensorUnit_tensorObj := by exact restrictedUnit_left S
  tensorObj_tensorUnit := by exact restrictedUnit_right S
  tensorLeftMap_tensorUnit := by exact restrictLeft_unit S
  tensorLeftMap₂_tensorUnit := by exact restrictLeft₂_unit S
  tensorRightMap_tensorUnit := by exact restrictRight_unit S
  tensorRightMap₂_tensorUnit := by exact restrictRight₂_unit S
  tensorLeftMap_tensorObj := by exact restrictLeft_tensor S
  tensorLeftMap₂_tensorObj := by exact restrictLeft₂_tensor S
  tensorLeftMap_tensorRightMap := by exact restrictLeft_right S
  tensorLeftMap₂_tensorRightMap₂ := by exact restrictLeft₂_right₂ S
  tensorRightMap_tensorObj := by exact restrictRight_tensor S
  tensorRightMap₂_tensorObj := by exact restrictRight₂_tensor S
  tensorator_hom_naturality_left := by exact restrictedTensorator_naturality_left S
  tensorator_hom_naturality_right := by exact restrictedTensorator_naturality_right S
  tensorator_hom_comp_left := by exact restrictedTensorator_comp_left S
  tensorator_hom_comp_right := by exact restrictedTensorator_comp_right S
  tensorator_hom_tensorLeftMap := by exact restrictedTensorator_left S
  tensorator_hom_tensorRightMap_left := by exact restrictedTensorator_middle S
  tensorator_hom_tensorRightMap_right := by exact restrictedTensorator_right S

private theorem strictInclusion_toPseudofunctor :
    (strictInclusion S).toPseudofunctor = (inclusion S).toBicategoryInductionData.inclusion :=
  Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor (inclusion S)

/-- The object tensor is the ambient tensor. -/
@[simp]
theorem tensorObj_obj_obj_obj (a b : Obj S) :
    (tensorObj a b).obj.obj.obj = a.obj.obj.obj ⊠ b.obj.obj.obj :=
  (rfl)

/-- The tensor unit is the ambient unit. -/
@[simp]
theorem tensorUnit_obj_obj_obj : (tensorUnit : Obj S).obj.obj.obj = (tensorUnit : B) :=
  (rfl)

/-- Left tensoring of a selected 1-morphism is the ambient left tensor. -/
@[simp]
theorem tensorLeftMap_hom_hom (a : Obj S) {b c : Obj S} (f : b ⟶ c) :
    (tensorLeftMap a f).hom.hom = tensorLeftMap a.obj.obj.obj f.hom.hom :=
  (rfl)

/-- Right tensoring of a selected 1-morphism is the ambient right tensor. -/
@[simp]
theorem tensorRightMap_hom_hom {a b : Obj S} (f : a ⟶ b) (c : Obj S) :
    (tensorRightMap f c).hom.hom = tensorRightMap f.hom.hom c.obj.obj.obj :=
  (rfl)

/-- Left tensoring of any 2-morphism is the ambient left tensor. -/
@[simp]
theorem tensorLeftMap₂_hom (a : Obj S) {b c : Obj S} {f g : b ⟶ c} (η : f ⟶ g) :
    (tensorLeftMap₂ a η).hom = tensorLeftMap₂ a.obj.obj.obj η.hom :=
  (rfl)

/-- Right tensoring of any 2-morphism is the ambient right tensor. -/
@[simp]
theorem tensorRightMap₂_hom {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) (c : Obj S) :
    (tensorRightMap₂ η c).hom = tensorRightMap₂ η.hom c.obj.obj.obj :=
  (rfl)

/-- The tensorator's forward component is the original ambient component. -/
@[simp]
theorem tensorator_hom_hom {a b c d : Obj S} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).hom.hom = (tensorator f.hom.hom g.hom.hom).hom :=
  (rfl)

/-- The tensorator's inverse component is the original ambient inverse. -/
@[simp]
theorem tensorator_inv_hom {a b c d : Obj S} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).inv.hom = (tensorator f.hom.hom g.hom.hom).inv :=
  (rfl)

/-- The strict inclusion forgets object membership. `simp` already proves this from
`Functor.inducedBicategoryStrictPseudofunctor_toPseudofunctor` and `inclusion_obj`. -/
theorem strictInclusion_obj (a : Obj S) : (strictInclusion S).obj a = a.obj.obj.obj := by
  rw [strictInclusion_toPseudofunctor, BicategoryInductionData.inclusion_obj,
    Functor.toBicategoryInductionData_obj, inclusion_obj]

/-- The strict inclusion forgets arrow membership, up to the equality of endpoints. -/
theorem strictInclusion_map {a b : Obj S} (f : a ⟶ b) :
    (strictInclusion S).map f ≍ f.hom.hom := by
  rw [strictInclusion_toPseudofunctor, BicategoryInductionData.inclusion_map,
    Functor.toBicategoryInductionData_map, inclusion_map]
  exact HEq.rfl

/-- The strict inclusion retains every ambient 2-morphism. -/
theorem strictInclusion_map₂ {a b : Obj S} {f g : a ⟶ b} (η : f ⟶ g) :
    (strictInclusion S).map₂ η ≍ η.hom := by
  rw [strictInclusion_toPseudofunctor, BicategoryInductionData.inclusion_map₂]
  exact HEq.rfl

/-- The strict inclusion is injective on 1-morphisms at each pair of endpoints. -/
theorem strictInclusion_map_injective (a b : Obj S) :
    Function.Injective ((strictInclusion S).map : (a ⟶ b) → _) :=
  Functor.inducedBicategoryStrictPseudofunctor_map_injective (inclusion S) a b

/-- The strict semistrict monoidal inclusion of the locally full restriction. -/
def monoidalInclusion : SemistrictMonoidalFunctor (Obj S) B where
  toStrictPseudofunctor := strictInclusion S
  obj_tensorObj a b := by
    rw [strictInclusion_obj, strictInclusion_obj, strictInclusion_obj, tensorObj_obj_obj_obj]
  obj_tensorUnit := by
    rw [strictInclusion_obj, tensorUnit_obj_obj_obj]
  map_tensorLeftMap a _ _ g := by
    -- The inclusion of `BicategoryInductionData` sends selected data to the underlying ambient
    -- data by `rfl` (its `inclusion_obj`, `inclusion_map` and `inclusion_map₂`), so after this
    -- rewrite both sides are the same ambient operation, only typed through the inclusion.
    rw [strictInclusion_toPseudofunctor]
    exact HEq.rfl
  map_tensorRightMap f b := by
    -- The inclusion of `BicategoryInductionData` sends selected data to the underlying ambient
    -- data by `rfl` (its `inclusion_obj`, `inclusion_map` and `inclusion_map₂`), so after this
    -- rewrite both sides are the same ambient operation, only typed through the inclusion.
    rw [strictInclusion_toPseudofunctor]
    exact HEq.rfl
  map₂_tensorLeftMap₂ a _ _ _ _ η := by
    -- The inclusion of `BicategoryInductionData` sends selected data to the underlying ambient
    -- data by `rfl` (its `inclusion_obj`, `inclusion_map` and `inclusion_map₂`), so after this
    -- rewrite both sides are the same ambient operation, only typed through the inclusion.
    rw [strictInclusion_toPseudofunctor]
    exact HEq.rfl
  map₂_tensorRightMap₂ η b := by
    -- The inclusion of `BicategoryInductionData` sends selected data to the underlying ambient
    -- data by `rfl` (its `inclusion_obj`, `inclusion_map` and `inclusion_map₂`), so after this
    -- rewrite both sides are the same ambient operation, only typed through the inclusion.
    rw [strictInclusion_toPseudofunctor]
    exact HEq.rfl
  map₂_tensorator_hom f g := by
    -- The inclusion of `BicategoryInductionData` sends selected data to the underlying ambient
    -- data by `rfl` (its `inclusion_obj`, `inclusion_map` and `inclusion_map₂`), so after this
    -- rewrite both sides are the same ambient operation, only typed through the inclusion.
    rw [strictInclusion_toPseudofunctor]
    exact HEq.rfl

/-- The monoidal inclusion retains the existing strict inclusion. -/
@[simp]
theorem monoidalInclusion_toStrictPseudofunctor :
    (monoidalInclusion S).toStrictPseudofunctor = strictInclusion S :=
  (rfl)

/-- The monoidal inclusion is full on each hom-category. -/
instance (a b : Obj S) : ((monoidalInclusion S).mapFunctor a b).Full := by
  rw [monoidalInclusion_toStrictPseudofunctor]
  infer_instance

/-- The monoidal inclusion is faithful on each hom-category. -/
instance (a b : Obj S) : ((monoidalInclusion S).mapFunctor a b).Faithful := by
  rw [monoidalInclusion_toStrictPseudofunctor]
  infer_instance

end TauCeti.SemistrictMonoidal.LocallyFull
