/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Data.Set.Prod

/-!
# Arrows of the category of elements as pairs of an arrow and a point

A functor `F : C ⥤ Type*` is an action of `C` on the family of fibers `F.obj x` over the objects
of `C`, with total space `F.Elements` and anchor `Functor.Elements.obj : F.Elements → C`. Its
category of elements `F.Elements` is the action category `C ⋉ F.Elements`, an action groupoid
when `C` is a groupoid. An arrow of
`F.Elements` from `z` is determined by its underlying arrow `g` of `C`, whose source is the
object under `z`, and by `z`: its target is the translate `g • z = F.map g z`
(`CategoryTheory.Functor.Elements.act`). So the total arrows of `F.Elements` are the fiber product
of the total arrows of `C` and the total space, along the source and the anchor
(`CategoryTheory.Functor.Elements.totalEquiv`), and the projection to `C` is bijective on the arrows
out of each object (`CategoryTheory.Functor.Elements.bijective_star_π`). This is the algebraic
description behind the topology of action categories of families in
`TauCeti.Topology.CategoryTheory.Elements.Basic`.

An element `x : F.obj X` such that every element of `F` is the image of `x` under a unique arrow
of `C` is initial in `F.Elements` (`CategoryTheory.Functor.Elements.isInitialOfExistsUnique`); for
instance the identity of `Z` for the corepresentable functor `Hom(Z, -)`
(`CategoryTheory.Functor.Elements.isInitialCoyonedaObj`). For a corepresentation of `F`, the
morphisms attached to the elements are compatible with the arrows of `F.Elements`
(`CategoryTheory.Functor.Elements.homEquiv_symm_val_comp_hom`).

A functor `F : C ⥤ D` with a transformation `W ⟶ F ⋙ V` induces a functor on the categories of
elements (`CategoryTheory.Functor.Elements.mapElementsAlong`). If `F` is fully faithful and the
transformation is an isomorphism, it is an equivalence onto the elements over the essential image of
`F` (`CategoryTheory.Functor.Elements.mapElementsAlongEquivalence`).

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.3.
-/

public section

universe v

namespace CategoryTheory

variable {C : Type*} [Category.{v} C]

namespace Functor.Elements

variable (F : C ⥤ Type*)

/-- The translate of a point `z` of the total space by an arrow `g` of `C` with source over `z`:
the action map `Γ₁ ×_{Γ₀} Z → Z` of the family. -/
def act (q : (Quiver.Total.left : Quiver.Total C → C).Pullback (Functor.Elements.obj (F := F))) :
    F.Elements :=
  .mk (F.map (eqToHom q.property.symm ≫ q.val.1.hom) q.val.2.val)

/-- The translate of a point by an arrow lies over the target of the arrow. -/
@[simp]
theorem act_obj
    (q : (Quiver.Total.left : Quiver.Total C → C).Pullback (Functor.Elements.obj (F := F))) :
    (act F q).obj = q.val.1.right := (rfl)

/-- The translate of a point `z` over `x` by an arrow `g : x ⟶ y` is `F.map g z`. -/
@[simp]
theorem act_mk {x y : C} (g : x ⟶ y) (z : F.obj x) :
    act F ⟨(⟨x, y, g⟩, .mk z), rfl⟩ = .mk (F.map g z) := by
  simp [act]

/-- The total arrows of the category of elements are the pairs of an arrow of `C` and a point
of the total space lying over its source. -/
def totalEquiv : Quiver.Total F.Elements ≃
    (Quiver.Total.left : Quiver.Total C → C).Pullback (Functor.Elements.obj (F := F)) where
  toFun a := ⟨(⟨a.left.obj, a.right.obj, a.hom.hom⟩, a.left), rfl⟩
  invFun q := ⟨q.val.2, act F q, homMk (eqToHom q.property.symm ≫ q.val.1.hom) rfl⟩
  left_inv := by
    rintro ⟨x, y, f⟩
    have hy : act F ⟨(⟨x.obj, y.obj, f.hom⟩, x), rfl⟩ = y := by
      obtain ⟨yv⟩ := y
      exact congrArg Functor.Elements.mk (by simpa using f.map_val)
    -- Generalize the target so that it can be identified with `y`.
    have key : ∀ (Y : F.Elements) (g : x ⟶ Y), Y = y → g.hom ≍ f.hom →
        (⟨x, Y, g⟩ : Quiver.Total F.Elements) = ⟨x, y, f⟩ := by
      rintro Y g rfl h
      rw [hom_ext (eq_of_heq h)]
    exact key _ _ hy (heq_of_eq (Category.id_comp _))
  right_inv := by
    rintro ⟨⟨⟨x, y, g⟩, z⟩, h⟩
    dsimp only at h
    subst h
    exact Subtype.ext (Prod.ext (Quiver.Total.ext rfl rfl (heq_of_eq (Category.id_comp _))) rfl)

/-- A total arrow corresponds to its underlying arrow of `C` and its source. -/
@[simp]
theorem totalEquiv_apply (a : Quiver.Total F.Elements) :
    totalEquiv F a = ⟨(⟨a.left.obj, a.right.obj, a.hom.hom⟩, a.left), rfl⟩ := (rfl)

/-- The source of the total arrow corresponding to `(g, z)` is `z`. -/
@[simp]
theorem totalEquiv_symm_apply_left
    (q : (Quiver.Total.left : Quiver.Total C → C).Pullback (Functor.Elements.obj (F := F))) :
    ((totalEquiv F).symm q).left = q.val.2 := (rfl)

/-- The target of the total arrow corresponding to `(g, z)` is the translate of `z` by `g`. -/
@[simp]
theorem totalEquiv_symm_apply_right
    (q : (Quiver.Total.left : Quiver.Total C → C).Pullback (Functor.Elements.obj (F := F))) :
    ((totalEquiv F).symm q).right = act F q := (rfl)

/-- The target of a total arrow of the category of elements is the translate of its source. -/
theorem act_totalEquiv (a : Quiver.Total F.Elements) : act F (totalEquiv F a) = a.right := by
  rw [← totalEquiv_symm_apply_right, Equiv.symm_apply_apply]

/-- **The projection of the category of elements is bijective on stars.** For every element `z` of
`F` over `x`, the arrows out of `z` are the arrows of `C` out of `x`. -/
theorem bijective_star_π (z : F.Elements) : Function.Bijective ((π F).toPrefunctor.star z) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun f ↦ ⟨⟨F.map f.2 z.val⟩, homMk f.2 rfl⟩, ?_, fun _ ↦ rfl⟩
  rintro ⟨y, f⟩
  -- Generalize the target so that it can be identified with `y`.
  have key : ∀ (y' : F.Elements) (f' : z ⟶ y'), y' = y → f'.hom ≍ f.hom →
      (⟨y', f'⟩ : Σ y, (z ⟶ y)) = ⟨y, f⟩ := by
    rintro y' f' rfl h
    rw [hom_ext (eq_of_heq h)]
  exact key _ _ (congrArg (Functor.Elements.mk (obj := y.obj)) f.map_val) HEq.rfl

section Initial

variable {F}

open Limits in
/-- An element `x : F.obj X` is initial in the category of elements of `F` when every element
of `F` is the image of `x` under a unique morphism. -/
noncomputable def isInitialOfExistsUnique {X : C} (x : F.obj X)
    (h : ∀ (U : C) (s : F.obj U), ∃! g : X ⟶ U, F.map g x = s) :
    IsInitial (F.elementsMk X x) :=
  IsInitial.ofUniqueHom
    (fun e ↦ ⟨(h e.obj e.val).exists.choose, (h e.obj e.val).exists.choose_spec⟩)
    (fun e f ↦ by
      apply Functor.Elements.hom_ext
      exact (h e.obj e.val).unique f.map_val (h e.obj e.val).exists.choose_spec)

open Limits in
/-- The arrow from the universal element of a corepresentation `h` of `F` to an element `e` is the
morphism that `h` attaches to `e`. -/
@[simp]
theorem isInitialOfCorepresentableBy_to_hom {X : C} (h : F.CorepresentableBy X) (e : F.Elements) :
    ((isInitialOfCorepresentableBy h).to e).hom = h.homEquiv.symm e.val :=
  congrArg Hom.hom ((isInitialOfCorepresentableBy h).hom_ext _
    (homMk (h.homEquiv.symm e.val) (by simp [← h.homEquiv_comp])))

/-- For a corepresentation `h` of `F` and an arrow `g : p ⟶ q` of elements, the morphism that `h`
attaches to `p`, followed by `g`, is the morphism that `h` attaches to `q`. -/
theorem homEquiv_symm_val_comp_hom {X : C} (h : F.CorepresentableBy X) {p q : F.Elements}
    (g : p ⟶ q) : h.homEquiv.symm p.val ≫ g.hom = h.homEquiv.symm q.val := by
  rw [h.homEquiv_symm_comp, g.map_val]

open Limits Opposite in
/-- The identity of `Z` is an initial element of the corepresentable functor `Hom(Z, -)`. This is
the analogue for `coyoneda` of Mathlib's
`CategoryTheory.Functor.Elements.isInitialShrinkCoyonedaObj`. -/
def isInitialCoyonedaObj (Z : C) : IsInitial ((coyoneda.obj (op Z)).elementsMk Z (𝟙 Z)) :=
  isInitialOfCorepresentableBy (Functor.CorepresentableBy.coyoneda (op Z))

open Opposite in
/-- The arrow from the identity of `Z` to an element `e` of `Hom(Z, -)` is `e` itself. -/
@[simp]
theorem isInitialCoyonedaObj_to_hom (Z : C) (e : (coyoneda.obj (op Z)).Elements) :
    ((isInitialCoyonedaObj Z).to e).hom = e.val :=
  isInitialOfCorepresentableBy_to_hom _ e

end Initial

section BaseChange

universe w

variable {D : Type*} [Category D] (K : D ⥤ C)

/-- The total space of the pulled-back family is the fiber product of the object map and
the original anchor. This uses the native precomposition functor on categories of elements. -/
def precompEquiv : (K ⋙ F).Elements ≃
    K.obj.Pullback (Functor.Elements.obj (F := F)) where
  toFun z := ⟨(z.obj, (precomp K F).obj z), rfl⟩
  invFun q := { obj := q.val.1, val := F.map (eqToHom q.property.symm) q.val.2.val }
  left_inv z := by
    cases z
    simp
  right_inv q := by
    obtain ⟨⟨d, @⟨c, z⟩⟩, h⟩ := q
    dsimp only at h
    subst c
    simp [precomp]

/-- The fiber-product coordinates of a point in a pulled-back family. -/
@[simp]
theorem precompEquiv_apply (z : (K ⋙ F).Elements) :
    precompEquiv F K z = ⟨(z.obj, (precomp K F).obj z), rfl⟩ := (rfl)

/-- The anchor of the point reconstructed from fiber-product coordinates. -/
@[simp]
theorem precompEquiv_symm_apply_obj (q : K.obj.Pullback (Functor.Elements.obj (F := F))) :
    ((precompEquiv F K).symm q).obj = q.val.1 := (rfl)

/-- The original point is recovered by forgetting the new base coordinate. -/
@[simp]
theorem precomp_obj_precompEquiv_symm (q : K.obj.Pullback (Functor.Elements.obj (F := F))) :
    (precomp K F).obj ((precompEquiv F K).symm q) = q.val.2 := by
  exact congrArg (fun p => p.val.2) ((precompEquiv F K).apply_symm_apply q)

end BaseChange

section BaseChange

universe w

variable {D : Type*} [Category* D]
variable {W : C ⥤ Type w} {V : D ⥤ Type w}

/-- A natural transformation to a weight restricted along `F` induces a functor
on the categories of elements over `F`. -/
-- The body is exposed because the statement of `Functor.actionCategoryToElements_map_hom` needs the
-- values on objects by definition.
@[expose]
def mapElementsAlong (F : C ⥤ D) (α : W ⟶ F ⋙ V) : W.Elements ⥤ V.Elements :=
  α.mapElements ⋙ Functor.Elements.precomp F V

/-- A stage element is sent to its image under the weight transformation. -/
@[simp]
theorem mapElementsAlong_obj (F : C ⥤ D) (α : W ⟶ F ⋙ V) (a : W.Elements) :
    (mapElementsAlong F α).obj a = V.elementsMk (F.obj a.obj) (α.app a.obj a.val) := by
  unfold mapElementsAlong
  rfl

/-- The induced functor of elements projects to the base functor on arrows. -/
@[simp]
theorem mapElementsAlong_map_hom (F : C ⥤ D) (α : W ⟶ F ⋙ V) {a b : W.Elements}
    (f : a ⟶ b) :
    eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α a)).symm ≫
      ((mapElementsAlong F α).map f).hom ≫
      eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α b)) = F.map f.hom := by
  unfold mapElementsAlong
  -- The defining composite has the required base objects. Both transports are identities.
  change 𝟙 _ ≫ F.map f.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Mapping along a base functor commutes with the projection from elements to objects. -/
def mapElementsAlongProjectionIso (F : C ⥤ D) (α : W ⟶ F ⋙ V) :
    mapElementsAlong F α ⋙ π V ≅ π W ⋙ F :=
  NatIso.ofComponents (fun a ↦ eqToIso (congrArg Elements.obj (mapElementsAlong_obj F α a)))
    (fun {a b} f ↦ by
      have h := mapElementsAlong_map_hom F α f
      -- The naturality square is the transported equality of underlying arrows.
      apply (cancel_epi (eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α a)).symm)).mp
      change eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α a)).symm ≫
          ((mapElementsAlong F α).map f).hom ≫
          eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α b)) =
        eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α a)).symm ≫
          eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α a)) ≫ F.map f.hom
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact h)

/-- The projection comparison is induced by the object equation on elements. -/
@[simp]
theorem mapElementsAlongProjectionIso_hom_app (F : C ⥤ D) (α : W ⟶ F ⋙ V)
    (a : W.Elements) :
    (mapElementsAlongProjectionIso F α).hom.app a =
      eqToHom (congrArg Elements.obj (mapElementsAlong_obj F α a)) := by
  unfold mapElementsAlongProjectionIso
  rfl

variable (F : C ⥤ D) (α : W ⟶ F ⋙ V)

/-- The induced functor of elements is faithful if the base functor is faithful. -/
instance faithful_mapElementsAlong [F.Faithful] : (mapElementsAlong F α).Faithful where
  map_injective h := hom_ext (F.map_injective (congrArg (fun f ↦ f.hom) h))

/-- The induced functor of elements is full if the base functor is full and the weight
transformation is injective. -/
instance full_mapElementsAlong [F.Full] [∀ X, Mono (α.app X)] : (mapElementsAlong F α).Full where
  map_surjective {a b} f := by
    obtain ⟨g, hg⟩ := F.map_surjective f.hom
    refine ⟨homMk g (injective_of_mono (α.app b.obj) ?_), hom_ext hg⟩
    rw [NatTrans.naturality_apply, Functor.comp_map, hg]
    exact f.map_val

/-- If the weight transformation is surjective, the essential image of the induced functor of
elements consists of the elements over the essential image of the base functor. -/
@[simp]
theorem essImage_mapElementsAlong [∀ X, Epi (α.app X)] :
    (mapElementsAlong F α).essImage = F.essImage.inverseImage (π V) := by
  ext e
  refine ⟨fun ⟨a, ⟨i⟩⟩ ↦ ⟨a.obj, ⟨(π V).mapIso i⟩⟩, fun ⟨X, ⟨i⟩⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := surjective_of_epi (α.app X) (V.map i.inv e.val)
  exact ⟨W.elementsMk X x, ⟨isoMk i ((congrArg (V.map i.hom) hx).trans
    (V.map_inv_hom'_apply i e.val))⟩⟩

/-- For a fully faithful functor `F` and an isomorphism `W ≅ F ⋙ V`, the elements of `W` are
equivalent to the elements of `V` over the essential image of `F`. -/
noncomputable def mapElementsAlongEquivalence [F.Full] [F.Faithful] [IsIso α] :
    W.Elements ≌ (F.essImage.inverseImage (π V)).FullSubcategory :=
  (mapElementsAlong F α).toEssImage.asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr (essImage_mapElementsAlong F α))

/-- The functor of `mapElementsAlongEquivalence` is `mapElementsAlong`. -/
@[simp]
theorem mapElementsAlongEquivalence_functor [F.Full] [F.Faithful] [IsIso α] :
    (mapElementsAlongEquivalence F α).functor =
      (F.essImage.inverseImage (π V)).lift (mapElementsAlong F α)
        (fun a ↦ F.obj_mem_essImage a.obj) :=
  (rfl)

end BaseChange

universe w

/-- The category of elements of a weight whose values are all singletons is the base category. -/
theorem _root_.CategoryTheory.Functor.isEquivalence_elementsπ
    (W : C ⥤ Type w) [∀ c, Nonempty (W.obj c)]
    [∀ c, Subsingleton (W.obj c)] : (π W).IsEquivalence where
  full := ⟨fun f ↦ ⟨homMk f (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun c ↦ ⟨W.elementsMk c (Classical.arbitrary _), ⟨Iso.refl _⟩⟩⟩

/-- The category of elements of the constant weight at a point is the base category. -/
instance : (π ((Functor.const C).obj PUnit.{w + 1})).IsEquivalence :=
  have (c : C) : Nonempty (((Functor.const C).obj PUnit.{w + 1}).obj c) := ⟨PUnit.unit⟩
  have (c : C) : Subsingleton (((Functor.const C).obj PUnit.{w + 1}).obj c) :=
    inferInstanceAs (Subsingleton PUnit)
  isEquivalence_elementsπ _

end Functor.Elements

end CategoryTheory
