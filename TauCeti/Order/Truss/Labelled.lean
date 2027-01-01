/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.TBord
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Order.Atoms

/-!
# Labelled 1-trusses and labelled bordisms

A `C`-labelled 1-truss is a 1-truss `T` with a labelling functor `L : T ⥤ C` on the face order.
For a bordism `R` from `T` to `S` the *collage* `T ⊕_R S` is the partial order on the
disjoint union that restricts to the face orders of `T` and of `S`, with `inl a ≤ inr b` exactly
when `R a b`, and with no relation from `S` to `T`. A labelled bordism is a bordism together with a
functor on the collage that restricts to the two labellings.

For a pair related by a composite with a finite middle 1-truss, the intermediate elements form a
nonempty frame interval whose consecutive elements are face-comparable. This makes labelled
composition well-defined. The category of labelled coordinate 1-trusses is `TauCeti.LBord C`.
There is a forgetful functor to `TBord`. Postcomposing the labels with a functor is functorial.

## Main definitions

* `OneTruss.Collage`: the collage of a relation.
* `OneTruss.LabelledBordism`: compatible cross-label morphisms on a bordism, inducing
  a functor on its collage.
* `OneTruss.LabelledBordism.ofNatTrans`: label the face relation by a natural transformation
  between labellings of the same 1-truss.
* `TauCeti.LBord`: the category of labelled coordinate 1-trusses and labelled bordisms.
* `LBord.forget`: the forgetful functor `LBord C ⥤ TBord`.
* `LBord.mapLabels`: change of labels along a functor.

For a preorder of labels, `LBord.toAllBordisms_obj_bijective` and `LBord.exists_forget_map_eq_iff`,
together with the `Faithful` instance for `LBord.toAllBordisms`, show that `LBord C` is a wide
subcategory of all bordisms.
Natural transformations between functors of label categories induce `LBord.mapLabelsNatTrans`,
and natural isomorphisms between them induce `LBord.mapLabelsNatIso`.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Definitions 2.130, 2.132, 2.134 and 2.136, Lemma 2.135, Definition 2.139 and Terminology 2.140.
-/

public section

namespace TauCeti

open CategoryTheory

universe v u

namespace OneTruss

variable {T : Type*} {S : Type*} {U : Type*}

/-! ### The collage of a relation -/

/-- The **collage** of a relation `R` from `T` to `S`: the disjoint union `T ⊕ S`, with `T` on the
left and `S` on the right, carrying the partial order of `OneTruss.Collage.partialOrder` when `R`
is a bordism. -/
@[ext] structure Collage (R : T → S → Prop) where
  /-- The underlying element of the disjoint union. -/
  val : T ⊕ S

namespace Collage

variable {R : T → S → Prop}

/-- The left inclusion of the collage. -/
@[expose] def inl (a : T) : Collage R := ⟨.inl a⟩

/-- The right inclusion of the collage. -/
@[expose] def inr (b : S) : Collage R := ⟨.inr b⟩

/-- The left inclusion into the collage is injective. -/
lemma inl_injective : Function.Injective (inl (R := R) (T := T) (S := S)) :=
  fun _ _ h => Sum.inl.inj (congrArg val h)

/-- The right inclusion into the collage is injective. -/
lemma inr_injective : Function.Injective (inr (R := R) (T := T) (S := S)) :=
  fun _ _ h => Sum.inr.inj (congrArg val h)

/-- Two elements of the left summand are equal in the collage exactly when they are equal. -/
@[simp] lemma inl_inj {a a' : T} : inl (R := R) a = inl a' ↔ a = a' :=
  ⟨fun h => inl_injective h, fun h => h ▸ rfl⟩

/-- Two elements of the right summand are equal in the collage exactly when they are equal. -/
@[simp] lemma inr_inj {b b' : S} : inr (R := R) b = inr b' ↔ b = b' :=
  ⟨fun h => inr_injective h, fun h => h ▸ rfl⟩

/-- An element of the left summand differs from every element of the right summand. -/
@[simp] lemma inl_ne_inr (a : T) (b : S) : inl (R := R) a ≠ inr b :=
  fun h => Sum.inl_ne_inr (congrArg val h)

/-- An element of the right summand differs from every element of the left summand. -/
@[simp] lemma inr_ne_inl (b : S) (a : T) : inr (R := R) b ≠ inl a :=
  fun h => Sum.inr_ne_inl (congrArg val h)

/-- Every element of the collage is on the left or on the right. -/
lemma eq_inl_or_inr (x : Collage R) : (∃ a, x = inl a) ∨ ∃ b, x = inr b := by
  cases x with
  | mk v =>
    cases v with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩

section LE

variable [LE T] [LE S]

/-- The order of the collage: each summand keeps its order, `inl a ≤ inr b` if and only if
`R a b`, and nothing on the right is below something on the left. -/
@[expose] protected def le (x y : Collage R) : Prop :=
  match x.val, y.val with
  | .inl a, .inl a' => a ≤ a'
  | .inr b, .inr b' => b ≤ b'
  | .inl a, .inr b => R a b
  | .inr _, .inl _ => False

instance : LE (Collage R) := ⟨Collage.le⟩

-- These three order equivalences reduce the defining cases of `Collage.le`.
/-- The collage order restricts to the given comparison on the left summand. -/
@[simp] lemma inl_le_inl {a a' : T} : inl (R := R) a ≤ inl a' ↔ a ≤ a' := Iff.rfl

/-- The collage order restricts to the given comparison on the right summand. -/
@[simp] lemma inr_le_inr {b b' : S} : inr (R := R) b ≤ inr b' ↔ b ≤ b' := Iff.rfl

/-- A left element is below a right element exactly when the relation connects them. -/
@[simp] lemma inl_le_inr {a : T} {b : S} : inl (R := R) a ≤ inr b ↔ R a b := Iff.rfl

/-- No element of the right summand is below an element of the left summand. -/
@[simp] lemma not_inr_le_inl {b : S} {a : T} : ¬ inr (R := R) b ≤ inl a := id

end LE

variable [PartialOrder T] [PartialOrder S]

variable {t : OneTruss T} {s : OneTruss S}

/-- The collage of a bordism is a partial order. -/
@[expose, reducible] def partialOrder (h : t.IsBordism s R) : PartialOrder (Collage R) where
  le := Collage.le
  le_refl x := by
    cases x with
    | mk v =>
      cases v with
      | inl _ => exact le_rfl
      | inr _ => exact le_rfl
  le_trans x y z hxy hyz := by
    -- On each summand, `Collage.le` reduces to the face order, `R`, or `False`.
    rcases x with ⟨x | x⟩ <;> rcases y with ⟨y | y⟩ <;> rcases z with ⟨z | z⟩ <;>
      first
      | exact hyz.elim
      | exact hxy.elim
      | exact le_trans hxy hyz
      | exact h.mono hxy hyz le_rfl
      | exact h.mono le_rfl hxy hyz
  le_antisymm x y hxy hyx := by
    -- Mixed summands force a right-to-left comparison, which reduces to `False`.
    rcases x with ⟨x | x⟩ <;> rcases y with ⟨y | y⟩
    · exact congrArg (fun w => (⟨Sum.inl w⟩ : Collage R)) (le_antisymm hxy hyx)
    · exact hyx.elim
    · exact hxy.elim
    · exact congrArg (fun w => (⟨Sum.inr w⟩ : Collage R)) (le_antisymm hxy hyx)
  -- Use the defining strict-order formula so that the coherence field holds definitionally.
  lt x y := x ≤ y ∧ ¬ y ≤ x
  lt_iff_le_not_ge _ _ := Iff.rfl

end Collage

variable [PartialOrder T] [PartialOrder S] [PartialOrder U]
variable {t : OneTruss T} {s : OneTruss S} {u : OneTruss U}
variable {R : T → S → Prop} {R' : S → U → Prop}

/-! ### Labelled bordisms -/

variable {C : Type u} [Category.{v} C]

/-- The category structure on the collage of a bordism. -/
@[expose, reducible] def Collage.category (h : t.IsBordism s R) : Category (Collage R) :=
  letI := Collage.partialOrder h
  Preorder.smallCategory _

/-- A **labelled bordism** from `(T, L)` to `(S, L')`: a bordism `R` together with a morphism
`L a ⟶ L' b` for every pair related by `R`, compatible with the face maps of the source labelling
`L` and the target labelling `L'` into the category `C`. Here `t` and `s` are the 1-trusses on
`T` and `S`. The associated functor on the collage is
`OneTruss.LabelledBordism.collageFunctor`. -/
structure LabelledBordism (t : OneTruss T) (s : OneTruss S) (L : T ⥤ C) (L' : S ⥤ C)
    (R : T → S → Prop) where
  /-- The underlying relation is a bordism. -/
  isBordism : t.IsBordism s R
  /-- The morphism of labels attached to a related pair. -/
  mapRel : ∀ ⦃a : T⦄ ⦃b : S⦄, R a b → (L.obj a ⟶ L'.obj b)
  /-- Compatibility with face maps of the source. -/
  map_left : ∀ ⦃a a' : T⦄ ⦃b : S⦄ (ha : a ≤ a') (hR : R a' b),
    L.map (homOfLE ha) ≫ mapRel hR = mapRel (isBordism.mono ha hR le_rfl)
  /-- Compatibility with face maps of the target. -/
  map_right : ∀ ⦃a : T⦄ ⦃b b' : S⦄ (hR : R a b) (hb : b ≤ b'),
    mapRel hR ≫ L'.map (homOfLE hb) = mapRel (isBordism.mono le_rfl hR hb)

namespace LabelledBordism

variable {L : T ⥤ C} {L' : S ⥤ C}

/-- The object assignment using the source and target labels of the bordism. -/
@[expose] def collageObj (_F : LabelledBordism t s L L' R) (x : Collage R) : C :=
  match x.val with
  | .inl a => L.obj a
  | .inr b => L'.obj b

/-- The collage labelling sends a left element to its source label. -/
@[simp] lemma collageObj_inl (F : LabelledBordism t s L L' R) (a : T) :
    F.collageObj (Collage.inl a) = L.obj a :=
  (rfl)

/-- The collage labelling sends a right element to its target label. -/
@[simp] lemma collageObj_inr (F : LabelledBordism t s L L' R) (b : S) :
    F.collageObj (Collage.inr b) = L'.obj b :=
  (rfl)

/-- The morphism of the collage labelling attached to an inequality. -/
def collageMap (F : LabelledBordism t s L L' R) {x y : Collage R}
    (hxy : (Collage.partialOrder F.isBordism).le x y) :
    F.collageObj x ⟶ F.collageObj y :=
  match x, y, hxy with
  | ⟨.inl _⟩, ⟨.inl _⟩, ha => L.map (homOfLE ha)
  | ⟨.inr _⟩, ⟨.inr _⟩, hb => L'.map (homOfLE hb)
  | ⟨.inl _⟩, ⟨.inr _⟩, hR => F.mapRel hR
  | ⟨.inr _⟩, ⟨.inl _⟩, h => h.elim

/-- On two left elements, the collage labelling applies the source labelling. -/
@[simp] lemma collageMap_inl_inl (F : LabelledBordism t s L L' R) {a a' : T}
    (ha : (Collage.partialOrder F.isBordism).le (Collage.inl a) (Collage.inl a')) :
    F.collageMap ha = L.map (homOfLE ha) :=
  (rfl)

/-- On two right elements, the collage labelling applies the target labelling. -/
@[simp] lemma collageMap_inr_inr (F : LabelledBordism t s L L' R) {b b' : S}
    (hb : (Collage.partialOrder F.isBordism).le (Collage.inr b) (Collage.inr b')) :
    F.collageMap hb = L'.map (homOfLE hb) :=
  (rfl)

/-- From a left element to a right element, the collage labelling is the cross label morphism. -/
@[simp] lemma collageMap_inl_inr (F : LabelledBordism t s L L' R) {a : T} {b : S}
    (hR : (Collage.partialOrder F.isBordism).le (Collage.inl a) (Collage.inr b)) :
    F.collageMap hR = F.mapRel hR :=
  (rfl)

/-- The collage labelling of a labelled bordism. -/
@[expose] def collageFunctor (F : LabelledBordism t s L L' R) :
    @Functor (Collage R) (Collage.category F.isBordism) C _ :=
  letI := Collage.partialOrder F.isBordism
  letI := Collage.category F.isBordism
  { obj := F.collageObj
    map := fun f => F.collageMap (leOfHom f)
    map_id := fun x => by
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := x.eq_inl_or_inr
      · simp only [collageMap_inl_inl]
        exact L.map_id a
      · simp only [collageMap_inr_inr]
        exact L'.map_id b
    map_comp := fun {x y z} f g => by
      have hf := leOfHom f
      have hg := leOfHom g
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := x.eq_inl_or_inr
      · obtain ⟨a', rfl⟩ | ⟨b, rfl⟩ := y.eq_inl_or_inr
        · obtain ⟨a'', rfl⟩ | ⟨b, rfl⟩ := z.eq_inl_or_inr
          · simp only [collageMap_inl_inl]
            exact L.map_comp (homOfLE _) (homOfLE _)
          · simp only [collageMap_inl_inl, collageMap_inl_inr]
            exact (F.map_left (Collage.inl_le_inl.1 hf) (Collage.inl_le_inr.1 hg)).symm
        · obtain ⟨a'', rfl⟩ | ⟨b', rfl⟩ := z.eq_inl_or_inr
          · exact (Collage.not_inr_le_inl hg).elim
          · simp only [collageMap_inl_inr, collageMap_inr_inr]
            exact (F.map_right (Collage.inl_le_inr.1 hf) (Collage.inr_le_inr.1 hg)).symm
      · obtain ⟨a, rfl⟩ | ⟨b', rfl⟩ := y.eq_inl_or_inr
        · exact (Collage.not_inr_le_inl hf).elim
        · obtain ⟨a, rfl⟩ | ⟨b'', rfl⟩ := z.eq_inl_or_inr
          · exact (Collage.not_inr_le_inl hg).elim
          · simp only [collageMap_inr_inr]
            exact L'.map_comp (homOfLE _) (homOfLE _) }

/-- The collage labelling restricts to the source labelling on left objects. -/
@[simp] lemma collageFunctor_obj_inl (F : LabelledBordism t s L L' R) (a : T) :
    letI := Collage.category F.isBordism
    F.collageFunctor.obj (Collage.inl a) = L.obj a :=
  (rfl)

/-- The collage labelling restricts to the target labelling on right objects. -/
@[simp] lemma collageFunctor_obj_inr (F : LabelledBordism t s L L' R) (b : S) :
    letI := Collage.category F.isBordism
    F.collageFunctor.obj (Collage.inr b) = L'.obj b :=
  (rfl)

/-- The collage labelling acts as the source labelling on left-left morphisms. -/
@[simp] lemma collageFunctor_map_inl_inl (F : LabelledBordism t s L L' R) {a a' : T} :
    letI := Collage.partialOrder F.isBordism
    letI := Collage.category F.isBordism
    ∀ f : (Collage.inl a : Collage R) ⟶ Collage.inl a',
      F.collageFunctor.map f =
        L.map (homOfLE ((Collage.inl_le_inl (a := a) (a' := a')).1 f.le)) :=
  fun _ => (rfl)

/-- The collage labelling acts as the target labelling on right-right morphisms. -/
@[simp] lemma collageFunctor_map_inr_inr (F : LabelledBordism t s L L' R) {b b' : S} :
    letI := Collage.partialOrder F.isBordism
    letI := Collage.category F.isBordism
    ∀ f : (Collage.inr b : Collage R) ⟶ Collage.inr b',
      F.collageFunctor.map f =
        L'.map (homOfLE ((Collage.inr_le_inr (b := b) (b' := b')).1 f.le)) :=
  fun _ => (rfl)

/-- The collage labelling acts as the cross label morphism on left-right morphisms. -/
@[simp] lemma collageFunctor_map_inl_inr (F : LabelledBordism t s L L' R) {a : T} {b : S} :
    letI := Collage.partialOrder F.isBordism
    letI := Collage.category F.isBordism
    ∀ f : (Collage.inl a : Collage R) ⟶ Collage.inr b,
      F.collageFunctor.map f = F.mapRel ((Collage.inl_le_inr (a := a) (b := b)).1 f.le) :=
  fun _ => (rfl)

end LabelledBordism

/-- The inclusion of the source into the collage of a bordism, as a functor. -/
@[expose] def Collage.inlFunctor (h : t.IsBordism s R) :
    @Functor T _ (Collage R) (Collage.category h) :=
  letI := Collage.partialOrder h
  letI := Collage.category h
  Monotone.functor (f := (Collage.inl : T → Collage R)) fun _ _ hab => Collage.inl_le_inl.2 hab

/-- The inclusion of the target into the collage of a bordism, as a functor. -/
@[expose] def Collage.inrFunctor (h : t.IsBordism s R) :
    @Functor S _ (Collage R) (Collage.category h) :=
  letI := Collage.partialOrder h
  letI := Collage.category h
  Monotone.functor (f := (Collage.inr : S → Collage R)) fun _ _ hab => Collage.inr_le_inr.2 hab

/-- The source inclusion sends an element to its left copy in the collage. -/
@[simp] lemma Collage.inlFunctor_obj (h : t.IsBordism s R) (a : T) :
    letI := Collage.category h
    (inlFunctor h).obj a = inl a :=
  (rfl)

/-- The target inclusion sends an element to its right copy in the collage. -/
@[simp] lemma Collage.inrFunctor_obj (h : t.IsBordism s R) (b : S) :
    letI := Collage.category h
    (inrFunctor h).obj b = inr b :=
  (rfl)

/-- The source inclusion sends a face morphism to the corresponding left collage morphism. -/
@[simp] lemma Collage.inlFunctor_map (h : t.IsBordism s R) {a a' : T} (f : a ⟶ a') :
    letI := Collage.partialOrder h
    letI := Collage.category h
    (inlFunctor h).map f =
      homOfLE (x := (inl a : Collage R)) (y := inl a') (inl_le_inl.2 f.le) :=
  (rfl)

/-- The target inclusion sends a face morphism to the corresponding right collage morphism. -/
@[simp] lemma Collage.inrFunctor_map (h : t.IsBordism s R) {b b' : S} (f : b ⟶ b') :
    letI := Collage.partialOrder h
    letI := Collage.category h
    (inrFunctor h).map f =
      homOfLE (x := (inr b : Collage R)) (y := inr b') (inr_le_inr.2 f.le) :=
  (rfl)

namespace LabelledBordism

variable {L : T ⥤ C} {L' : S ⥤ C}

/-- The collage functor restricts to the labelling of the source. -/
@[simp] lemma inlFunctor_comp_collageFunctor (F : LabelledBordism t s L L' R) :
    letI := Collage.category F.isBordism
    Collage.inlFunctor F.isBordism ⋙ F.collageFunctor = L := by
  let := Collage.partialOrder F.isBordism
  let := Collage.category F.isBordism
  refine Functor.hext (fun a => ?_) (fun a a' f => ?_)
  · simp only [Functor.comp_obj, Collage.inlFunctor_obj, collageFunctor_obj_inl]
  · -- The left inclusion and collage object projections give the endpoints of `L.map f`.
    apply heq_of_eq
    rw [Functor.comp_map]
    exact (congrArg (fun g => F.collageFunctor.map g)
      (Collage.inlFunctor_map F.isBordism f)).trans
      ((collageFunctor_map_inl_inl F _).trans
        (congrArg (fun g => L.map g) (Subsingleton.elim _ _)))

/-- The collage functor restricts to the labelling of the target. -/
@[simp] lemma inrFunctor_comp_collageFunctor (F : LabelledBordism t s L L' R) :
    letI := Collage.category F.isBordism
    Collage.inrFunctor F.isBordism ⋙ F.collageFunctor = L' := by
  let := Collage.partialOrder F.isBordism
  let := Collage.category F.isBordism
  refine Functor.hext (fun b => ?_) (fun b b' f => ?_)
  · simp only [Functor.comp_obj, Collage.inrFunctor_obj, collageFunctor_obj_inr]
  · -- The right inclusion and collage object projections give the endpoints of `L'.map f`.
    apply heq_of_eq
    rw [Functor.comp_map]
    exact (congrArg (fun g => F.collageFunctor.map g)
      (Collage.inrFunctor_map F.isBordism f)).trans
      ((collageFunctor_map_inr_inr F _).trans
        (congrArg (fun g => L'.map g) (Subsingleton.elim _ _)))

/-- The labelled bordism induced by a functor on the collage of a bordism, whose source and target
labellings are its restrictions along `Collage.inlFunctor` and `Collage.inrFunctor`. -/
def ofCollageFunctor (h : t.IsBordism s R)
    (F : @Functor (Collage R) (Collage.category h) C _) :
    letI := Collage.category h
    t.LabelledBordism s (Collage.inlFunctor h ⋙ F) (Collage.inrFunctor h ⋙ F) R :=
  letI := Collage.partialOrder h
  letI := Collage.category h
  { isBordism := h
    mapRel := fun {a b} hR =>
      F.map (homOfLE (x := (Collage.inl a : Collage R)) (y := Collage.inr b) hR)
    -- Unfolding `Functor.comp` and the left and right inclusion functors reduces
    -- each restriction map to `F.map` of the corresponding face morphism.
    map_left := fun {_} {_} {_} _ _ => (F.map_comp _ _).symm
    map_right := fun {_} {_} {_} _ _ => (F.map_comp _ _).symm }

/-- The labelled bordism induced by a functor on the collage sends a related pair to the image of
the corresponding cross morphism. -/
@[simp] lemma ofCollageFunctor_mapRel (h : t.IsBordism s R)
    (F : @Functor (Collage R) (Collage.category h) C _) {a : T} {b : S} (hR : R a b) :
    letI := Collage.partialOrder h
    letI := Collage.category h
    (ofCollageFunctor h F).mapRel hR =
      F.map (homOfLE (x := (Collage.inl a : Collage R)) (y := Collage.inr b) hR) :=
  (rfl)

/-- The collage functor of the labelled bordism induced by `F` is `F`. -/
@[simp] lemma collageFunctor_ofCollageFunctor (h : t.IsBordism s R)
    (F : @Functor (Collage R) (Collage.category h) C _) :
    letI := Collage.category h
    (ofCollageFunctor h F).collageFunctor = F := by
  let := Collage.partialOrder h
  let := Collage.category h
  refine @Functor.hext (Collage R) (Collage.category h) C _ _ _ ?_ ?_
  · intro x
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := x.eq_inl_or_inr
    · simp only [collageFunctor_obj_inl, Functor.comp_obj, Collage.inlFunctor_obj]
    · simp only [collageFunctor_obj_inr, Functor.comp_obj, Collage.inrFunctor_obj]
  · intro x y f
    -- On each summand, the collage object projections and inclusion functors
    -- reduce the endpoints to those of `F.map f`, so heterogeneous equality becomes equality.
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := x.eq_inl_or_inr <;>
      obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := y.eq_inl_or_inr
    · apply heq_of_eq
      rw [collageFunctor_map_inl_inl, Functor.comp_map, Collage.inlFunctor_map]
      exact congrArg (fun g => F.map g) (Subsingleton.elim _ _)
    · apply heq_of_eq
      rw [collageFunctor_map_inl_inr, ofCollageFunctor_mapRel]
      exact congrArg (fun g => F.map g) (Subsingleton.elim _ _)
    · exact (Collage.not_inr_le_inl
        (@leOfHom (Collage R) (Collage.partialOrder h).toPreorder _ _ f)).elim
    · apply heq_of_eq
      rw [collageFunctor_map_inr_inr, Functor.comp_map, Collage.inrFunctor_map]
      exact congrArg (fun g => F.map g) (Subsingleton.elim _ _)

/-- The labelled bordism induced by the collage functor of `F` has the same label morphisms
as `F`. -/
lemma ofCollageFunctor_collageFunctor_mapRel (F : LabelledBordism t s L L' R)
    {a : T} {b : S} (hR : R a b) :
    (ofCollageFunctor F.isBordism F.collageFunctor).mapRel hR = F.mapRel hR :=
  (rfl)

end LabelledBordism

/-- A natural transformation between two labellings of a nonempty 1-truss labels its face relation.
A cross morphism follows the source labelling and then the transformation at the target face. -/
def LabelledBordism.ofNatTrans [Nonempty T] (t : OneTruss T) {M M' : T ⥤ C} (α : M ⟶ M') :
    t.LabelledBordism t M M' (· ≤ ·) where
  isBordism := t.isBordism_le
  mapRel {_ b} h := M.map (homOfLE h) ≫ α.app b
  map_left {_ _} {_} ha hR := by
    rw [← Category.assoc, ← M.map_comp, homOfLE_comp]
  map_right {_} {_ _} hR hb := by
    rw [Category.assoc, ← α.naturality, ← Category.assoc, ← M.map_comp, homOfLE_comp]

/-- On a nonempty 1-truss, the cross label is the source labelling applied to `a ≤ b`,
followed by `α.app b`. -/
@[simp] lemma LabelledBordism.ofNatTrans_mapRel [Nonempty T] (t : OneTruss T) {M M' : T ⥤ C}
    (α : M ⟶ M') {a b : T} (h : a ≤ b) :
    (LabelledBordism.ofNatTrans t α).mapRel h = M.map (homOfLE h) ≫ α.app b :=
  (rfl)

/-- On a nonempty 1-truss, the identity labelled bordism comes from the identity transformation
of the labelling. -/
def LabelledBordism.id [Nonempty T] (t : OneTruss T) (L : T ⥤ C) :
    LabelledBordism t t L L (· ≤ ·) :=
  LabelledBordism.ofNatTrans t (𝟙 L)

/-- On a nonempty 1-truss, the identity labelled bordism is labelled by the given functor. -/
@[simp] lemma LabelledBordism.id_mapRel [Nonempty T] (t : OneTruss T) (L : T ⥤ C) {a b : T}
    (h : a ≤ b) : (LabelledBordism.id t L).mapRel h = L.map (homOfLE h) := by
  simp only [LabelledBordism.id, ofNatTrans_mapRel, NatTrans.id_app, Category.comp_id]

/-! ### Composition of labelled bordisms -/

variable {L : T ⥤ C} {L' : S ⥤ C} {L'' : U ⥤ C}

private lemma LabelledBordism.mapRel_comp_eq_of_le
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    {b b' : S} (hb : b ∈ compFiber R R' a c) (hb' : b' ∈ compFiber R R' a c)
    (hle : b ≤ b') :
    F.mapRel (mem_compFiber.1 hb).1 ≫ F'.mapRel (mem_compFiber.1 hb).2 =
      F.mapRel (mem_compFiber.1 hb').1 ≫ F'.mapRel (mem_compFiber.1 hb').2 := by
  have h₁ : F.mapRel (mem_compFiber.1 hb).1 ≫ L'.map (homOfLE hle) =
      F.mapRel (mem_compFiber.1 hb').1 := F.map_right (mem_compFiber.1 hb).1 hle
  have h₂ : L'.map (homOfLE hle) ≫ F'.mapRel (mem_compFiber.1 hb').2 =
      F'.mapRel (mem_compFiber.1 hb).2 := F'.map_left hle (mem_compFiber.1 hb').2
  rw [← h₁, Category.assoc, h₂]

/-- Consecutive elements of a composite fiber give the same composite label morphism. -/
private lemma LabelledBordism.mapRel_comp_eq_of_covBy
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    {b b' : S} (hb : b ∈ compFiber R R' a c) (hb' : b' ∈ compFiber R R' a c)
    (hcov : s.toFrame b ⋖ s.toFrame b' ∨ s.toFrame b' ⋖ s.toFrame b) :
    F.mapRel (mem_compFiber.1 hb).1 ≫ F'.mapRel (mem_compFiber.1 hb).2 =
      F.mapRel (mem_compFiber.1 hb').1 ≫ F'.mapRel (mem_compFiber.1 hb').2 := by
  rcases (s.lt_or_lt_iff_covBy.2 hcov) with hlt | hlt
  · exact F.mapRel_comp_eq_of_le F' hb hb' hlt.le
  · exact (F.mapRel_comp_eq_of_le F' hb' hb hlt.le).symm

/-- If `b` is frame-below `b'` in a composite fiber, the composite labels agree. -/
private lemma LabelledBordism.mapRel_comp_eq_of_toFrame_le [Finite S]
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    {b : S} (hb : b ∈ compFiber R R' a c) {b' : S} (hb' : b' ∈ compFiber R R' a c)
    (hle : s.toFrame b ≤ s.toFrame b') :
    F.mapRel (mem_compFiber.1 hb).1 ≫ F'.mapRel (mem_compFiber.1 hb).2 =
      F.mapRel (mem_compFiber.1 hb').1 ≫ F'.mapRel (mem_compFiber.1 hb').2 := by
  revert hb' hle
  refine WellFounded.induction
    (C := fun b' => ∀ hb' : b' ∈ compFiber R R' a c, s.toFrame b ≤ s.toFrame b' →
      F.mapRel (mem_compFiber.1 hb).1 ≫ F'.mapRel (mem_compFiber.1 hb).2 =
        F.mapRel (mem_compFiber.1 hb').1 ≫ F'.mapRel (mem_compFiber.1 hb').2)
    (InvImage.wf s.toFrame (wellFounded_lt (α := s.Frame))) b' ?_
  intro b₁ ih hb₁mem hle₁
  rcases hle₁.eq_or_lt with heq | hlt
  · obtain rfl := s.toFrame.injective heq
    rfl
  · obtain ⟨y, hley, hcov⟩ := exists_le_covBy_of_lt hlt
    obtain ⟨b'', hb''eq⟩ := s.toFrame.surjective y
    have hb'' : b'' ∈ compFiber R R' a c :=
      F.isBordism.mem_compFiber_of_toFrame_le_of_toFrame_le F'.isBordism hb hb₁mem
        (hb''eq ▸ hley) (hb''eq ▸ hcov.le)
    have hlt'' : s.toFrame b'' < s.toFrame b₁ := hb''eq ▸ hcov.lt
    exact (ih b'' hlt'' hb'' (hb''eq ▸ hley)).trans
      (F.mapRel_comp_eq_of_covBy F' hb'' hb₁mem (Or.inl (hb''eq ▸ hcov)))

/-- With a finite middle 1-truss, the composite label morphism is independent of the
intermediate element. -/
lemma LabelledBordism.mapRel_comp_indep [Finite S]
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    {b b' : S} (hb : b ∈ compFiber R R' a c) (hb' : b' ∈ compFiber R R' a c) :
    F.mapRel (mem_compFiber.1 hb).1 ≫ F'.mapRel (mem_compFiber.1 hb).2 =
      F.mapRel (mem_compFiber.1 hb').1 ≫ F'.mapRel (mem_compFiber.1 hb').2 := by
  rcases le_total (s.toFrame b) (s.toFrame b') with hle | hle
  · exact F.mapRel_comp_eq_of_toFrame_le F' hb hb' hle
  · exact (F.mapRel_comp_eq_of_toFrame_le F' hb' hb hle).symm

/-- **Composition of labelled bordisms with a finite middle 1-truss.** Compose the two label
morphisms through any intermediate element. -/
noncomputable def LabelledBordism.comp [Finite S]
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') :
    t.LabelledBordism u L L'' (Relation.Comp R R') where
  isBordism := F.isBordism.comp F'.isBordism
  mapRel {_ _} h :=
    F.mapRel (Classical.choose_spec h).1 ≫ F'.mapRel (Classical.choose_spec h).2
  map_left {a a' c} ha h := by
    have hb := Classical.choose_spec h
    have hcomp : Relation.Comp R R' a c :=
      ⟨Classical.choose h, F.isBordism.mono ha hb.1 le_rfl, hb.2⟩
    have hL := F.mapRel_comp_indep F' (a := a) (c := c)
      (mem_compFiber.2 ⟨F.isBordism.mono ha hb.1 le_rfl, hb.2⟩)
      (mem_compFiber.2 (Classical.choose_spec hcomp))
    -- `hL` replaces the composite chosen for `hcomp` by the composite through the original
    -- intermediate element.
    -- `change` unfolds the chosen composite morphisms, which are not rewritten by `rw`.
    change L.map (homOfLE ha) ≫
        (F.mapRel (Classical.choose_spec h).1 ≫ F'.mapRel (Classical.choose_spec h).2) =
      F.mapRel (Classical.choose_spec hcomp).1 ≫ F'.mapRel (Classical.choose_spec hcomp).2
    rw [← hL, ← Category.assoc, F.map_left]
  map_right {a c c'} h hc := by
    have hb := Classical.choose_spec h
    have hcomp : Relation.Comp R R' a c' :=
      ⟨Classical.choose h, hb.1, F'.isBordism.mono le_rfl hb.2 hc⟩
    have hR := F.mapRel_comp_indep F' (a := a) (c := c')
      (mem_compFiber.2 ⟨hb.1, F'.isBordism.mono le_rfl hb.2 hc⟩)
      (mem_compFiber.2 (Classical.choose_spec hcomp))
    -- `hR` replaces the composite chosen for `hcomp` by the composite through the original
    -- intermediate element. `change` unfolds the chosen composite morphisms, which are not
    -- rewritten by `rw`.
    change (F.mapRel (Classical.choose_spec h).1 ≫ F'.mapRel (Classical.choose_spec h).2) ≫
        L''.map (homOfLE hc) =
      F.mapRel (Classical.choose_spec hcomp).1 ≫ F'.mapRel (Classical.choose_spec hcomp).2
    rw [← hR, Category.assoc, F'.map_right]

/-- With a finite middle 1-truss, composition on labels is given by the two label morphisms
through any intermediate element. -/
lemma LabelledBordism.comp_mapRel [Finite S]
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    (h : Relation.Comp R R' a c) {b : S} (hb : R a b) (hb' : R' b c) :
    (F.comp F').mapRel h = F.mapRel hb ≫ F'.mapRel hb' :=
  F.mapRel_comp_indep F' (mem_compFiber.2 (Classical.choose_spec h)) (mem_compFiber.2 ⟨hb, hb'⟩)

/-- Labelled bordisms with the same underlying relation are equal when their label morphisms
agree. -/
@[ext] lemma LabelledBordism.ext {F G : t.LabelledBordism s L L' R}
    (h : ∀ ⦃a : T⦄ ⦃b : S⦄ (hR : R a b), F.mapRel hR = G.mapRel hR) : F = G := by
  cases F
  cases G
  congr
  funext a b hR
  exact h hR

/-- Precomposition with the identity on the nonempty finite source does not change the label
morphism, for witnesses in the composition and in the original relation. -/
lemma LabelledBordism.id_comp_mapRel [Nonempty T] [Finite T]
    (F : t.LabelledBordism s L L' R) {a : T} {b : S}
    (h : Relation.Comp (· ≤ ·) R a b) (hR : R a b) :
    ((LabelledBordism.id t L).comp F).mapRel h = F.mapRel hR := by
  obtain ⟨a', ha, ha'⟩ := (show Relation.Comp (· ≤ ·) R a b from h)
  refine (LabelledBordism.comp_mapRel (LabelledBordism.id t L) F h ha ha').trans ?_
  simpa only [id_mapRel] using F.map_left ha ha'

/-- Postcomposition with the identity on the nonempty finite target does not change the label
morphism, for witnesses in the composition and in the original relation. -/
lemma LabelledBordism.comp_id_mapRel [Nonempty S] [Finite S]
    (F : t.LabelledBordism s L L' R) {a : T} {b : S}
    (h : Relation.Comp R (· ≤ ·) a b) (hR : R a b) :
    (F.comp (LabelledBordism.id s L')).mapRel h = F.mapRel hR := by
  obtain ⟨b', hb, hb'⟩ := (show Relation.Comp R (· ≤ ·) a b from h)
  refine (LabelledBordism.comp_mapRel F (LabelledBordism.id s L') h hb hb').trans ?_
  simpa only [id_mapRel] using F.map_right hb hb'

/-- For three composable labelled bordisms with finite intermediate 1-trusses, the two
associations of the composite give the same label morphism for the supplied witnesses. -/
lemma LabelledBordism.comp_assoc_mapRel [Finite S] [Finite U] {V : Type*}
    [PartialOrder V] {v : OneTruss V} {L''' : V ⥤ C} {R'' : U → V → Prop}
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R')
    (F'' : u.LabelledBordism v L'' L''' R'') {a : T} {d : V}
    (hL : Relation.Comp (Relation.Comp R R') R'' a d)
    (hR : Relation.Comp R (Relation.Comp R' R'') a d) :
    ((F.comp F').comp F'').mapRel hL = (F.comp (F'.comp F'')).mapRel hR := by
  obtain ⟨c, hc, hc'⟩ := (show Relation.Comp (Relation.Comp R R') R'' a d from hL)
  obtain ⟨b, hb, hb'⟩ := (show Relation.Comp R R' a c from hc)
  have hmid : Relation.Comp R' R'' b d := ⟨c, hb', hc'⟩
  calc ((F.comp F').comp F'').mapRel hL
      = (F.comp F').mapRel hc ≫ F''.mapRel hc' :=
        LabelledBordism.comp_mapRel (F.comp F') F'' hL hc hc'
    _ = (F.mapRel hb ≫ F'.mapRel hb') ≫ F''.mapRel hc' := by
        rw [LabelledBordism.comp_mapRel F F' hc hb hb']
    _ = F.mapRel hb ≫ F'.mapRel hb' ≫ F''.mapRel hc' := Category.assoc _ _ _
    _ = F.mapRel hb ≫ (F'.comp F'').mapRel hmid := by
        rw [LabelledBordism.comp_mapRel F' F'' hmid hb' hc']
    _ = (F.comp (F'.comp F'')).mapRel hR :=
        (LabelledBordism.comp_mapRel F (F'.comp F'') hR hb hmid).symm

end OneTruss

open CategoryTheory OneTruss

/-- A **`C`-labelled coordinate 1-truss**: a nonempty coordinate 1-truss in `TBord` together with a
functor from its face order to the category `C` of labels. Its morphisms are labelled bordisms. -/
@[ext] structure LBord (C : Type u) [Category.{v} C] where
  /-- The underlying coordinate 1-truss. -/
  toTBord : TBord
  /-- The labelling of the face order. -/
  label : toTBord.Carrier ⥤ C

namespace LBord

variable {C : Type u} [Category.{v} C]

/-- The coordinate 1-truss underlying a labelled object. -/
noncomputable abbrev truss (X : LBord C) : OneTruss X.toTBord.Carrier := X.toTBord.truss

/-- A morphism of labelled coordinate 1-trusses: a labelled bordism. -/
structure Hom (X Y : LBord C) where
  /-- The underlying relation. -/
  rel : X.toTBord.Carrier → Y.toTBord.Carrier → Prop
  /-- The relation is a labelled bordism. -/
  labelled : X.truss.LabelledBordism Y.truss X.label Y.label rel

private lemma hom_ext_aux {X Y : LBord C} {f g : Hom X Y} (hrel : Hom.rel f = Hom.rel g)
    (hmap : ∀ ⦃a⦄ ⦃b⦄ (h : Hom.rel f a b),
      (Hom.labelled f).mapRel h = (Hom.labelled g).mapRel (hrel ▸ h)) : f = g := by
  cases f
  cases g
  cases hrel
  congr
  exact LabelledBordism.ext hmap

/-- **The category `LBord C` of labelled 1-trusses and labelled bordisms.** -/
noncomputable instance : Category (LBord C) where
  Hom := Hom
  id X := ⟨(· ≤ ·), LabelledBordism.id X.truss X.label⟩
  comp f g := ⟨Relation.Comp f.rel g.rel, f.labelled.comp g.labelled⟩
  id_comp := fun {_ _} f => by
    exact hom_ext_aux f.labelled.isBordism.le_comp fun _ _ h =>
      LabelledBordism.id_comp_mapRel f.labelled h (f.labelled.isBordism.le_comp ▸ h)
  comp_id := fun {_ _} f => by
    exact hom_ext_aux f.labelled.isBordism.comp_le fun _ _ h =>
      LabelledBordism.comp_id_mapRel f.labelled h (f.labelled.isBordism.comp_le ▸ h)
  assoc := fun {_ _ _ _} f g h => by
    exact hom_ext_aux Relation.comp_assoc fun _ _ hr =>
      LabelledBordism.comp_assoc_mapRel f.labelled g.labelled h.labelled hr
        (Relation.comp_assoc ▸ hr)

/-- Morphisms of `LBord C` are equal when their relations and label morphisms agree. -/
@[ext (iff := false)] lemma hom_ext {X Y : LBord C} {f g : X ⟶ Y} (hrel : Hom.rel f = Hom.rel g)
    (hmap : ∀ ⦃a⦄ ⦃b⦄ (h : Hom.rel f a b),
      (Hom.labelled f).mapRel h = (Hom.labelled g).mapRel (hrel ▸ h)) : f = g :=
  hom_ext_aux hrel hmap

/-- With labels in a thin category, a labelled bordism is determined by its relation. -/
lemma hom_ext_of_isThin [Quiver.IsThin C] {X Y : LBord C} {f g : X ⟶ Y}
    (h : Hom.rel f = Hom.rel g) : f = g :=
  hom_ext h fun _ _ _ => Subsingleton.elim _ _

variable {X Y Z : LBord C}

/-- The underlying relation of the identity on a labelled 1-truss is its face order. -/
@[simp] lemma id_rel (X : LBord C) : Hom.rel (𝟙 X) = (· ≤ ·) := (rfl)

/-- The identity of a labelled 1-truss is labelled by the given functor. -/
@[simp]
lemma id_labelled (X : LBord C) : Hom.labelled (𝟙 X) = LabelledBordism.id X.truss X.label := (rfl)

/-- Composition in `LBord C` is relational composition. -/
@[simp]
lemma comp_rel (f : X ⟶ Y) (g : Y ⟶ Z) : Hom.rel (f ≫ g) = Relation.Comp (Hom.rel f) (Hom.rel g) :=
  (rfl)

/-- Composition of labelled bordisms is the labelled composite. -/
@[simp] lemma comp_labelled (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.labelled (f ≫ g) = (Hom.labelled f).comp (Hom.labelled g) :=
  (rfl)

/-- The forgetful functor `LBord C ⥤ TBord`. -/
@[expose] def forget : LBord C ⥤ TBord where
  obj X := X.toTBord
  map f := ⟨Hom.rel f, Hom.labelled f |>.isBordism⟩
  map_id X := TBord.hom_ext (by
    -- Reduce the relation projection of the `map` field before rewriting the identities.
    change Hom.rel (𝟙 X) = _
    rw [id_rel, TBord.id_rel])
  map_comp f g := TBord.hom_ext (by
    -- Reduce the relation projection of the `map` field before rewriting composition.
    change Hom.rel (f ≫ g) = _
    rw [comp_rel, TBord.comp_rel])

/-- Forgetting labels keeps the underlying coordinate 1-truss. -/
@[simp] lemma forget_obj (X : LBord C) : forget.obj X = X.toTBord := (rfl)

/-- Forgetting labels keeps the underlying relation of a labelled bordism. -/
@[simp] lemma forget_map_rel (f : X ⟶ Y) : (forget.map f).rel = Hom.rel f := (rfl)


end LBord

namespace OneTruss

variable {C : Type u} [Category.{v} C] {D : Type*} [Category D]
variable {T S : Type*} [PartialOrder T] [PartialOrder S]
variable {t : OneTruss T} {s : OneTruss S} {L : T ⥤ C} {L' : S ⥤ C} {R : T → S → Prop}

/-- Change of labels along a functor, on a labelled bordism. -/
def LabelledBordism.mapLabels (G : C ⥤ D) (F : t.LabelledBordism s L L' R) :
    t.LabelledBordism s (L ⋙ G) (L' ⋙ G) R where
  isBordism := F.isBordism
  mapRel := fun {_ _} h => G.map (F.mapRel h)
  map_left := fun {_} {_} {_} ha hR => by
    simp only [Functor.comp_map]
    rw [← G.map_comp, F.map_left]
  map_right := fun {_} {_} {_} hR hb => by
    simp only [Functor.comp_map]
    rw [← G.map_comp, F.map_right]

/-- Changing labels along `G` applies `G` to every cross label morphism. -/
@[simp] lemma LabelledBordism.mapLabels_mapRel (G : C ⥤ D) (F : t.LabelledBordism s L L' R)
    {a : T} {b : S} (h : R a b) :
    (F.mapLabels G).mapRel h = G.map (F.mapRel h) :=
  (rfl)

/-- The composite of the bordisms induced by two transformations has the cross labels induced
by the composite transformation. -/
private lemma LabelledBordism.comp_ofNatTrans_mapRel [Nonempty T] [Finite T]
    (t : OneTruss T) {M M' M'' : T ⥤ C} (α : M ⟶ M') (β : M' ⟶ M'')
    {a b : T} (h : Relation.Comp (· ≤ ·) (· ≤ ·) a b) :
    ((LabelledBordism.ofNatTrans t α).comp (LabelledBordism.ofNatTrans t β)).mapRel h =
      (LabelledBordism.ofNatTrans t (α ≫ β)).mapRel
        (Eq.mp (congrFun (congrFun t.isBordism_le.le_comp a) b) h) := by
  obtain ⟨c, hac, hcb⟩ := _root_.id h
  rw [comp_mapRel _ _ h hac hcb, ofNatTrans_mapRel, ofNatTrans_mapRel, ofNatTrans_mapRel]
  rw [NatTrans.comp_app, Category.assoc, ← α.naturality_assoc, ← Category.assoc,
    ← M.map_comp, homOfLE_comp]

/-- The two naturality composites have the same cross label for any witnesses in their
respective relations. -/
private lemma LabelledBordism.comp_mapLabels_ofNatTrans_mapRel
    [Nonempty T] [Nonempty S] [Finite T] [Finite S]
    (F : t.LabelledBordism s L L' R) {G G' : C ⥤ D} (α : G ⟶ G') {a : T} {c : S}
    (h : Relation.Comp R (· ≤ ·) a c) (h' : Relation.Comp (· ≤ ·) R a c) :
    ((F.mapLabels G).comp
      (LabelledBordism.ofNatTrans s (Functor.whiskerLeft L' α))).mapRel h =
      ((LabelledBordism.ofNatTrans t (Functor.whiskerLeft L α)).comp
        (F.mapLabels G')).mapRel h' := by
  obtain ⟨b, hb, hb'⟩ := _root_.id h
  obtain ⟨a', ha, ha'⟩ := _root_.id h'
  rw [comp_mapRel _ _ h hb hb', comp_mapRel _ _ h' ha ha']
  simp only [mapLabels_mapRel, ofNatTrans_mapRel, Functor.comp_map, Functor.whiskerLeft_app]
  rw [Category.assoc, ← α.naturality, ← Category.assoc, ← Category.assoc, ← G.map_comp,
    ← G.map_comp]
  exact congrArg (· ≫ α.app _) (congrArg G.map
    ((F.map_right hb hb').trans (F.map_left ha ha').symm))

end OneTruss

namespace LBord

variable {C : Type u} [Category.{v} C] {D : Type*} [Category D]

/-- Change of labels along a functor `G : C ⥤ D`. -/
@[expose] noncomputable def mapLabels (G : C ⥤ D) : LBord C ⥤ LBord D where
  obj X := ⟨X.toTBord, X.label ⋙ G⟩
  map := fun {X Y} f =>
    ⟨Hom.rel (X := X) (Y := Y) f, (Hom.labelled (X := X) (Y := Y) f).mapLabels G⟩
  map_id X :=
    hom_ext (C := D) rfl fun _ _ h => by
      -- The functor is being defined, so its map projection must reduce before rewriting.
      change ((LabelledBordism.id X.truss X.label).mapLabels G).mapRel h =
        (LabelledBordism.id X.truss (X.label ⋙ G)).mapRel h
      simp only [LabelledBordism.mapLabels_mapRel, LabelledBordism.id_mapRel, Functor.comp_map]
  map_comp f g :=
    hom_ext (C := D) rfl fun a c h => by
      -- The relation of the map being defined reduces to the original relation,
      -- so the same composition witness applies to both labelled composites.
      obtain ⟨b, hb, hb'⟩ := id h
      rw [comp_labelled, LabelledBordism.mapLabels_mapRel,
        LabelledBordism.comp_mapRel f.labelled g.labelled h hb hb', G.map_comp]
      rw [comp_labelled (C := D),
        LabelledBordism.comp_mapRel (f.labelled.mapLabels G) (g.labelled.mapLabels G) h hb hb',
        LabelledBordism.mapLabels_mapRel, LabelledBordism.mapLabels_mapRel]

/-- Changing labels keeps the underlying coordinate 1-truss. -/
@[simp] lemma mapLabels_obj_toTBord (G : C ⥤ D) (X : LBord C) :
    ((mapLabels G).obj X).toTBord = X.toTBord :=
  (rfl)

/-- Changing labels along `G` postcomposes the labelling with `G`. -/
@[simp] lemma mapLabels_obj_label (G : C ⥤ D) (X : LBord C) :
    ((mapLabels G).obj X).label = X.label ⋙ G :=
  (rfl)

/-- Changing labels keeps the underlying relation of a labelled bordism. -/
@[simp] lemma mapLabels_map_rel (G : C ⥤ D) {X Y : LBord C} (f : X ⟶ Y) :
    Hom.rel ((mapLabels G).map f) = Hom.rel f :=
  (rfl)

/-- Changing labels applies the functor to each labelled bordism. -/
@[simp] lemma mapLabels_map_labelled (G : C ⥤ D) {X Y : LBord C} (f : X ⟶ Y) :
    Hom.labelled ((mapLabels G).map f) = (Hom.labelled f).mapLabels G :=
  (rfl)

/-- Forgetting labels after changing them along `G` agrees with forgetting the original
labels. -/
lemma mapLabels_comp_forget (G : C ⥤ D) : mapLabels G ⋙ forget = forget (C := C) :=
  Functor.hext (fun X => mapLabels_obj_toTBord G X) fun _ _ f =>
    -- The object projections of composition, `mapLabels` and `forget` give
    -- definitionally equal endpoints for the map comparison.
    heq_of_eq (TBord.hom_ext (by
      simp only [Functor.comp_map, forget_map_rel]
      exact mapLabels_map_rel G f))

/-- Change of labels along the identity functor is the identity. -/
lemma mapLabels_id : mapLabels (𝟭 C) = 𝟭 (LBord C) :=
  -- Both functors give definitionally equal endpoints, so the map comparison uses heq_of_eq.
  -- The map projections of mapLabels and the identity functor reduce the relation to the original
  -- relation and the cross label to the identity functor applied to the original morphism.
  Functor.hext (fun X => by
      cases X
      simp [mapLabels, Functor.comp_id]) fun _ _ f =>
    heq_of_eq (hom_ext (C := C) rfl fun _ _ _ => rfl)

/-- Change of labels along a composite of functors agrees with successive changes of labels. -/
lemma mapLabels_comp {E : Type*} [Category E] (G : C ⥤ D) (H : D ⥤ E) :
    mapLabels (G ⋙ H) = mapLabels G ⋙ mapLabels H :=
  -- Associativity of label functor composition gives definitionally equal endpoints for
  -- heq_of_eq. The map projections of mapLabels and Functor.comp then give the original
  -- relation and the cross label obtained by applying G.map and then H.map.
  Functor.hext (fun X => by
      cases X
      simp [mapLabels, Functor.assoc]) fun _ _ f =>
    heq_of_eq (hom_ext (C := E) rfl fun _ _ _ => rfl)

/-- The labelled bordism on the face relation of `X` induced by whiskering a natural
transformation between functors of label categories with the labelling of `X`. -/
@[expose] noncomputable def mapLabelsNatTransApp {G G' : C ⥤ D} (α : G ⟶ G') (X : LBord C) :
    (mapLabels G).obj X ⟶ (mapLabels G').obj X where
  rel := (· ≤ ·)
  labelled := LabelledBordism.ofNatTrans X.truss (Functor.whiskerLeft X.label α)

/-- The component induced by a transformation between functors of label categories is supported
on the face order. -/
@[simp] lemma mapLabelsNatTransApp_rel {G G' : C ⥤ D} (α : G ⟶ G') (X : LBord C) :
    Hom.rel (mapLabelsNatTransApp α X) = (· ≤ ·) :=
  (rfl)

/-- For faces `a ≤ b` of `X`, the cross label maps the face morphism along the source labelling
and `G`, then composes with the component of `α` at the label of `b`. -/
@[simp] lemma mapLabelsNatTransApp_mapRel {G G' : C ⥤ D} (α : G ⟶ G') (X : LBord C)
    (a b : X.toTBord.Carrier) (h : a ≤ b) :
    (Hom.labelled (mapLabelsNatTransApp α X)).mapRel (a := a) (b := b) h =
      G.map (X.label.map (homOfLE h)) ≫ α.app (X.label.obj b) :=
  (rfl)

/-- A natural transformation between functors of label categories induces a natural
transformation between the corresponding change-of-label functors. -/
noncomputable def mapLabelsNatTrans {G G' : C ⥤ D} (α : G ⟶ G') :
    mapLabels G ⟶ mapLabels G' where
  app X := mapLabelsNatTransApp α X
  naturality {X Y} f := by
    refine hom_ext (C := D) ?_ fun a c h => ?_
    · simp only [comp_rel, mapLabelsNatTransApp_rel, mapLabels_map_rel]
      exact f.labelled.isBordism.comp_le.trans f.labelled.isBordism.le_comp.symm
    · obtain ⟨b, hb, hb'⟩ := id h
      have hfac : f.rel a c := f.labelled.isBordism.mono le_rfl hb hb'
      have hR : Relation.Comp (· ≤ ·) f.rel a c := ⟨a, le_rfl, hfac⟩
      -- Reduce the LBord composition, the functor maps and the components of
      -- mapLabelsNatTransApp to expose the labelled composites. The transported proof
      -- indexes the second composite, where `hR` supplies the same relation.
      change ((f.labelled.mapLabels G).comp (LabelledBordism.ofNatTrans Y.truss
        (Functor.whiskerLeft Y.label α))).mapRel h =
        ((LabelledBordism.ofNatTrans X.truss (Functor.whiskerLeft X.label α)).comp
          (f.labelled.mapLabels G')).mapRel hR
      exact LabelledBordism.comp_mapLabels_ofNatTrans_mapRel f.labelled α h hR

/-- The components of the change-of-label transformation are the induced labelled bordisms. -/
@[simp] lemma mapLabelsNatTrans_app {G G' : C ⥤ D} (α : G ⟶ G') (X : LBord C) :
    (mapLabelsNatTrans α).app X = mapLabelsNatTransApp α X :=
  (rfl)

/-- Sending transformations between functors of label categories to change-of-label
transformations preserves identities. -/
@[simp] lemma mapLabelsNatTrans_id (G : C ⥤ D) : mapLabelsNatTrans (𝟙 G) = 𝟙 (mapLabels G) :=
  NatTrans.ext <| funext fun X =>
    hom_ext (C := D) rfl fun _ _ h => by
      -- Reduce the component projection so that the whiskered identity can be rewritten.
      change (LabelledBordism.ofNatTrans X.truss
        (Functor.whiskerLeft X.label (𝟙 G))).mapRel h =
        (LabelledBordism.id X.truss (X.label ⋙ G)).mapRel h
      rw [Functor.whiskerLeft_id', LabelledBordism.id]

/-- Sending transformations between functors of label categories to change-of-label
transformations preserves composition. -/
@[simp] lemma mapLabelsNatTrans_comp {G G' G'' : C ⥤ D} (α : G ⟶ G') (β : G' ⟶ G'') :
    mapLabelsNatTrans (α ≫ β) = mapLabelsNatTrans α ≫ mapLabelsNatTrans β := by
  apply Eq.symm
  refine NatTrans.ext <| funext fun X => ?_
  refine hom_ext (C := D) (X.truss.isBordism_le.le_comp) fun a b h => ?_
  -- Reduce the component projections to compare the bordisms via whiskering.
  change ((LabelledBordism.ofNatTrans X.truss (Functor.whiskerLeft X.label α)).comp
    (LabelledBordism.ofNatTrans X.truss (Functor.whiskerLeft X.label β))).mapRel h =
    (LabelledBordism.ofNatTrans X.truss
      (Functor.whiskerLeft X.label (α ≫ β))).mapRel
        (Eq.mp (congrFun (congrFun X.truss.isBordism_le.le_comp a) b) h)
  simpa only [Functor.whiskerLeft_comp] using
    LabelledBordism.comp_ofNatTrans_mapRel X.truss (Functor.whiskerLeft X.label α)
      (Functor.whiskerLeft X.label β) h

/-- A natural isomorphism between functors of label categories induces a natural isomorphism
between the corresponding change-of-label functors. -/
noncomputable def mapLabelsNatIso {G G' : C ⥤ D} (e : G ≅ G') :
    mapLabels G ≅ mapLabels G' where
  hom := mapLabelsNatTrans e.hom
  inv := mapLabelsNatTrans e.inv
  hom_inv_id := by rw [← mapLabelsNatTrans_comp, e.hom_inv_id, mapLabelsNatTrans_id]
  inv_hom_id := by rw [← mapLabelsNatTrans_comp, e.inv_hom_id, mapLabelsNatTrans_id]

/-- The forward transformation of the induced isomorphism is the change-of-label
transformation of the forward map. -/
@[simp] lemma mapLabelsNatIso_hom {G G' : C ⥤ D} (e : G ≅ G') :
    (mapLabelsNatIso e).hom = mapLabelsNatTrans e.hom :=
  (rfl)

/-- The inverse transformation of the induced isomorphism is the change-of-label
transformation of the inverse map. -/
@[simp] lemma mapLabelsNatIso_inv {G G' : C ⥤ D} (e : G ≅ G') :
    (mapLabelsNatIso e).inv = mapLabelsNatTrans e.inv :=
  (rfl)

end LBord

/-! ### Preorder labels -/

section PreorderLabels

variable {C : Type u} [Preorder C]
variable {T S : Type*} [PartialOrder T] [PartialOrder S]
variable {t : OneTruss T} {s : OneTruss S} {R : T → S → Prop}
variable {L : T ⥤ C} {L' : S ⥤ C}

namespace OneTruss

/-- A bordism along which labels in a preorder increase, regarded as a labelled bordism. -/
def LabelledBordism.ofLE (h : t.IsBordism s R) (hle : ∀ ⦃a b⦄, R a b → L.obj a ≤ L'.obj b) :
    t.LabelledBordism s L L' R where
  isBordism := h
  mapRel := fun {_ _} hR => homOfLE (hle hR)
  map_left := fun _ _ _ _ _ => Subsingleton.elim _ _
  map_right := fun _ _ _ _ _ => Subsingleton.elim _ _

/-- The label morphisms of the labelled bordism built from increasing labels are the given
inequalities. -/
@[simp] lemma LabelledBordism.ofLE_mapRel (h : t.IsBordism s R)
    (hle : ∀ ⦃a b⦄, R a b → L.obj a ≤ L'.obj b) {a : T} {b : S} (hR : R a b) :
    (LabelledBordism.ofLE h hle).mapRel hR = homOfLE (hle hR) :=
  (rfl)

/-- For a preorder of labels, a labelled bordism is a bordism along which labels increase. -/
lemma LabelledBordism.nonempty_iff : Nonempty (t.LabelledBordism s L L' R) ↔
      t.IsBordism s R ∧ ∀ ⦃a : T⦄ ⦃b : S⦄, R a b → L.obj a ≤ L'.obj b := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.isBordism, fun {_ _} hR => leOfHom (F.mapRel hR)⟩
  · rintro ⟨h, hle⟩
    exact ⟨LabelledBordism.ofLE h hle⟩

end OneTruss

end PreorderLabels

/-! ### The category of all bordisms between labelled 1-trusses -/

section AllBordisms

variable {C : Type u} [Category.{v} C]

/-- The category of `C`-labelled coordinate 1-trusses with **all** bordisms as morphisms, ignoring
the labels. Its objects are those of `LBord C`, and a morphism is any morphism of `TBord`. -/
abbrev LBord.AllBordisms (C : Type u) [Category.{v} C] : Type (max u v) :=
  InducedCategory TBord (LBord.toTBord (C := C))

namespace LBord

/-- Forgetting the label morphisms sends `LBord C` into the category of all
bordisms between labelled 1-trusses. -/
@[expose] noncomputable def toAllBordisms : LBord C ⥤ LBord.AllBordisms C where
  obj X := X
  map f := InducedCategory.homMk (forget.map f)
  map_id X := InducedCategory.hom_ext (forget.map_id X)
  map_comp f g := InducedCategory.hom_ext (forget.map_comp f g)

/-- `LBord.toAllBordisms` keeps every labelled 1-truss. -/
@[simp] lemma toAllBordisms_obj (X : LBord C) : (toAllBordisms (C := C)).obj X = X := (rfl)

/-- The underlying bordism in `LBord.AllBordisms C` is the one obtained by forgetting labels. -/
@[simp] lemma toAllBordisms_map {X Y : LBord C} (f : X ⟶ Y) :
    InducedCategory.Hom.hom ((toAllBordisms (C := C)).map f) = forget.map f :=
  (rfl)

/-- Every object of `LBord.AllBordisms C` comes from exactly one object of `LBord C`. -/
theorem toAllBordisms_obj_bijective : Function.Bijective (toAllBordisms (C := C)).obj :=
  -- `toAllBordisms.obj` is the identity on the underlying object type,
  -- since `AllBordisms C` is an induced-category type synonym for `LBord C`.
  Function.bijective_id

/-- For labels in a thin category, a labelled bordism is determined by its underlying bordism. -/
instance [Quiver.IsThin C] : (toAllBordisms (C := C)).Faithful where
  map_injective {X Y} f g h := by
    have hr : f.rel = g.rel := by
      have h' := congrArg InducedCategory.Hom.hom h
      rw [toAllBordisms_map, toAllBordisms_map] at h'
      exact congrArg TBord.Hom.rel h'
    exact hom_ext_of_isThin hr

/-- For a preorder `C`, a bordism `R` comes from a labelled bordism exactly when
`L(a) ≤ L'(b)` whenever `R(a, b)`. Together with `LBord.toAllBordisms_obj_bijective` and the
`Faithful` instance for `LBord.toAllBordisms`, this identifies the essential data of a wide
subcategory: the functor is bijective on objects and its morphism image is characterized
by these inequalities. -/
theorem exists_forget_map_eq_iff {C : Type u} [Preorder C] (X Y : LBord C)
    (g : X.toTBord ⟶ Y.toTBord) :
    (∃ f : X ⟶ Y, forget.map f = g) ↔ ∀ a b, g.rel a b → X.label.obj a ≤ Y.label.obj b := by
  constructor
  · rintro ⟨f, rfl⟩ a b h
    exact leOfHom (f.labelled.mapRel h)
  · intro h
    obtain ⟨F⟩ := (OneTruss.LabelledBordism.nonempty_iff (L := X.label) (L' := Y.label)).2
      ⟨g.isBordism, fun _ _ hab => h _ _ hab⟩
    exact ⟨⟨g.rel, F⟩, TBord.hom_ext rfl⟩

end LBord

end AllBordisms

/-! ### Examples -/

section Examples

namespace LBord

/-- The coordinate 1-truss `X` with every element labelled by the same object `c` of `C`. -/
noncomputable abbrev constLabelled {C : Type u} [Category.{v} C] (X : TBord) (c : C) : LBord C :=
  ⟨X, (Functor.const X.Carrier).obj c⟩

/-- For labels in a preorder and `c ≤ c'`, if the source has at most one element and there is a
bordism from the source to the target, there is exactly one labelled bordism between the
corresponding constant labellings. -/
theorem existsUnique_constLabelled_of_subsingleton_left {C : Type u} [Preorder C]
    {X Y : TBord} [Subsingleton X.Carrier] {c c' : C} (hc : c ≤ c') (g : X ⟶ Y) :
    ∃! _f : constLabelled X c ⟶ constLabelled Y c', True :=
  ⟨⟨g.rel, LabelledBordism.ofLE (L := (constLabelled X c).label)
      (L' := (constLabelled Y c').label) g.isBordism (fun _ _ _ => hc)⟩, trivial,
    fun f _ => hom_ext_of_isThin (funext₂ fun a b => propext
      (iff_of_true (f.labelled.isBordism.rel_of_subsingleton_left a b)
        (g.isBordism.rel_of_subsingleton_left a b)))⟩

/-- For labels in a preorder and `c ≤ c'`, if the target has at most one element and there is a
bordism from the source to the target, there is exactly one labelled bordism between the
corresponding constant labellings. -/
theorem existsUnique_constLabelled_of_subsingleton_right {C : Type u} [Preorder C]
    {X Y : TBord} [Subsingleton Y.Carrier] {c c' : C} (hc : c ≤ c') (g : X ⟶ Y) :
    ∃! _f : constLabelled X c ⟶ constLabelled Y c', True :=
  ⟨⟨g.rel, LabelledBordism.ofLE (L := (constLabelled X c).label)
      (L' := (constLabelled Y c').label) g.isBordism (fun _ _ _ => hc)⟩, trivial,
    fun f _ => hom_ext_of_isThin (funext₂ fun a b => propext
      (iff_of_true (f.labelled.isBordism.rel_of_subsingleton_right a b)
        (g.isBordism.rel_of_subsingleton_right a b)))⟩

/-- With labels in the walking arrow `0 ⟶ 1` of `Fin 2`, there is exactly one labelled bordism
from the trivial open 1-truss labelled `0` to the trivial closed 1-truss labelled `1`. -/
theorem existsUnique_constLabelled_zero_one :
    ∃! _f : constLabelled TBord.trivialOpen (0 : Fin 2) ⟶ constLabelled TBord.trivialClosed 1,
      True :=
  existsUnique_constLabelled_of_subsingleton_left (C := Fin 2) (c := 0) (c' := 1) (by decide)
    (TBord.isInitialTrivialOpen.to TBord.trivialClosed)


/-- With the labels exchanged, there is no labelled bordism from the trivial open 1-truss labelled
`1` to the trivial closed 1-truss labelled `0`. -/
theorem isEmpty_constLabelled_one_zero :
    IsEmpty (constLabelled TBord.trivialOpen (1 : Fin 2) ⟶
      constLabelled TBord.trivialClosed 0) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab⟩ := f.labelled.isBordism.nonempty
  have h : (1 : Fin 2) ≤ 0 := leOfHom (f.labelled.mapRel hab)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

/-- For labels in a preorder, there exist labelled bordisms from `𝕋(1, 1)` to `𝕋(3, 1)`, both
labelled `c`, and from `𝕋(3, 1)` to the trivial closed 1-truss labelled `c' ≥ c`.
Both are unique. Their composite
relates the regular element to the point through every one of the three middle elements, and all
the composite label morphisms agree. -/
theorem exists_constLabelled_comp_threeOpen {C : Type u} [Preorder C] {c c' : C} (hc : c ≤ c') :
    ∃ (f : constLabelled TBord.trivialOpen c ⟶ constLabelled TBord.threeOpen c)
      (g : constLabelled TBord.threeOpen c ⟶ constLabelled TBord.trivialClosed c'),
      (∀ f', f' = f) ∧ (∀ g', g' = g) ∧
      ∀ (a : (constLabelled TBord.trivialOpen c).toTBord.Carrier)
        (z : (constLabelled TBord.trivialClosed c').toTBord.Carrier),
        ∃ h : (f ≫ g).rel a z,
          ∀ b b' : (constLabelled TBord.threeOpen c).toTBord.Carrier,
            ∃ (h₁ : f.rel a b) (h₂ : g.rel b z) (h₁' : f.rel a b') (h₂' : g.rel b' z),
              (f ≫ g).labelled.mapRel h = f.labelled.mapRel h₁ ≫ g.labelled.mapRel h₂ ∧
              f.labelled.mapRel h₁ ≫ g.labelled.mapRel h₂ =
                f.labelled.mapRel h₁' ≫ g.labelled.mapRel h₂' := by
  let f₀ := TBord.isInitialTrivialOpen.to TBord.threeOpen
  let g₀ := TBord.isTerminalTrivialClosed.from TBord.threeOpen
  obtain ⟨f, _, hf'⟩ :=
    existsUnique_constLabelled_of_subsingleton_left (le_refl c) f₀
  obtain ⟨g, _, hg'⟩ :=
    existsUnique_constLabelled_of_subsingleton_right hc g₀
  have hf : ∀ a b, f.rel a b := f.labelled.isBordism.rel_of_subsingleton_left
  have hg : ∀ a b, g.rel a b := g.labelled.isBordism.rel_of_subsingleton_right
  refine ⟨f, g, fun f' => hf' f' trivial, fun g' => hg' g' trivial, ?_⟩
  intro a z
  let b₀ : TBord.threeOpen.Carrier := TBord.threeOpen.truss.endMin
  have h : (f ≫ g).rel a z := ⟨b₀, hf a b₀, hg b₀ z⟩
  refine ⟨h, fun b b' => ⟨hf a b, hg b z, hf a b', hg b' z, ?_, ?_⟩⟩
  · rw [comp_labelled]
    exact LabelledBordism.comp_mapRel f.labelled g.labelled h (hf a b) (hg b z)
  · exact LabelledBordism.mapRel_comp_indep f.labelled g.labelled
      (mem_compFiber.2 ⟨hf a b, hg b z⟩) (mem_compFiber.2 ⟨hf a b', hg b' z⟩)

end LBord

end Examples

end TauCeti
