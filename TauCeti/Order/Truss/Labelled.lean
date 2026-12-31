/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.TBord
public import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Atoms

/-!
# Labelled 1-trusses and labelled bordisms

A `C`-labelled 1-truss is a 1-truss `T` with a labelling functor `L : T ⥤ C` on the face order.
For a bordism `R` from `T` to `S` the *collage* `T ⊕_R S` is the partial order on the disjoint union that
restricts to the face orders of `T` and of `S`, with `inl a ≤ inr b` exactly when `R a b`, and with
no relation from `S` to `T`. A labelled bordism is a bordism together with a functor on the collage
that restricts to the two labellings.

Composition of labelled bordisms is well-defined because the intermediate elements of a composite
form a nonempty frame interval, consecutive elements of which are face-comparable. The resulting
category is `TauCeti.LBord C`. Forgetting the labels recovers `TBord`, and post-composition with a
functor of labels is functorial.

## Main definitions

* `OneTruss.Collage`: the collage of a relation.
* `OneTruss.LabelledBordism`: a bordism labelled by a functor on its collage.
* `TauCeti.LBord`: the category of labelled coordinate 1-trusses and labelled bordisms.
* `LBord.forget`: the forgetful functor `LBord C ⥤ TBord`.
* `LBord.mapLabels`: change of labels along a functor.

For a preorder of labels, `LBord.toAllBordisms_wide` describes the resulting wide subcategory.
Natural isomorphisms of labelling functors induce `LBord.mapLabelsNatIso`.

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

/-- A collage element is the element built from its underlying sum element. -/
theorem Collage_def (x : Collage R) : x = ⟨x.val⟩ :=
  (rfl)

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
@[simp] lemma inl_eq_inl {a a' : T} : inl (R := R) a = inl a' ↔ a = a' :=
  ⟨fun h => inl_injective h, fun h => h ▸ rfl⟩

/-- Two elements of the right summand are equal in the collage exactly when they are equal. -/
@[simp] lemma inr_eq_inr {b b' : S} : inr (R := R) b = inr b' ↔ b = b' :=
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

variable [PartialOrder T] [PartialOrder S]

/-- The order of the collage: each summand keeps its order, `inl a ≤ inr b` if and only if
`R a b`, and nothing on the right is below something on the left. -/
@[expose] protected def le (x y : Collage R) : Prop :=
  match x.val, y.val with
  | .inl a, .inl a' => a ≤ a'
  | .inr b, .inr b' => b ≤ b'
  | .inl a, .inr b => R a b
  | .inr _, .inl _ => False

instance : LE (Collage R) := ⟨Collage.le⟩

/-- The collage order restricts to the face order on the left summand. -/
@[simp] lemma inl_le_inl {a a' : T} : inl (R := R) a ≤ inl a' ↔ a ≤ a' := Iff.rfl

/-- The collage order restricts to the face order on the right summand. -/
@[simp] lemma inr_le_inr {b b' : S} : inr (R := R) b ≤ inr b' ↔ b ≤ b' := Iff.rfl

/-- A left element is below a right element exactly when the relation connects them. -/
@[simp] lemma inl_le_inr {a : T} {b : S} : inl (R := R) a ≤ inr b ↔ R a b := Iff.rfl

/-- No element of the right summand is below an element of the left summand. -/
@[simp] lemma not_inr_le_inl {b : S} {a : T} : ¬ inr (R := R) b ≤ inl a := id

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
    rcases x with ⟨x | x⟩ <;> rcases y with ⟨y | y⟩ <;> rcases z with ⟨z | z⟩ <;>
      first
      | exact hyz.elim
      | exact hxy.elim
      | exact le_trans hxy hyz
      | exact h.mono hxy hyz le_rfl
      | exact h.mono le_rfl hxy hyz
  le_antisymm x y hxy hyx := by
    rcases x with ⟨x | x⟩ <;> rcases y with ⟨y | y⟩
    · exact congrArg (fun w => (⟨Sum.inl w⟩ : Collage R)) (le_antisymm hxy hyx)
    · exact hyx.elim
    · exact hxy.elim
    · exact congrArg (fun w => (⟨Sum.inr w⟩ : Collage R)) (le_antisymm hxy hyx)
  lt x y := x ≤ y ∧ ¬ y ≤ x
  lt_iff_le_not_ge _ _ := Iff.rfl

end Collage

/-! ### Intermediate elements of a composite -/

variable [PartialOrder T] [PartialOrder S] [PartialOrder U]
variable {t : OneTruss T} {s : OneTruss S} {u : OneTruss U}
variable {R : T → S → Prop} {R' : S → U → Prop}

/-- The elements of `S` through which a composite bordism relates `a` to `c`. -/
def compFibre (R : T → S → Prop) (R' : S → U → Prop) (a : T) (c : U) : Set S := {b | R a b ∧ R' b c}

omit [PartialOrder T] [PartialOrder S] [PartialOrder U] in
/-- Membership in the composite fibre means that both relations connect through the element. -/
lemma mem_compFibre {a : T} {c : U} {b : S} : b ∈ compFibre R R' a c ↔ R a b ∧ R' b c := Iff.rfl

/-- The composite fibre is convex in the frame order. -/
lemma compFibre_convex [Finite T] [Finite S] [Finite U] (h : t.IsBordism s R)
    (h' : s.IsBordism u R') {a : T} {c : U} {b b' b'' : S} (h₁ : b ∈ compFibre R R' a c)
    (h₂ : b'' ∈ compFibre R R' a c) (hb : s.toFrame b ≤ s.toFrame b')
    (hb' : s.toFrame b' ≤ s.toFrame b'') : b' ∈ compFibre R R' a c :=
  ⟨h.rel_of_frame_between h₁.1 h₂.1 hb hb', h'.rel_of_frame_between_left h₁.2 h₂.2 hb hb'⟩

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

/-- A labelled bordism is determined by its bordism proof and its label morphisms. -/
theorem LabelledBordism_def {C : Type u} [Category.{v} C] {L : T ⥤ C} {L' : S ⥤ C}
    (F : LabelledBordism t s L L' R) :
    F = ⟨F.isBordism, F.mapRel, F.map_left, F.map_right⟩ :=
  (rfl)

namespace LabelledBordism

variable {L : T ⥤ C} {L' : S ⥤ C}

/-- The object assignment of the collage labelling. -/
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
@[expose] def collageMap (F : LabelledBordism t s L L' R) {x y : Collage R}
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

private lemma collageMap_trans_inl (F : LabelledBordism t s L L' R) {a a' a'' : T} (ha : a ≤ a')
    (ha' : a' ≤ a'') :
    F.collageMap (x := Collage.inl a) (y := Collage.inl a'') (Collage.inl_le_inl.2 (ha.trans ha')) =
      F.collageMap (x := Collage.inl a) (y := Collage.inl a') (Collage.inl_le_inl.2 ha) ≫
        F.collageMap (x := Collage.inl a') (y := Collage.inl a'') (Collage.inl_le_inl.2 ha') := by
  simp only [collageMap_inl_inl]
  refine Eq.trans (congrArg L.map (Subsingleton.elim _ (homOfLE (ha.trans ha')))) ?_
  refine Eq.trans ((congrArg L.map (homOfLE_comp ha ha').symm).trans (L.map_comp _ _)) ?_
  exact congrArg₂ (· ≫ ·) (congrArg L.map (Subsingleton.elim _ _)).symm
    (congrArg L.map (Subsingleton.elim _ _)).symm

private lemma collageMap_trans_inr (F : LabelledBordism t s L L' R) {b b' b'' : S} (hb : b ≤ b')
    (hb' : b' ≤ b'') :
    F.collageMap (x := Collage.inr b) (y := Collage.inr b'') (Collage.inr_le_inr.2 (hb.trans hb')) =
      F.collageMap (x := Collage.inr b) (y := Collage.inr b') (Collage.inr_le_inr.2 hb) ≫
        F.collageMap (x := Collage.inr b') (y := Collage.inr b'') (Collage.inr_le_inr.2 hb') := by
  simp only [collageMap_inr_inr]
  refine Eq.trans (congrArg L'.map (Subsingleton.elim _ (homOfLE (hb.trans hb')))) ?_
  refine Eq.trans ((congrArg L'.map (homOfLE_comp hb hb').symm).trans (L'.map_comp _ _)) ?_
  exact congrArg₂ (· ≫ ·) (congrArg L'.map (Subsingleton.elim _ _)).symm
    (congrArg L'.map (Subsingleton.elim _ _)).symm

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
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := x.eq_inl_or_inr
      · obtain ⟨a', rfl⟩ | ⟨b, rfl⟩ := y.eq_inl_or_inr
        · obtain ⟨a'', rfl⟩ | ⟨b, rfl⟩ := z.eq_inl_or_inr
          · exact F.collageMap_trans_inl (f.down.down : a ≤ a') (g.down.down : a' ≤ a'')
          · simp only [collageMap_inl_inl, collageMap_inl_inr]
            exact (F.map_left (f.down.down : a ≤ a') (g.down.down : R a' b)).symm
        · obtain ⟨a'', rfl⟩ | ⟨b', rfl⟩ := z.eq_inl_or_inr
          · exact (g.down.down : False).elim
          · simp only [collageMap_inl_inr, collageMap_inr_inr]
            exact (F.map_right (f.down.down : R a b) (g.down.down : b ≤ b')).symm
      · obtain ⟨a, rfl⟩ | ⟨b', rfl⟩ := y.eq_inl_or_inr
        · exact (f.down.down : False).elim
        · obtain ⟨a, rfl⟩ | ⟨b'', rfl⟩ := z.eq_inl_or_inr
          · exact (g.down.down : False).elim
          · exact F.collageMap_trans_inr (f.down.down : b ≤ b') (g.down.down : b' ≤ b'') }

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
lemma collageFunctor_map_inl_inl (F : LabelledBordism t s L L' R) {a a' : T} :
    letI := Collage.category F.isBordism
    ∀ f : (Collage.inl a : Collage R) ⟶ Collage.inl a',
      F.collageFunctor.map f = L.map (homOfLE (f.down.down : a ≤ a')) :=
  fun _ => (rfl)

/-- The collage labelling acts as the target labelling on right-right morphisms. -/
lemma collageFunctor_map_inr_inr (F : LabelledBordism t s L L' R) {b b' : S} :
    letI := Collage.category F.isBordism
    ∀ f : (Collage.inr b : Collage R) ⟶ Collage.inr b',
      F.collageFunctor.map f = L'.map (homOfLE (f.down.down : b ≤ b')) :=
  fun _ => (rfl)

/-- The collage labelling acts as the cross label morphism on left-right morphisms. -/
lemma collageFunctor_map_inl_inr (F : LabelledBordism t s L L' R) {a : T} {b : S} :
    letI := Collage.category F.isBordism
    ∀ f : (Collage.inl a : Collage R) ⟶ Collage.inr b,
      F.collageFunctor.map f = F.mapRel (f.down.down : R a b) :=
  fun _ => (rfl)

end LabelledBordism

/-- The identity labelled bordism: the face order, labelled by the given functor. -/
@[expose] def LabelledBordism.id [Nonempty T] (t : OneTruss T) (L : T ⥤ C) :
    LabelledBordism t t L L (· ≤ ·) where
  isBordism := t.isBordism_le
  mapRel {_ _} h := L.map (homOfLE h)
  map_left := fun {_} {_} {_} ha hR => by
    rw [← L.map_comp, homOfLE_comp]
  map_right := fun {_} {_} {_} hR hb => by
    rw [← L.map_comp, homOfLE_comp]

/-- The identity labelled bordism is labelled by the given functor. -/
@[simp] lemma LabelledBordism.id_mapRel [Nonempty T] (t : OneTruss T) (L : T ⥤ C) {a b : T}
    (h : a ≤ b) : (LabelledBordism.id t L).mapRel h = L.map (homOfLE h) :=
  (rfl)

/-! ### Composition of labelled bordisms -/

variable {L : T ⥤ C} {L' : S ⥤ C} {L'' : U ⥤ C}
variable {F : t.LabelledBordism s L L' R} {F' : s.LabelledBordism u L' L'' R'}

/-- Consecutive elements of a composite fibre give the same composite label morphism. -/
lemma LabelledBordism.mapRel_comp_eq_of_covBy
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    {b b' : S} (hb : b ∈ compFibre R R' a c) (hb' : b' ∈ compFibre R R' a c)
    (hcov : s.toFrame b ⋖ s.toFrame b' ∨ s.toFrame b' ⋖ s.toFrame b) :
    F.mapRel (mem_compFibre.1 hb).1 ≫ F'.mapRel (mem_compFibre.1 hb).2 =
      F.mapRel (mem_compFibre.1 hb').1 ≫ F'.mapRel (mem_compFibre.1 hb').2 := by
  rcases (s.lt_or_lt_iff_covBy.2 hcov) with hlt | hlt
  · have hle := hlt.le
    have h₁ : F.mapRel (mem_compFibre.1 hb).1 ≫ L'.map (homOfLE hle) =
        F.mapRel (mem_compFibre.1 hb').1 := F.map_right (mem_compFibre.1 hb).1 hle
    have h₂ : L'.map (homOfLE hle) ≫ F'.mapRel (mem_compFibre.1 hb').2 =
        F'.mapRel (mem_compFibre.1 hb).2 := F'.map_left hle (mem_compFibre.1 hb').2
    rw [← h₁, Category.assoc, h₂]
  · have hle := hlt.le
    have h₁ : F.mapRel (mem_compFibre.1 hb').1 ≫ L'.map (homOfLE hle) =
        F.mapRel (mem_compFibre.1 hb).1 := F.map_right (mem_compFibre.1 hb').1 hle
    have h₂ : L'.map (homOfLE hle) ≫ F'.mapRel (mem_compFibre.1 hb).2 =
        F'.mapRel (mem_compFibre.1 hb').2 := F'.map_left hle (mem_compFibre.1 hb).2
    rw [← h₁, Category.assoc, h₂]

/-- If `b` is frame-below `b'` in a composite fibre, the composite labels agree. -/
lemma LabelledBordism.mapRel_comp_eq_of_frame_le [Finite T] [Finite S] [Finite U]
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    {b : S} (hb : b ∈ compFibre R R' a c) {b' : S} (hb' : b' ∈ compFibre R R' a c)
    (hle : s.toFrame b ≤ s.toFrame b') :
    F.mapRel (mem_compFibre.1 hb).1 ≫ F'.mapRel (mem_compFibre.1 hb).2 =
      F.mapRel (mem_compFibre.1 hb').1 ≫ F'.mapRel (mem_compFibre.1 hb').2 := by
  revert hb' hle
  refine WellFounded.induction
    (C := fun b' => ∀ hb' : b' ∈ compFibre R R' a c, s.toFrame b ≤ s.toFrame b' →
      F.mapRel (mem_compFibre.1 hb).1 ≫ F'.mapRel (mem_compFibre.1 hb).2 =
        F.mapRel (mem_compFibre.1 hb').1 ≫ F'.mapRel (mem_compFibre.1 hb').2)
    (InvImage.wf s.toFrame (wellFounded_lt (α := s.Frame))) b' ?_
  intro b₁ ih hb₁mem hle₁
  rcases hle₁.eq_or_lt with heq | hlt
  · obtain rfl := s.toFrame.injective heq
    rfl
  · obtain ⟨y, hley, hcov⟩ := exists_le_covBy_of_lt hlt
    obtain ⟨b'', hb''eq⟩ := s.toFrame.surjective y
    have hb'' : b'' ∈ compFibre R R' a c :=
      compFibre_convex F.isBordism F'.isBordism hb hb₁mem (hb''eq ▸ hley) (hb''eq ▸ hcov.le)
    have hlt'' : s.toFrame b'' < s.toFrame b₁ := hb''eq ▸ hcov.lt
    exact (ih b'' hlt'' hb'' (hb''eq ▸ hley)).trans
      (F.mapRel_comp_eq_of_covBy F' hb'' hb₁mem (Or.inl (hb''eq ▸ hcov)))

/-- The composite label morphism is independent of the intermediate element. -/
lemma LabelledBordism.mapRel_comp_indep [Finite T] [Finite S] [Finite U]
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    {b b' : S} (hb : b ∈ compFibre R R' a c) (hb' : b' ∈ compFibre R R' a c) :
    F.mapRel (mem_compFibre.1 hb).1 ≫ F'.mapRel (mem_compFibre.1 hb).2 =
      F.mapRel (mem_compFibre.1 hb').1 ≫ F'.mapRel (mem_compFibre.1 hb').2 := by
  rcases le_total (s.toFrame b) (s.toFrame b') with hle | hle
  · exact F.mapRel_comp_eq_of_frame_le F' hb hb' hle
  · exact (F.mapRel_comp_eq_of_frame_le F' hb' hb hle).symm

/-- **Composition of labelled bordisms.** The composite morphism is the composite of the two
label morphisms through any intermediate element. -/
@[expose] noncomputable def LabelledBordism.comp [Finite T] [Finite S] [Finite U]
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
      (mem_compFibre.2 ⟨F.isBordism.mono ha hb.1 le_rfl, hb.2⟩)
      (mem_compFibre.2 (Classical.choose_spec hcomp))
    have hR := F.mapRel_comp_indep F' (a := a') (c := c)
      (mem_compFibre.2 hb) (mem_compFibre.2 (Classical.choose_spec h))
    -- `hR` identifies the two writings of the right-hand composite; the left-hand one is `hL`.
    -- `change` unfolds the chosen composite morphisms, which are not rewritten by `rw`.
    change L.map (homOfLE ha) ≫
        (F.mapRel (Classical.choose_spec h).1 ≫ F'.mapRel (Classical.choose_spec h).2) =
      F.mapRel (Classical.choose_spec hcomp).1 ≫ F'.mapRel (Classical.choose_spec hcomp).2
    rw [← hL, ← hR, ← Category.assoc, F.map_left]
  map_right {a c c'} h hc := by
    have hb := Classical.choose_spec h
    have hcomp : Relation.Comp R R' a c' :=
      ⟨Classical.choose h, hb.1, F'.isBordism.mono le_rfl hb.2 hc⟩
    have hL := F.mapRel_comp_indep F' (a := a) (c := c)
      (mem_compFibre.2 hb) (mem_compFibre.2 (Classical.choose_spec h))
    have hR := F.mapRel_comp_indep F' (a := a) (c := c')
      (mem_compFibre.2 ⟨hb.1, F'.isBordism.mono le_rfl hb.2 hc⟩)
      (mem_compFibre.2 (Classical.choose_spec hcomp))
    -- `change` unfolds the chosen composite morphisms, which are not rewritten by `rw`.
    change (F.mapRel (Classical.choose_spec h).1 ≫ F'.mapRel (Classical.choose_spec h).2) ≫
        L''.map (homOfLE hc) =
      F.mapRel (Classical.choose_spec hcomp).1 ≫ F'.mapRel (Classical.choose_spec hcomp).2
    rw [← hL, ← hR, Category.assoc, F'.map_right]

/-- The composite label morphism through any intermediate element is the composite morphism. -/
lemma LabelledBordism.mapRel_comp [Finite T] [Finite S] [Finite U]
    (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R') {a : T} {c : U}
    (h : Relation.Comp R R' a c) {b : S} (hb : R a b) (hb' : R' b c) :
    (F.comp F').mapRel h = F.mapRel hb ≫ F'.mapRel hb' :=
  F.mapRel_comp_indep F' (mem_compFibre.2 (Classical.choose_spec h)) (mem_compFibre.2 ⟨hb, hb'⟩)

/-- Labelled bordisms with the same underlying relation are equal when their label morphisms
agree. -/
@[ext] lemma LabelledBordism.ext {F G : t.LabelledBordism s L L' R}
    (h : ∀ ⦃a : T⦄ ⦃b : S⦄ (hR : R a b), F.mapRel hR = G.mapRel hR) : F = G := by
  cases F
  cases G
  congr
  funext a b hR
  exact h hR

/-- Precomposition with the identity labelled bordism does not change the label morphisms. -/
lemma LabelledBordism.id_comp_mapRel [Nonempty T] [Finite T] [Finite S]
    (F : t.LabelledBordism s L L' R) {a : T} {b : S}
    (h : Relation.Comp (· ≤ ·) R a b) (hR : R a b) :
    ((LabelledBordism.id t L).comp F).mapRel h = F.mapRel hR := by
  have h' := h
  obtain ⟨a', ha, ha'⟩ : Relation.Comp (· ≤ ·) R a b := h'
  refine (LabelledBordism.mapRel_comp (LabelledBordism.id t L) F h ha ha').trans ?_
  exact F.map_left ha ha'

/-- Postcomposition with the identity labelled bordism does not change the label morphisms. -/
lemma LabelledBordism.comp_id_mapRel [Nonempty S] [Finite T] [Finite S]
    (F : t.LabelledBordism s L L' R) {a : T} {b : S}
    (h : Relation.Comp R (· ≤ ·) a b) (hR : R a b) :
    (F.comp (LabelledBordism.id s L')).mapRel h = F.mapRel hR := by
  have h' := h
  obtain ⟨b', hb, hb'⟩ : Relation.Comp R (· ≤ ·) a b := h'
  refine (LabelledBordism.mapRel_comp F (LabelledBordism.id s L') h hb hb').trans ?_
  exact F.map_right hb hb'

/-- Associativity of labelled composition, on label morphisms. -/
lemma LabelledBordism.comp_assoc_mapRel [Finite T] [Finite S] [Finite U] {V : Type*}
    [PartialOrder V] {v : OneTruss V} {L''' : V ⥤ C} {R'' : U → V → Prop}
    [Finite V] (F : t.LabelledBordism s L L' R) (F' : s.LabelledBordism u L' L'' R')
    (F'' : u.LabelledBordism v L'' L''' R'') {a : T} {d : V}
    (hL : Relation.Comp (Relation.Comp R R') R'' a d)
    (hR : Relation.Comp R (Relation.Comp R' R'') a d) :
    ((F.comp F').comp F'').mapRel hL = (F.comp (F'.comp F'')).mapRel hR := by
  have hL' := hL
  obtain ⟨c, hc, hc'⟩ : Relation.Comp (Relation.Comp R R') R'' a d := hL'
  have hcopy := hc
  obtain ⟨b, hb, hb'⟩ : Relation.Comp R R' a c := hcopy
  have hmid : Relation.Comp R' R'' b d := ⟨c, hb', hc'⟩
  calc ((F.comp F').comp F'').mapRel hL
      = (F.comp F').mapRel hc ≫ F''.mapRel hc' :=
        LabelledBordism.mapRel_comp (F.comp F') F'' hL hc hc'
    _ = (F.mapRel hb ≫ F'.mapRel hb') ≫ F''.mapRel hc' := by
        rw [LabelledBordism.mapRel_comp F F' hc hb hb']
    _ = F.mapRel hb ≫ F'.mapRel hb' ≫ F''.mapRel hc' := Category.assoc _ _ _
    _ = F.mapRel hb ≫ (F'.comp F'').mapRel hmid := by
        rw [LabelledBordism.mapRel_comp F' F'' hmid hb' hc']
    _ = (F.comp (F'.comp F'')).mapRel hR :=
        (LabelledBordism.mapRel_comp F (F'.comp F'') hR hb hmid).symm

end OneTruss

open CategoryTheory OneTruss

/-- A **`C`-labelled coordinate 1-truss**: a nonempty coordinate 1-truss in `TBord` together with a
functor from its face order to the category `C` of labels. Its morphisms are labelled bordisms. -/
@[ext] structure LBord (C : Type u) [Category.{v} C] where
  /-- The underlying coordinate 1-truss. -/
  toTBord : TBord
  /-- The labelling of the face order. -/
  label : toTBord.Carrier ⥤ C

/-- A labelled coordinate 1-truss is the object built from its underlying 1-truss and its labelling.
-/
theorem LBord_def {C : Type u} [Category.{v} C] (X : LBord C) : X = ⟨X.toTBord, X.label⟩ :=
  (rfl)

namespace LBord

variable {C : Type u} [Category.{v} C]

/-- The coordinate 1-truss underlying a labelled object. -/
noncomputable abbrev truss (X : LBord C) : OneTruss X.toTBord.Carrier := X.toTBord.truss

/-- The underlying 1-truss of a labelled object is the 1-truss of its underlying object. -/
theorem truss_def (X : LBord C) : X.truss = X.toTBord.truss :=
  (rfl)

/-- A morphism of labelled coordinate 1-trusses: a labelled bordism. -/
@[ext] structure Hom (X Y : LBord C) where
  /-- The underlying relation. -/
  rel : X.toTBord.Carrier → Y.toTBord.Carrier → Prop
  /-- The relation is a labelled bordism. -/
  labelled : X.truss.LabelledBordism Y.truss X.label Y.label rel

/-- A morphism of labelled coordinate 1-trusses is the morphism built from its relation and its
labelled bordism. -/
theorem Hom_def {X Y : LBord C} (f : Hom X Y) : f = ⟨f.rel, f.labelled⟩ :=
  (rfl)

/-- Morphisms of `LBord C` are equal when their relations and label morphisms agree. -/
lemma hom_ext {X Y : LBord C} {f g : Hom X Y} (hrel : f.rel = g.rel)
    (hmap : ∀ ⦃a⦄ ⦃b⦄ (h : f.rel a b),
      f.labelled.mapRel h = g.labelled.mapRel (hrel ▸ h)) : f = g := by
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
  id_comp := fun {_ _} f =>
    hom_ext f.labelled.isBordism.le_comp fun _ _ h =>
      LabelledBordism.id_comp_mapRel f.labelled h (f.labelled.isBordism.le_comp ▸ h)
  comp_id := fun {_ _} f =>
    hom_ext f.labelled.isBordism.comp_le fun _ _ h =>
      LabelledBordism.comp_id_mapRel f.labelled h (f.labelled.isBordism.comp_le ▸ h)
  assoc := fun {_ _ _ _} f g h =>
    hom_ext Relation.comp_assoc fun _ _ hr =>
      LabelledBordism.comp_assoc_mapRel f.labelled g.labelled h.labelled hr
        (Relation.comp_assoc ▸ hr)

variable {X Y Z : LBord C}

/-- The identity of a labelled 1-truss is its face order, labelled by the given functor. -/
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
  map_id _ := (rfl)
  map_comp _ _ := (rfl)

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
@[expose] def LabelledBordism.mapLabels (G : C ⥤ D) (F : t.LabelledBordism s L L' R) :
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

end OneTruss

namespace LBord

variable {C : Type u} [Category.{v} C] {D : Type*} [Category D]

/-- Change of labels along a functor `G : C ⥤ D`. -/
@[expose] noncomputable def mapLabels (G : C ⥤ D) : LBord C ⥤ LBord D where
  obj X := ⟨X.toTBord, X.label ⋙ G⟩
  map f := ⟨(show Hom _ _ from f).rel, (show Hom _ _ from f).labelled.mapLabels G⟩
  map_id X :=
    hom_ext (C := D) rfl fun a b h => by
      -- `change` unfolds the identity label morphism after change of labels.
      change G.map (X.label.map (homOfLE h)) =
        (X.label ⋙ G).map (homOfLE h)
      rfl
  map_comp f g :=
    hom_ext (C := D) rfl fun a c h => by
      obtain ⟨b, hb, hb'⟩ := id h
      rw [comp_labelled, LabelledBordism.mapLabels_mapRel,
        LabelledBordism.mapRel_comp f.labelled g.labelled h hb hb', G.map_comp]
      rw [comp_labelled (C := D),
        LabelledBordism.mapRel_comp (f.labelled.mapLabels G) (g.labelled.mapLabels G) h hb hb',
        LabelledBordism.mapLabels_mapRel, LabelledBordism.mapLabels_mapRel]

/-- Forgetting labels commutes with change of labels. -/
lemma forget_mapLabels (G : C ⥤ D) : mapLabels G ⋙ forget = forget (C := C) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (TBord.hom_ext rfl))

/-- Change of labels is functorial in the labelling functor: identities. -/
lemma mapLabels_id : mapLabels (𝟭 C) = 𝟭 (LBord C) :=
  Functor.hext (fun X => by
      cases X
      simp [mapLabels, Functor.comp_id]) fun _ _ f =>
    heq_of_eq (hom_ext (C := C) rfl fun _ _ _ => rfl)

/-- Change of labels is functorial in the labelling functor: composition. -/
lemma mapLabels_comp {E : Type*} [Category E] (G : C ⥤ D) (H : D ⥤ E) :
    mapLabels (G ⋙ H) = mapLabels G ⋙ mapLabels H :=
  Functor.hext (fun X => by
      cases X
      simp [mapLabels, Functor.assoc]) fun _ _ f =>
    heq_of_eq (hom_ext (C := E) rfl fun _ _ _ => rfl)

/-- The identity labelled bordism of `X`, followed by a component of a natural transformation of
labels. -/
@[expose] noncomputable def mapLabelsNatIsoApp {G G' : C ⥤ D} (e : G ≅ G') (X : LBord C) :
    (mapLabels G).obj X ⟶ (mapLabels G').obj X where
  rel := (· ≤ ·)
  labelled :=
    { isBordism := X.truss.isBordism_le
      mapRel := fun {a b} (h : a ≤ b) =>
        G.map (X.label.map (homOfLE (show (show X.toTBord.Carrier from a) ≤
            (show X.toTBord.Carrier from b) from h))) ≫
          e.hom.app (X.label.obj (show X.toTBord.Carrier from b))
      map_left := fun {a a'} {b} ha hR => by
        let aX : X.toTBord.Carrier := a
        let aX' : X.toTBord.Carrier := a'
        let bX : X.toTBord.Carrier := b
        have haX : aX ≤ aX' := ha
        have hRX : aX' ≤ bX := hR
        have hcomp : aX ≤ bX := haX.trans hRX
        -- `change` aligns the carriers of `mapLabels` objects with `X.toTBord.Carrier`.
        change ((X.label ⋙ G).map (homOfLE haX) ≫
            (G.map (X.label.map (homOfLE hRX)) ≫ e.hom.app (X.label.obj bX))) =
          G.map (X.label.map (homOfLE hcomp)) ≫ e.hom.app (X.label.obj bX)
        simp only [Functor.comp_map, ← Category.assoc, ← G.map_comp, ← Functor.map_comp,
          homOfLE_comp]
      map_right := fun {a} {b b'} hR hb => by
        let aX : X.toTBord.Carrier := a
        let bX : X.toTBord.Carrier := b
        let bX' : X.toTBord.Carrier := b'
        have hRX : aX ≤ bX := hR
        have hbX : bX ≤ bX' := hb
        have hcomp : aX ≤ bX' := hRX.trans hbX
        -- `change` aligns the carriers of `mapLabels` objects with `X.toTBord.Carrier`.
        change (G.map (X.label.map (homOfLE hRX)) ≫ e.hom.app (X.label.obj bX)) ≫
            G'.map (X.label.map (homOfLE hbX)) =
          G.map (X.label.map (homOfLE hcomp)) ≫ e.hom.app (X.label.obj bX')
        rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, ← G.map_comp, ← Functor.map_comp,
          homOfLE_comp] }

/-- The inverse of `mapLabelsNatIsoApp`. -/
@[expose] noncomputable def mapLabelsNatIsoAppInv {G G' : C ⥤ D} (e : G ≅ G') (X : LBord C) :
    (mapLabels G').obj X ⟶ (mapLabels G).obj X :=
  mapLabelsNatIsoApp e.symm X

/-- The two components of `mapLabelsNatIso` are inverse: the forward-then-inverse composite is
the identity. -/
lemma mapLabelsNatIsoApp_hom_inv_id {G G' : C ⥤ D} (e : G ≅ G') (X : LBord C) :
    mapLabelsNatIsoApp e X ≫ mapLabelsNatIsoAppInv e X = 𝟙 _ := by
  refine hom_ext (C := D) ?_ fun a b h => ?_
  · -- `change` unfolds composition of the two identity relations.
    change Relation.Comp (· ≤ ·) (· ≤ ·) = (· ≤ ·)
    exact X.truss.isBordism_le.le_comp
  · obtain ⟨a', ha, ha'⟩ := id h
    let aX : X.toTBord.Carrier := a
    let aX' : X.toTBord.Carrier := a'
    let bX : X.toTBord.Carrier := b
    have haX : aX ≤ aX' := ha
    have haX' : aX' ≤ bX := ha'
    have hR : aX ≤ bX := haX.trans haX'
    rw [comp_labelled,
      LabelledBordism.mapRel_comp (mapLabelsNatIsoApp e X).labelled
        (mapLabelsNatIsoAppInv e X).labelled h ha ha']
    -- `change` unfolds the two component morphisms on the aligned carriers.
    change (G.map (X.label.map (homOfLE haX)) ≫ e.hom.app (X.label.obj aX')) ≫
        (G'.map (X.label.map (homOfLE haX')) ≫ e.inv.app (X.label.obj bX)) =
      (X.label ⋙ G).map (homOfLE hR)
    rw [Category.assoc, ← e.hom.naturality_assoc, ← Category.assoc, ← G.map_comp,
      ← Functor.map_comp,
      Iso.hom_inv_id_app, Category.comp_id]
    exact congrArg (fun k => (X.label ⋙ G).map k) (Subsingleton.elim _ _)

/-- The two components of `mapLabelsNatIso` are inverse: the inverse-then-forward composite is
the identity. -/
lemma mapLabelsNatIsoApp_inv_hom_id {G G' : C ⥤ D} (e : G ≅ G') (X : LBord C) :
    mapLabelsNatIsoAppInv e X ≫ mapLabelsNatIsoApp e X = 𝟙 _ :=
  mapLabelsNatIsoApp_hom_inv_id e.symm X

/-- A natural isomorphism of labelling functors induces a natural isomorphism of change-of-label
functors. -/
@[expose] noncomputable def mapLabelsNatIso {G G' : C ⥤ D} (e : G ≅ G') :
    mapLabels G ≅ mapLabels G' :=
  NatIso.ofComponents (fun X =>
    { hom := mapLabelsNatIsoApp e X
      inv := mapLabelsNatIsoAppInv e X
      hom_inv_id := mapLabelsNatIsoApp_hom_inv_id e X
      inv_hom_id := mapLabelsNatIsoApp_inv_hom_id e X })
    (fun {X Y} f => by
      refine hom_ext (C := D) ?_ fun a c h => ?_
      · -- `change` unfolds the two composites of `f` with the identity relations.
        change Relation.Comp f.rel (· ≤ ·) = Relation.Comp (· ≤ ·) f.rel
        exact f.labelled.isBordism.comp_le.trans f.labelled.isBordism.le_comp.symm
      · obtain ⟨b, hb, hb'⟩ := id h
        have hfac : f.rel a c := f.labelled.isBordism.mono le_rfl hb hb'
        have hR : Relation.Comp (· ≤ ·) f.rel a c := ⟨a, le_rfl, hfac⟩
        obtain ⟨a', ha, ha'⟩ := id hR
        rw [comp_labelled, comp_labelled,
          LabelledBordism.mapRel_comp ((mapLabels G).map f).labelled
            (mapLabelsNatIsoApp e Y).labelled h hb hb',
          LabelledBordism.mapRel_comp (mapLabelsNatIsoApp e X).labelled
            ((mapLabels G').map f).labelled hR ha ha']
        let aX : X.toTBord.Carrier := a
        let aX' : X.toTBord.Carrier := a'
        let bY : Y.toTBord.Carrier := b
        let cY : Y.toTBord.Carrier := c
        have haX : aX ≤ aX' := ha
        have hbY : bY ≤ cY := hb'
        -- `change` unfolds the two sides of the naturality square on aligned carriers.
        change (G.map (f.labelled.mapRel hb) ≫
            (G.map (Y.label.map (homOfLE hbY)) ≫ e.hom.app (Y.label.obj cY))) =
          (G.map (X.label.map (homOfLE haX)) ≫ e.hom.app (X.label.obj aX')) ≫
            G'.map (f.labelled.mapRel ha')
        rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, ← Category.assoc, ← G.map_comp,
          ← G.map_comp]
        exact congrArg (· ≫ e.hom.app _) (congrArg G.map
          ((f.labelled.map_right hb hbY).trans (f.labelled.map_left haX ha').symm)))

end LBord

/-! ### Preorder labels -/

section PreorderLabels

variable {C : Type u} [Preorder C]
variable {T S : Type*} [PartialOrder T] [PartialOrder S]
variable {t : OneTruss T} {s : OneTruss S} {R : T → S → Prop}
variable {L : T ⥤ C} {L' : S ⥤ C}

/-- For a preorder of labels, a labelled bordism is a bordism along which labels increase. -/
lemma LabelledBordism.nonempty_iff_le : Nonempty (t.LabelledBordism s L L' R) ↔
      t.IsBordism s R ∧ ∀ ⦃a : T⦄ ⦃b : S⦄, R a b → L.obj a ≤ L'.obj b := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.isBordism, fun {_ _} hR => leOfHom (F.mapRel hR)⟩
  · rintro ⟨h, hle⟩
    refine ⟨⟨h, fun {_ _} hR => homOfLE (hle hR), ?_, ?_⟩⟩
    · intros
      exact Subsingleton.elim _ _
    · intros
      exact Subsingleton.elim _ _

end PreorderLabels

/-! ### Preorder labels: the wide subcategory -/

section PreorderCategory

variable {C : Type u} [Preorder C]

/-- The category of `C`-labelled coordinate 1-trusses with **all** bordisms as morphisms, ignoring
the labels. Its objects are those of `LBord C`, and a morphism is any morphism of `TBord`. -/
@[expose] def LBord.AllBordisms (C : Type u) [Preorder C] : Type u := LBord C

noncomputable instance : Category (LBord.AllBordisms C) where
  Hom X Y := (LBord.toTBord X : TBord) ⟶ (LBord.toTBord Y : TBord)
  id X := 𝟙 (LBord.toTBord X : TBord)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

namespace LBord

/-- For a preorder `C`, forgetting the label morphisms sends `LBord C` into the category of all
bordisms between labelled 1-trusses. -/
@[expose] noncomputable def toAllBordisms : LBord C ⥤ LBord.AllBordisms C where
  obj X := X
  map f := forget.map f
  map_id X := forget.map_id X
  map_comp f g := forget.map_comp f g

/-- `LBord.toAllBordisms` keeps every labelled 1-truss. -/
@[simp] lemma toAllBordisms_obj (X : LBord C) : (toAllBordisms (C := C)).obj X = X := (rfl)

/-- The underlying bordism in `LBord.AllBordisms C` is the one obtained by forgetting labels. -/
@[simp] lemma toAllBordisms_map {X Y : LBord C} (f : X ⟶ Y) :
    (show X.toTBord ⟶ Y.toTBord from (toAllBordisms (C := C)).map f) = forget.map f :=
  (rfl)

/-- For a preorder of labels, a labelled bordism is determined by its underlying bordism. -/
instance : (toAllBordisms (C := C)).Faithful where
  map_injective {X Y} f g h := by
    have hr : f.rel = g.rel := congrArg TBord.Hom.rel h
    exact hom_ext hr fun _ _ _ => Subsingleton.elim _ _

/-- **For a preorder `C`, `LBord C` is a wide subcategory** of the category of labelled 1-trusses
and all bordisms: every object is in the image, and a bordism `R` comes from a labelled bordism
exactly when `L(a) ≤ L'(b)` whenever `R(a, b)`. -/
theorem toAllBordisms_wide : Function.Bijective (toAllBordisms (C := C)).obj ∧
      ∀ (X Y : LBord C) (g : X.toTBord ⟶ Y.toTBord),
        (∃ f : X ⟶ Y, forget.map f = g) ↔ ∀ a b, g.rel a b → X.label.obj a ≤ Y.label.obj b := by
  refine ⟨⟨fun _ _ h => h, fun X => ⟨X, rfl⟩⟩, fun X Y g => ?_⟩
  constructor
  · rintro ⟨f, rfl⟩ a b h
    exact leOfHom (f.labelled.mapRel h)
  · intro h
    obtain ⟨F⟩ := (LabelledBordism.nonempty_iff_le (L := X.label) (L' := Y.label)).2
      ⟨g.isBordism, fun _ _ hab => h _ _ hab⟩
    exact ⟨⟨g.rel, F⟩, TBord.hom_ext rfl⟩

end LBord

end PreorderCategory

/-! ### Examples -/

section Examples

namespace LBord

/-- The coordinate 1-truss `X` with every element labelled by the same object `c` of `Fin 2`,
where `Fin 2` is the walking arrow `0 ⟶ 1`. -/
abbrev constLabelled (X : TBord) (c : Fin 2) : LBord (Fin 2) :=
  ⟨X, { obj := fun _ => c, map := fun _ => 𝟙 c }⟩

/-- A constantly labelled 1-truss is the 1-truss with the constant labelling functor. -/
theorem constLabelled_def (X : TBord) (c : Fin 2) :
    constLabelled X c = ⟨X, { obj := fun _ => c, map := fun _ => 𝟙 c }⟩ :=
  (rfl)

/-- Every element of a constantly labelled 1-truss has the chosen label. -/
@[simp] lemma constLabelled_label_obj (X : TBord) (c : Fin 2) (a : X.Carrier) :
    (constLabelled X c).label.obj a = c :=
  (rfl)

/-- With labels in the walking arrow `0 ⟶ 1` of `Fin 2`, there is exactly one labelled bordism
from the trivial open 1-truss labelled `0` to the trivial closed 1-truss labelled `1`. -/
theorem existsUnique_constLabelled_zero_one :
    ∃! _f : constLabelled TBord.trivialOpen 0 ⟶ constLabelled TBord.trivialClosed 1, True := by
  let g := TBord.isInitialTrivialOpen.to TBord.trivialClosed
  let F : TBord.trivialOpen.truss.LabelledBordism TBord.trivialClosed.truss
      (constLabelled TBord.trivialOpen 0).label (constLabelled TBord.trivialClosed 1).label g.rel :=
    { isBordism := g.isBordism
      mapRel := fun _ _ _ => homOfLE (show (0 : Fin 2) ≤ 1 by decide)
      map_left := fun _ _ _ _ _ => Subsingleton.elim _ _
      map_right := fun _ _ _ _ _ => Subsingleton.elim _ _ }
  refine ⟨⟨g.rel, F⟩, trivial, fun f _ => ?_⟩
  have hr : f.rel = g.rel := by
    funext a b
    exact propext ⟨fun _ => TBord.rel_of_trivialOpen g.isBordism a b,
      fun _ => TBord.rel_of_trivialOpen f.labelled.isBordism a b⟩
  exact hom_ext hr fun _ _ _ => Subsingleton.elim _ _

/-- With the labels exchanged, there is no labelled bordism from the trivial open 1-truss labelled
`1` to the trivial closed 1-truss labelled `0`. -/
theorem isEmpty_constLabelled_one_zero :
    IsEmpty (constLabelled TBord.trivialOpen 1 ⟶ constLabelled TBord.trivialClosed 0) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab⟩ := f.labelled.isBordism.nonempty
  have h : (1 : Fin 2) ≤ 0 := leOfHom (f.labelled.mapRel hab)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

/-- The open 1-truss `𝕋(3, 1)`: two regular endpoints and one singular middle element. -/
@[expose] def threeOpen : TBord := ⟨3, 1, by decide⟩

/-- `LBord.threeOpen` has three elements. -/
@[simp] lemma threeOpen_card : threeOpen.card = 3 := (rfl)

/-- The first element of `LBord.threeOpen` is regular. -/
@[simp] lemma threeOpen_dim : threeOpen.dim = 1 := (rfl)

/-- Lift an underlying bordism between constantly labelled coordinate 1-trusses when the source
label is at most the target label. -/
private def constLift {X Y : TBord} {c c' : Fin 2} (hc : c ≤ c') (g : X ⟶ Y) :
    constLabelled X c ⟶ constLabelled Y c' :=
  ⟨g.rel,
    { isBordism := g.isBordism
      mapRel := fun _ _ _ => homOfLE hc
      map_left := fun _ _ _ _ _ => Subsingleton.elim _ _
      map_right := fun _ _ _ _ _ => Subsingleton.elim _ _ }⟩

private lemma constLabelled_hom_ext {X Y : TBord} {c c' : Fin 2}
    {f g : constLabelled X c ⟶ constLabelled Y c'}
    (hf : ∀ a b, f.rel a b) (hg : ∀ a b, g.rel a b) : f = g :=
  hom_ext (funext₂ fun a b => propext ⟨fun _ => hg a b, fun _ => hf a b⟩)
    fun _ _ _ => Subsingleton.elim _ _

/-- There exist labelled bordisms from `𝕋(1, 1)` to `𝕋(3, 1)`, both labelled `c`, and from
`𝕋(3, 1)` to the trivial closed 1-truss labelled `c' ≥ c`. Both are unique. Their composite
relates the regular element to the point through every one of the three middle elements, and all
the composite label morphisms agree. -/
theorem constLabelled_comp_threeOpen {c c' : Fin 2} (hc : c ≤ c') :
    ∃ (f : constLabelled TBord.trivialOpen c ⟶ constLabelled threeOpen c)
      (g : constLabelled threeOpen c ⟶ constLabelled TBord.trivialClosed c'),
      (∀ f', f' = f) ∧ (∀ g', g' = g) ∧
      ∀ (a : (constLabelled TBord.trivialOpen c).toTBord.Carrier)
        (z : (constLabelled TBord.trivialClosed c').toTBord.Carrier),
        ∃ h : (f ≫ g).rel a z,
          ∀ b b' : (constLabelled threeOpen c).toTBord.Carrier,
            ∃ (h₁ : f.rel a b) (h₂ : g.rel b z) (h₁' : f.rel a b') (h₂' : g.rel b' z),
              (f ≫ g).labelled.mapRel h = f.labelled.mapRel h₁ ≫ g.labelled.mapRel h₂ ∧
              f.labelled.mapRel h₁ ≫ g.labelled.mapRel h₂ =
                f.labelled.mapRel h₁' ≫ g.labelled.mapRel h₂' := by
  let f := constLift (le_refl c) (TBord.isInitialTrivialOpen.to threeOpen)
  let g := constLift hc (TBord.isTerminalTrivialClosed.from threeOpen)
  have hf : ∀ a b, f.rel a b := TBord.rel_of_trivialOpen f.labelled.isBordism
  have hg : ∀ a b, g.rel a b := TBord.rel_of_trivialClosed g.labelled.isBordism
  refine ⟨f, g, fun f' => constLabelled_hom_ext (TBord.rel_of_trivialOpen f'.labelled.isBordism) hf,
    fun g' => constLabelled_hom_ext (TBord.rel_of_trivialClosed g'.labelled.isBordism) hg, ?_⟩
  intro a z
  let b₀ : threeOpen.Carrier := threeOpen.truss.endMin
  have h : (f ≫ g).rel a z := ⟨b₀, hf a b₀, hg b₀ z⟩
  refine ⟨h, fun b b' => ⟨hf a b, hg b z, hf a b', hg b' z, ?_, Subsingleton.elim _ _⟩⟩
  rw [comp_labelled]
  exact LabelledBordism.mapRel_comp f.labelled g.labelled h (hf a b) (hg b z)

end LBord

end Examples

end TauCeti
