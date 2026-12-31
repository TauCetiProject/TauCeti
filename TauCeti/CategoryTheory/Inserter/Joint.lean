/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Pi.Basic
public import TauCeti.CategoryTheory.Inserter.UniversalProperty

/-!
# Joint inserters

Let `F i, G i : K ⥤ L i` be a family of pairs of parallel functors, whose targets may depend on `i`.
An object of the joint inserter `JointInserter F G` is an object `X` of `K` with a map
`(F i).obj X ⟶ (G i).obj X` for every `i`; a morphism is a morphism of `K` that commutes with all
these maps.

The joint inserter is defined as the inserter of the two functors `K ⥤ ∀ i, L i` with components
`F i` and `G i`. All results on inserters therefore apply to it, with `Inserter.proj` as the
projection to `K`. This file gives the description by components.

## Main definitions

* `JointInserter F G`: the joint inserter.
* `JointInserter.mk`, `JointInserter.str`, `JointInserter.homMk`: objects and morphisms in terms of
  the components.
* `JointInserter.toInserter`: the functor to the inserter of `F i` and `G i`.
* `JointInserter.lift`: the functor to the joint inserter given by a functor `H` to `K` and natural
  transformations `H ⋙ F i ⟶ H ⋙ G i`.

## References

* L. Positselski, *Notes on limits of accessible categories*, arXiv:2310.16773, Remark 4.6.
-/

public section

namespace CategoryTheory

universe t v₁ v₂ u₁ u₂

variable {ι : Type t} {K : Type u₁} [Category.{v₁} K] {L : ι → Type u₂} [∀ i, Category.{v₂} (L i)]

/-- The joint inserter of a family of pairs of parallel functors `F i, G i : K ⥤ L i`: the inserter
of the functors `K ⥤ ∀ i, L i` with components `F i` and `G i`. -/
abbrev JointInserter (F G : ∀ i, K ⥤ L i) : Type _ :=
  Inserter (Functor.pi' F) (Functor.pi' G)

namespace JointInserter

variable {F G : ∀ i, K ⥤ L i}

/-- The `i`-th structure map of an object of the joint inserter. -/
def str (E : JointInserter F G) (i : ι) : (F i).obj E.obj ⟶ (G i).obj E.obj := E.hom i

/-- The components of the structure map of `E`, as an object of the inserter of the two functors to
the product, are the structure maps `E.str i`. -/
@[simp]
lemma hom_apply (E : JointInserter F G) (i : ι) : E.hom i = E.str i := (rfl)

/-- The object of the joint inserter given by an object of `K` and a family of structure maps. The
body is exposed since the statement of `mk_str` needs the value of the underlying object. -/
@[expose]
def mk (X : K) (s : ∀ i, (F i).obj X ⟶ (G i).obj X) : JointInserter F G where
  obj := X
  hom := s

@[simp]
lemma mk_obj (X : K) (s : ∀ i, (F i).obj X ⟶ (G i).obj X) : (mk X s).obj = X := rfl

@[simp]
lemma mk_str (X : K) (s : ∀ i, (F i).obj X ⟶ (G i).obj X) (i : ι) : (mk X s).str i = s i := (rfl)

/-- An object of the joint inserter is determined by its underlying object and its structure
maps. -/
@[simp]
lemma mk_obj_str (E : JointInserter F G) : mk E.obj E.str = E := (rfl)

/-- A morphism of the joint inserter commutes with every structure map. -/
@[reassoc (attr := simp, grind _=_)]
lemma map_hom_comp_str {E E' : JointInserter F G} (f : E ⟶ E') (i : ι) :
    (F i).map f.hom ≫ E'.str i = E.str i ≫ (G i).map f.hom :=
  congrFun (Inserter.comm f) i

/-- A map of `K` that commutes with every structure map is a morphism of the joint inserter. -/
def homMk {E E' : JointInserter F G} (f : E.obj ⟶ E'.obj)
    (hf : ∀ i, (F i).map f ≫ E'.str i = E.str i ≫ (G i).map f) : E ⟶ E' where
  hom := f
  comm := funext hf

@[simp]
lemma homMk_hom {E E' : JointInserter F G} (f : E.obj ⟶ E'.obj)
    (hf : ∀ i, (F i).map f ≫ E'.str i = E.str i ≫ (G i).map f) : (homMk f hf).hom = f := (rfl)

variable (F G) in
/-- The functor from the joint inserter to the inserter of `F i` and `G i`, which forgets the other
structure maps. The body is exposed since the statement of `toInserter_map_hom` needs the values on
objects. -/
@[expose]
def toInserter (i : ι) : JointInserter F G ⥤ Inserter (F i) (G i) :=
  Inserter.lift (F i) (G i) (Inserter.proj _ _)
    (Functor.whiskerRight (Inserter.τ _ _) (Pi.eval L i))

@[simp]
lemma toInserter_comp_proj (i : ι) :
    toInserter F G i ⋙ Inserter.proj (F i) (G i) =
      Inserter.proj (Functor.pi' F) (Functor.pi' G) := (rfl)

@[simp]
lemma toInserter_obj_obj (i : ι) (E : JointInserter F G) :
    ((toInserter F G i).obj E).obj = E.obj := rfl

@[simp]
lemma toInserter_obj_hom (i : ι) (E : JointInserter F G) :
    ((toInserter F G i).obj E).hom = E.str i := (rfl)

@[simp]
lemma toInserter_map_hom (i : ι) {E E' : JointInserter F G} (f : E ⟶ E') :
    ((toInserter F G i).map f).hom = f.hom := rfl

/-- The functor to the joint inserter given by a functor `H` to `K` and a natural transformation
`H ⋙ F i ⟶ H ⋙ G i` for every `i`. The body is exposed since the statement of `lift_map_hom` needs
the values on objects. -/
@[expose]
def lift {X : Type*} [Category* X] (H : X ⥤ K) (α : ∀ i, H ⋙ F i ⟶ H ⋙ G i) :
    X ⥤ JointInserter F G :=
  Inserter.lift _ _ H (NatTrans.pi' α)

section Lift

variable {X : Type*} [Category* X] (H : X ⥤ K) (α : ∀ i, H ⋙ F i ⟶ H ⋙ G i)

@[simp]
lemma lift_obj (x : X) : (lift H α).obj x = mk (H.obj x) fun i ↦ (α i).app x := rfl

@[simp]
lemma lift_map_hom {x y : X} (f : x ⟶ y) : ((lift H α).map f).hom = H.map f := rfl

@[simp]
lemma lift_comp_proj : lift H α ⋙ Inserter.proj (Functor.pi' F) (Functor.pi' G) = H := (rfl)

/-- The `i`-th component of `lift H α` is the functor to the inserter of `F i` and `G i` given by
`H` and `α i`. -/
@[simp]
lemma lift_comp_toInserter (i : ι) :
    lift H α ⋙ toInserter F G i = Inserter.lift (F i) (G i) H (α i) := (rfl)

/-- A functor to the joint inserter is the lift of its composite with the projection to `K` and of
the structure transformations of its composites with the functors to the single inserters. -/
@[simp]
lemma lift_whiskerLeft_τ (J : X ⥤ JointInserter F G) :
    lift (J ⋙ Inserter.proj (Functor.pi' F) (Functor.pi' G))
      (fun i ↦ Functor.whiskerLeft (J ⋙ toInserter F G i) (Inserter.τ (F i) (G i))) = J := (rfl)

end Lift

end JointInserter

end CategoryTheory
