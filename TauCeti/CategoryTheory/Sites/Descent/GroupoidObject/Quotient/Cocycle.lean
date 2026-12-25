/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Basic
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient

/-!
# Objects of a quotient stack as cocycles

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets. An object of the
quotient stack `[X/R]` over `U` is a descent datum along a covering family `(X i ⟶ U)`: sections
`x i` of `X` over the members of the family, and over every `T` with local sections `a : T ⟶ X i`
and `b : T ⟶ X j` lying over the same `T ⟶ U`, an arrow of `R` over `T` from `x i|_T` to `x j|_T`.
These arrows are compatible with restriction, are identities for `a = b`, and compose. A morphism
of such objects is likewise a compatible family of arrows of `R`.

This file describes the objects and morphisms of `Stackification.Obj J (toPseudofunctor G) U`,
which are those of the fibre of `TauCeti.Stack.quotient J G` over `U`, in these terms, so that they
can be constructed and compared by equations between sections of `R` alone. All the comparison
isomorphisms of the pseudofunctor of `G` are identity arrows and do not appear.

## Main declarations

* `TauCeti.Stack.quotient.sec`, `TauCeti.Stack.quotient.transition`: the sections of `X` and the
  transition arrows of an object of `[X/R]`.
* `TauCeti.Stack.quotient.ofCocycle`: the object of `[X/R]` with given sections and transition
  arrows.
* `TauCeti.Stack.quotient.arrow`: the arrows of a morphism of `[X/R]`, which determine it
  (`TauCeti.Stack.quotient.hom_ext_arrow`), with `TauCeti.Stack.quotient.arrow_id`,
  `TauCeti.Stack.quotient.arrow_comp`.
* `TauCeti.Stack.quotient.homOfArrow`: the morphism of `[X/R]` with given arrows.
* `TauCeti.Stack.quotient.sec_toObjFunctor_obj`,
  `TauCeti.Stack.quotient.transition_toObjFunctor_obj` and
  `TauCeti.Stack.quotient.arrow_toObjFunctor_map`: the values in these terms of the functor
  `TauCeti.Stack.Stackification.Obj.toObjFunctor` from the sections of `G` to the fibre of `[X/R]`,
  which is the projection on objects (`TauCeti.Stack.quotient.π_app_obj`), with
  `TauCeti.Stack.quotient.homToUnit` constructing morphisms to its values.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
-/

public noncomputable section

universe w' w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor LocallyDiscreteOpToCat
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

open Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : GroupoidObject.{w} C} {U V : C}

section Obj

/-- The section of `X` over the member `A.X i` of the covering family of an object `A` of the
quotient stack `[X/R]`. -/
def sec (A : Obj.{w} J (toPseudofunctor.{w'} G) U) (i : A.ι) : G.X.obj (op (A.X i)) :=
  (A.D.obj i).as

/-- The transition arrow of an object `A` of the quotient stack `[X/R]` at local sections `a` and
`b` of its covering family over the same morphism to `U`: an arrow of `R` from the restriction
along `a` of the section `sec A i` to the restriction along `b` of `sec A j`. -/
def transition (A : Obj.{w} J (toPseudofunctor.{w'} G) U) ⦃T : C⦄ ⦃i j : A.ι⦄ (a : T ⟶ A.X i)
    (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) : G.R.obj (op T) :=
  (A.D.hom (a ≫ A.f i) a b rfl h.symm).arr

variable (A : Obj.{w} J (toPseudofunctor.{w'} G) U)

/-- The sections of `X` underlying the objects of the descent datum of `A` are `sec A i`. -/
@[simp]
lemma D_obj_as (i : A.ι) : (A.D.obj i).as = sec A i :=
  (rfl)

/-- The arrows underlying the descent isomorphisms of `A` are its transition arrows. -/
@[simp]
lemma D_hom_arr ⦃T : C⦄ ⦃i j : A.ι⦄ (q : T ⟶ U) (a : T ⟶ A.X i) (b : T ⟶ A.X j)
    (ha : a ≫ A.f i = q) (hb : b ≫ A.f j = q) :
    (A.D.hom q a b ha hb).arr = transition A a b (ha.trans hb.symm) := by
  subst ha
  rfl

variable ⦃T : C⦄ ⦃i j k : A.ι⦄

/-- The source of a transition arrow. -/
@[simp]
lemma s_transition (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) :
    G.s.app _ (transition A a b h) = G.X.map a.op (sec A i) :=
  (A.D.hom (a ≫ A.f i) a b rfl h.symm).s_arr.trans (toPseudofunctor_map_obj_as _ _)

/-- The target of a transition arrow. -/
@[simp]
lemma t_transition (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) :
    G.t.app _ (transition A a b h) = G.X.map b.op (sec A j) :=
  (A.D.hom (a ≫ A.f i) a b rfl h.symm).t_arr.trans (toPseudofunctor_map_obj_as _ _)

/-- Transition arrows are compatible with restriction. -/
@[simp]
lemma map_transition (a : T ⟶ A.X i) (b : T ⟶ A.X j) (h : a ≫ A.f i = b ≫ A.f j) ⦃T' : C⦄
    (g : T' ⟶ T) :
    G.R.map g.op (transition A a b h) =
      transition A (g ≫ a) (g ≫ b) (Category.comp_comp_eq_of_eq g h) := by
  rw [transition, ← pullHom_arr _ g (g ≫ a) (g ≫ b) rfl rfl,
    A.D.pullHom_hom g _ (g ≫ a ≫ A.f i) rfl _ _ rfl h.symm _ _ rfl rfl, D_hom_arr]

/-- The transition arrow between a local section and itself is an identity arrow. -/
@[simp]
lemma transition_self (a : T ⟶ A.X i) (h : a ≫ A.f i = a ≫ A.f i) :
    transition A a a h = G.e.app _ (G.X.map a.op (sec A i)) := by
  rw [transition, A.D.hom_self _ _ rfl, toPseudofunctor_id_arr, toPseudofunctor_map_obj_as]
  rfl

/-- Transition arrows compose. -/
@[simp]
lemma c_transition_transition (a : T ⟶ A.X i) (b : T ⟶ A.X j) (b' : T ⟶ A.X k)
    (h : a ≫ A.f i = b ≫ A.f j) (h' : b ≫ A.f j = b' ≫ A.f k)
    (H : G.t.app _ (transition A a b h) = G.s.app _ (transition A b b' h')) :
    G.c (transition A a b h) (transition A b b' h') H = transition A a b' (h.trans h') := by
  have := congrArg Fiber.Hom.arr
    (A.D.hom_comp (a ≫ A.f i) a b b' rfl h.symm (h.trans h').symm)
  simpa only [toPseudofunctor_comp_arr, D_hom_arr] using this

end Obj

section OfCocycle

variable {ι : Type w} {X : ι → C} (f : ∀ i, X i ⟶ U) (hf : Sieve.ofArrows X f ∈ J U)
  (x : ∀ i, G.X.obj (op (X i)))
  (r : ∀ ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j), a ≫ f i = b ≫ f j → G.R.obj (op T))
  (s_r : ∀ ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j) (h : a ≫ f i = b ≫ f j),
    G.s.app _ (r a b h) = G.X.map a.op (x i))
  (t_r : ∀ ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j) (h : a ≫ f i = b ≫ f j),
    G.t.app _ (r a b h) = G.X.map b.op (x j))
  (map_r : ∀ ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j) (h : a ≫ f i = b ≫ f j) ⦃T' : C⦄
    (g : T' ⟶ T), G.R.map g.op (r a b h) =
      r (g ≫ a) (g ≫ b) (Category.comp_comp_eq_of_eq g h))
  (r_self : ∀ ⦃T : C⦄ ⦃i : ι⦄ (a : T ⟶ X i), r a a rfl = G.e.app _ (G.X.map a.op (x i)))
  (c_r : ∀ ⦃T : C⦄ ⦃i j k : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j) (b' : T ⟶ X k)
    (h : a ≫ f i = b ≫ f j) (h' : b ≫ f j = b' ≫ f k),
    G.c (r a b h) (r b b' h') ((t_r a b h).trans (s_r b b' h').symm) = r a b' (h.trans h'))

include t_r map_r r_self c_r in
/-- The descent datum for the prestack of `G` along a family `f`, given by sections `x i` of `X`
over its members and transition arrows `r a b` of `R`, which are compatible with restriction, are
identity arrows for `a = b` and compose. -/
def descentDataOfCocycle : (toPseudofunctor.{w'} G).DescentData f where
  obj i := ⟨x i⟩
  hom T q i j a b ha hb :=
    ⟨r a b (ha.trans hb.symm), (s_r _ _ _).trans (toPseudofunctor_map_obj_as _ _).symm,
      (t_r _ _ _).trans (toPseudofunctor_map_obj_as _ _).symm⟩
  pullHom_hom T' T g q q' hq i j a b ha hb ga gb hga hgb := by
    subst hga hgb
    exact Fiber.hom_ext ((pullHom_arr _ g _ _ rfl rfl).trans (map_r a b _ g))
  hom_self T q i a ha := Fiber.hom_ext ((r_self a).trans
    (congrArg _ (toPseudofunctor_map_obj_as _ _).symm))
  hom_comp T q i j k a b b' ha hb hb' := Fiber.hom_ext (c_r a b b' _ _)

/-- The object over the member `X i` of the family of the descent datum given by a cocycle is the
section `x i`. -/
@[simp]
lemma descentDataOfCocycle_obj (i : ι) :
    (descentDataOfCocycle.{w'} f x r s_r t_r map_r r_self c_r).obj i = ⟨x i⟩ :=
  (rfl)

/-- The arrows underlying the gluing morphisms of the descent datum given by a cocycle are the given
transition arrows. -/
@[simp]
lemma descentDataOfCocycle_hom_arr ⦃T : C⦄ ⦃i j : ι⦄ (q : T ⟶ U) (a : T ⟶ X i) (b : T ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    ((descentDataOfCocycle.{w'} f x r s_r t_r map_r r_self c_r).hom q a b ha hb).arr =
      r a b (ha.trans hb.symm) :=
  (rfl)

/-- The object of the quotient stack `[X/R]` over `U` given by a covering family `f`, sections
`x i` of `X` over its members and transition arrows `r a b` of `R`, which are compatible with
restriction, are identity arrows for `a = b` and compose. -/
abbrev ofCocycle : Obj.{w} J (toPseudofunctor.{w'} G) U :=
  ⟨ι, X, f, hf, descentDataOfCocycle.{w'} f x r s_r t_r map_r r_self c_r⟩

/-- The sections of `ofCocycle` are the given ones. -/
@[simp]
lemma sec_ofCocycle (i : ι) : sec (ofCocycle.{w'} f hf x r s_r t_r map_r r_self c_r) i = x i :=
  (rfl)

/-- The transition arrows of `ofCocycle` are the given ones. -/
@[simp]
lemma transition_ofCocycle ⦃T : C⦄ ⦃i j : ι⦄ (a : T ⟶ X i) (b : T ⟶ X j)
    (h : a ≫ f i = b ≫ f j) :
    transition (ofCocycle.{w'} f hf x r s_r t_r map_r r_self c_r) a b h = r a b h :=
  (rfl)

end OfCocycle

section Hom

variable [HasPullbacks C] {A B D : Obj.{w} J (toPseudofunctor.{w'} G) U}

/-- The arrow of `R` over `T` given by a morphism `φ : A ⟶ B` of the quotient stack `[X/R]` at local
sections `a` of `A` and `b` of `B` over the same morphism to `U`. -/
def arrow [(toPseudofunctor.{w'} G).IsPrestack J] (φ : A ⟶ B) ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄
    (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) : G.R.obj (op T) :=
  (Obj.Hom.app φ a b h).arr

variable [(toPseudofunctor.{w'} G).IsPrestack J] (φ : A ⟶ B) (ψ : B ⟶ D)
  ⦃T : C⦄ ⦃i i' : A.ι⦄ ⦃j j' : B.ι⦄ ⦃k : D.ι⦄

/-- The arrow underlying a local evaluation of a morphism is given by `arrow`. -/
@[simp]
lemma app_arr (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    (Obj.Hom.app φ a b h).arr = arrow φ a b h :=
  (rfl)

/-- The source of an arrow of a morphism of the quotient stack. -/
@[simp]
lemma s_arrow (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    G.s.app _ (arrow φ a b h) = G.X.map a.op (sec A i) :=
  (Obj.Hom.app φ a b h).s_arr.trans (toPseudofunctor_map_obj_as _ _)

/-- The target of an arrow of a morphism of the quotient stack. -/
@[simp]
lemma t_arrow (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    G.t.app _ (arrow φ a b h) = G.X.map b.op (sec B j) :=
  (Obj.Hom.app φ a b h).t_arr.trans (toPseudofunctor_map_obj_as _ _)

/-- The arrows of a morphism of the quotient stack are compatible with restriction. -/
@[simp]
lemma map_arrow (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) ⦃T' : C⦄
    (g : T' ⟶ T) :
    G.R.map g.op (arrow φ a b h) =
      arrow φ (g ≫ a) (g ≫ b) (Category.comp_comp_eq_of_eq g h) := by
  rw [arrow, ← pullHom_arr _ g (g ≫ a) (g ≫ b) rfl rfl, Obj.Hom.pullHom_app, app_arr]

/-- A transition arrow of the source followed by an arrow of a morphism is an arrow of the
morphism. -/
@[simp]
lemma c_transition_arrow (a : T ⟶ A.X i) (a' : T ⟶ A.X i') (b : T ⟶ B.X j)
    (h : a ≫ A.f i = a' ≫ A.f i') (h' : a' ≫ A.f i' = b ≫ B.f j)
    (H : G.t.app _ (transition A a a' h) = G.s.app _ (arrow φ a' b h')) :
    G.c (transition A a a' h) (arrow φ a' b h') H = arrow φ a b (h.trans h') :=
  congrArg Fiber.Hom.arr (Obj.Hom.descentData_hom_comp_app φ (a ≫ A.f i) a a' b rfl h.symm h')

/-- An arrow of a morphism followed by a transition arrow of the target is an arrow of the
morphism. -/
@[simp]
lemma c_arrow_transition (a : T ⟶ A.X i) (b : T ⟶ B.X j) (b' : T ⟶ B.X j')
    (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = b' ≫ B.f j')
    (H : G.t.app _ (arrow φ a b h) = G.s.app _ (transition B b b' h')) :
    G.c (arrow φ a b h) (transition B b b' h') H = arrow φ a b' (h.trans h') :=
  congrArg Fiber.Hom.arr (Obj.Hom.app_comp_descentData_hom φ (b ≫ B.f j) a b b' h rfl h'.symm)

/-- The arrows of the identity are the transition arrows. -/
@[simp]
lemma arrow_id (a : T ⟶ A.X i) (a' : T ⟶ A.X i') (h : a ≫ A.f i = a' ≫ A.f i') :
    arrow (𝟙 A) a a' h = transition A a a' h :=
  congrArg Fiber.Hom.arr (Obj.id_app A a a' h)

/-- The arrow of a composite is the composite of arrows through any local section `b` of the
intermediate object. -/
lemma arrow_comp (a : T ⟶ A.X i) (b : T ⟶ B.X j) (d : T ⟶ D.X k)
    (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = d ≫ D.f k) :
    arrow (φ ≫ ψ) a d (h.trans h') =
      G.c (arrow φ a b h) (arrow ψ b d h') ((t_arrow φ a b h).trans (s_arrow ψ b d h').symm) :=
  congrArg Fiber.Hom.arr (Obj.comp_app φ ψ a b d (h.trans h') h h')

/-- If the arrow of `φ` at `a` and `b` is an identity arrow, then the arrows of `φ ≫ ψ` at `a` are
those of `ψ` at `b`. -/
lemma arrow_comp_of_left (a : T ⟶ A.X i) (b : T ⟶ B.X j) (d : T ⟶ D.X k)
    (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = d ≫ D.f k)
    (hφ : arrow φ a b h = G.e.app _ (G.X.map a.op (sec A i))) :
    arrow (φ ≫ ψ) a d (h.trans h') = arrow ψ b d h' := by
  simp only [arrow_comp φ ψ a b d h h', hφ, e_c']

/-- If the arrow of `ψ` at `b` and `d` is an identity arrow, then the arrows of `φ ≫ ψ` at `d` are
those of `φ` at `b`. -/
lemma arrow_comp_of_right (a : T ⟶ A.X i) (b : T ⟶ B.X j) (d : T ⟶ D.X k)
    (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = d ≫ D.f k)
    (hψ : arrow ψ b d h' = G.e.app _ (G.X.map b.op (sec B j))) :
    arrow (φ ≫ ψ) a d (h.trans h') = arrow φ a b h := by
  simp only [arrow_comp φ ψ a b d h h', hψ, c_e']

variable {φ} in
/-- Morphisms of the quotient stack are determined by their arrows. -/
lemma hom_ext_arrow {φ' : A ⟶ B}
    (H : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
      (h : a ≫ A.f i = b ≫ B.f j), arrow φ a b h = arrow φ' a b h) : φ = φ' :=
  Obj.hom_ext fun _ _ _ a b h ↦ Fiber.hom_ext (H a b h)

variable {φ} in
/-- Morphisms of the quotient stack are determined by their arrows over a covering sieve. -/
lemma hom_ext_arrow_of_sieve {φ' : A ⟶ B} (S : Sieve U) (hS : S ∈ J U)
    (H : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
      (h : a ≫ A.f i = b ≫ B.f j), S (a ≫ A.f i) → arrow φ a b h = arrow φ' a b h) : φ = φ' :=
  Obj.Hom.ext_of_sieve S hS fun _ _ _ a b h hq ↦ Fiber.hom_ext (H a b h hq)

variable {φ ψ} in
/-- A morphism of the quotient stack is a composite if its arrows are composites of arrows. -/
lemma eq_comp_of_arrow {χ : A ⟶ D}
    (H : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ ⦃k : D.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
      (d : T ⟶ D.X k) (h : a ≫ A.f i = b ≫ B.f j) (h' : b ≫ B.f j = d ≫ D.f k),
      arrow χ a d (h.trans h') =
        G.c (arrow φ a b h) (arrow ψ b d h') ((t_arrow φ a b h).trans (s_arrow ψ b d h').symm)) :
    χ = φ ≫ ψ :=
  hom_ext_arrow_of_sieve _ B.mem fun T i k a d w hq ↦ by
    obtain ⟨j, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hq
    rw [arrow_comp φ ψ a b d hb (hb.symm.trans w)]
    exact H a b d hb (hb.symm.trans w)

section HomOfArrow

variable
  (r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j),
    a ≫ A.f i = b ≫ B.f j → G.R.obj (op T))
  (s_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
    (h : a ≫ A.f i = b ≫ B.f j), G.s.app _ (r a b h) = G.X.map a.op (sec A i))
  (t_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
    (h : a ≫ A.f i = b ≫ B.f j), G.t.app _ (r a b h) = G.X.map b.op (sec B j))
  (map_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ B.X j)
    (h : a ≫ A.f i = b ≫ B.f j) ⦃T' : C⦄ (g : T' ⟶ T), G.R.map g.op (r a b h) =
      r (g ≫ a) (g ≫ b) (Category.comp_comp_eq_of_eq g h))
  (comm : ∀ ⦃T : C⦄ ⦃i i' : A.ι⦄ ⦃j j' : B.ι⦄ (a : T ⟶ A.X i) (a' : T ⟶ A.X i')
    (b : T ⟶ B.X j) (b' : T ⟶ B.X j') (h : a ≫ A.f i = b ≫ B.f j)
    (h' : a' ≫ A.f i' = b' ≫ B.f j') (ha : a ≫ A.f i = a' ≫ A.f i')
    (hb : b ≫ B.f j = b' ≫ B.f j'),
    G.c (transition A a a' ha) (r a' b' h') ((t_transition A a a' ha).trans (s_r a' b' h').symm) =
      G.c (r a b h) (transition B b b' hb) ((t_r a b h).trans (s_transition B b b' hb).symm))

/-- The morphism `A ⟶ B` of the quotient stack `[X/R]` with given arrows `r a b`, which are
compatible with restriction and with the transition arrows. -/
def homOfArrow : A ⟶ B :=
  Obj.Hom.ofApp (fun _ _ _ a b h ↦
      ⟨r a b h, (s_r a b h).trans (toPseudofunctor_map_obj_as _ _).symm,
        (t_r a b h).trans (toPseudofunctor_map_obj_as _ _).symm⟩)
    (fun T i j a b h T' g ga gb hga hgb ↦ by
      subst hga hgb
      exact Fiber.hom_ext ((pullHom_arr _ g _ _ rfl rfl).trans (map_r a b h g)))
    (fun T i i' j j' a a' b b' h h' ha ↦ Fiber.hom_ext
      ((toPseudofunctor_comp_arr _ _).trans (Eq.trans (by simp only [D_hom_arr])
        ((comm a a' b b' h h' ha (h.symm.trans (ha.trans h'))).trans
          (Eq.trans (by simp only [D_hom_arr]) (toPseudofunctor_comp_arr _ _).symm)))))

/-- The arrows of `homOfArrow r` are given by `r`. -/
@[simp]
lemma arrow_homOfArrow (a : T ⟶ A.X i) (b : T ⟶ B.X j) (h : a ≫ A.f i = b ≫ B.f j) :
    arrow (homOfArrow r s_r t_r map_r comm) a b h = r a b h :=
  congrArg Fiber.Hom.arr (Obj.Hom.app_ofApp _ _ _ a b h)

end HomOfArrow

end Hom

section Pullback

variable [HasPullbacks C]

/-- The sections of the pullback of an object of the quotient stack are the restrictions of its
sections. -/
@[simp]
lemma sec_pullObj (q : V ⟶ U) (A : Obj.{w} J (toPseudofunctor.{w'} G) U) (i : A.ι) :
    sec (Obj.pullObj q A) i = G.X.map (pullback.fst (A.f i) q).op (sec A i) :=
  toPseudofunctor_map_obj_as _ _

private lemma pullObjIso_hom_arr (q : V ⟶ U) (A : Obj.{w} J (toPseudofunctor.{w'} G) U) ⦃T : C⦄
    ⦃i : A.ι⦄ (b : T ⟶ pullback (A.f i) q) (c : T ⟶ A.X i) (h : b ≫ pullback.fst _ _ = c) :
    (Obj.pullObjIso q A b c h).hom.arr = G.e.app _
      (((toPseudofunctor.{w'} G).map b.op.toLoc).toFunctor.obj ((Obj.pullObj q A).D.obj i)).as := by
  rw [Obj.pullObjIso_hom, toPseudofunctor_mapComp', eqToIso.inv]
  exact (congrArg Fiber.Hom.arr (Cat.eqToHom_app _ _ _ _)).trans (toPseudofunctor_eqToHom_arr _)

private lemma pullObjIso_inv_arr (q : V ⟶ U) (A : Obj.{w} J (toPseudofunctor.{w'} G) U) ⦃T : C⦄
    ⦃i : A.ι⦄ (b : T ⟶ pullback (A.f i) q) (c : T ⟶ A.X i) (h : b ≫ pullback.fst _ _ = c) :
    (Obj.pullObjIso q A b c h).inv.arr = G.e.app _
      (((toPseudofunctor.{w'} G).map c.op.toLoc).toFunctor.obj (A.D.obj i)).as := by
  rw [Obj.pullObjIso_inv, toPseudofunctor_mapComp', eqToIso.hom]
  exact (congrArg Fiber.Hom.arr (Cat.eqToHom_app _ _ _ _)).trans (toPseudofunctor_eqToHom_arr _)

/-- The transition arrows of the pullback of an object of the quotient stack are its transition
arrows. -/
@[simp]
lemma transition_pullObj (q : V ⟶ U) (A : Obj.{w} J (toPseudofunctor.{w'} G) U) ⦃T : C⦄
    ⦃i j : A.ι⦄ (a : T ⟶ pullback (A.f i) q) (b : T ⟶ pullback (A.f j) q)
    (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    transition (Obj.pullObj q A) a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (by
        simp only [Category.assoc, pullback.condition, reassoc_of% h]) := by
  refine (congrArg Fiber.Hom.arr (Obj.pullObj_D_hom q A _ a b rfl h.symm _ _ rfl rfl)).trans ?_
  refine (toPseudofunctor_comp_arr_of_left _ (pullObjIso_hom_arr _ _ _ _ _)).trans ?_
  exact (toPseudofunctor_comp_arr_of_right _ (pullObjIso_inv_arr _ _ _ _ _)).trans
    (D_hom_arr _ _ _ _ _ _)

variable [(toPseudofunctor.{w'} G).IsPrestack J]

/-- The arrows of the pullback of a morphism of the quotient stack are its arrows. -/
@[simp]
lemma arrow_pullFunctor_map (q : V ⟶ U) {A B : Obj.{w} J (toPseudofunctor.{w'} G) U}
    (φ : A ⟶ B) ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : B.ι⦄ (a : T ⟶ pullback (A.f i) q)
    (b : T ⟶ pullback (B.f j) q) (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    arrow (A := Obj.pullObj q A) (B := Obj.pullObj q B) ((Obj.pullFunctor J _ q).map φ) a b h =
      arrow φ (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _) (by
        simp only [Category.assoc, pullback.condition, reassoc_of% h]) := by
  refine (congrArg Fiber.Hom.arr (Obj.app_pullFunctor_map q φ a b h _ _ rfl rfl)).trans ?_
  refine (toPseudofunctor_comp_arr_of_left _ (pullObjIso_hom_arr _ _ _ _ _)).trans ?_
  exact toPseudofunctor_comp_arr_of_right _ (pullObjIso_inv_arr _ _ _ _ _)

/-- The arrows of the identity comparison of pullback functors are transition arrows. -/
@[simp]
lemma arrow_pullFunctorId_hom_app (A : Obj.{w} J (toPseudofunctor.{w'} G) U) ⦃T : C⦄
    ⦃i j : A.ι⦄ (a : T ⟶ pullback (A.f i) (𝟙 U)) (b : T ⟶ A.X j)
    (h : a ≫ pullback.snd _ _ = b ≫ A.f j) :
    arrow (A := Obj.pullObj (𝟙 U) A) (B := A) ((Obj.pullFunctorId J _ U).hom.app A) a b h =
      transition A (a ≫ pullback.fst _ _) b (by
        rw [← h, Category.assoc, pullback.condition, Category.comp_id]) := by
  refine (congrArg Fiber.Hom.arr (Obj.app_pullFunctorId_hom_app U A a b h _ rfl)).trans ?_
  exact (toPseudofunctor_comp_arr_of_left _ (pullObjIso_hom_arr _ _ _ _ _)).trans
    (D_hom_arr _ _ _ _ _ _)

/-- The arrows of the composition comparison of pullback functors are transition arrows. -/
@[simp]
lemma arrow_pullFunctorComp_hom_app {W : C} (q : V ⟶ U) (r : W ⟶ V) (rq : W ⟶ U)
    (hq : r ≫ q = rq) (A : Obj.{w} J (toPseudofunctor.{w'} G) U) ⦃T : C⦄ ⦃i j : A.ι⦄
    (a : T ⟶ pullback (A.f i) rq) (b : T ⟶ pullback (pullback.snd (A.f j) q) r)
    (h : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) :
    arrow (A := Obj.pullObj rq A) (B := Obj.pullObj r (Obj.pullObj q A))
      ((Obj.pullFunctorComp J _ q r rq hq).hom.app A) a b h =
      transition A (a ≫ pullback.fst _ _) (b ≫ pullback.fst _ _ ≫ pullback.fst _ _) (by
        simp only [Category.assoc, pullback.condition, pullback.condition_assoc, ← hq,
          reassoc_of% h]) := by
  refine (congrArg Fiber.Hom.arr
    (Obj.app_pullFunctorComp_hom_app q r rq hq A a b h _ _ _ rfl rfl rfl)).trans ?_
  refine (toPseudofunctor_comp_arr_of_left _ (pullObjIso_hom_arr _ _ _ _ _)).trans ?_
  refine (toPseudofunctor_comp_arr_of_right _
    ((toPseudofunctor_comp_arr_of_left _ (pullObjIso_inv_arr _ _ _ _ _)).trans
      ((pullObjIso_inv_arr _ _ _ _ _).trans ?_))).trans ((D_hom_arr _ _ _ _ _ _).trans ?_)
  · exact congrArg (G.e.app _) (as_eq_of_arr_eq (pullObjIso_inv_arr _ _ _ _ rfl)).symm
  · simp only [Category.assoc]

end Pullback

section Unit

/- For a section `x` of `X` over `U`, the covering family of `(Obj.toObjFunctor J _ U).obj x` is by
definition the single morphism `𝟙 U`, so its members are `U`, and its object over `U` is the
pullback of `x` along `𝟙 U`. The proofs in this section use these definitional equalities by
unification: they identify `T ⟶ A.X i` with `T ⟶ U` and `a ≫ A.f i` with `a ≫ 𝟙 U` for this object
`A`. Similarly, a morphism of sections is sent to its pullback along `𝟙 U`, and `π J G` is the
composite in `π_def`. -/

variable [HasPullbacks C]

variable (J G) in
/-- The projection `π : X ⟶ [X/R]` sends a section `y` of `X` over `U` to the descent datum along
the identity of `U` given by `y`. -/
@[simp]
lemma π_app_obj [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] (y : G.X.obj (op U)) :
    ((π J G).app (.mk (op U))).toFunctor.obj ((ofPresheaf.objEquiv (op U)).symm y) =
      (Obj.toObjFunctor.{w} J (toPseudofunctor.{max (w + 1) u v} G) U).obj
        (⟨y⟩ : Fiber.{max (w + 1) u v} G (op U)) :=
  (rfl)

variable [(toPseudofunctor.{w'} G).IsPrestack J] (x : Fiber.{w'} G (op U))

/-- The section of the image in the quotient stack of a section `x` of `X` over `U`, over the
covering family of the identity of `U`, is `x`. -/
@[simp]
lemma sec_toObjFunctor_obj (i : PUnit.{w + 1}) :
    sec ((Obj.toObjFunctor.{w} J (toPseudofunctor.{w'} G) U).obj x) i = x.as := by
  refine (toPseudofunctor_map_obj_as _ _).trans ?_
  exact congr($(G.X.map_id (op U)) x.as)

/-- The transition arrows of the image in the quotient stack of a section `x` of `X` are identity
arrows. -/
@[simp]
lemma transition_toObjFunctor_obj ⦃T : C⦄ ⦃i j : PUnit.{w + 1}⦄ (a b : T ⟶ U)
    (h : a ≫ 𝟙 U = b ≫ 𝟙 U) :
    transition ((Obj.toObjFunctor.{w} J (toPseudofunctor.{w'} G) U).obj x) (i := i) (j := j) a b h =
      G.e.app _ (G.X.map a.op x.as) := by
  obtain rfl : a = b := by simpa using h
  exact (transition_self ((Obj.toObjFunctor.{w} J (toPseudofunctor.{w'} G) U).obj x) a h).trans
    (congrArg (fun y ↦ G.e.app _ (G.X.map a.op y)) (sec_toObjFunctor_obj x i))

private lemma arrow_toObjFunctor_map_self {x y : (toPseudofunctor.{w'} G).obj (.mk (op U))}
    (φ : x ⟶ y) ⦃T : C⦄ ⦃i j : PUnit.{w + 1}⦄ (a : T ⟶ U) (h : a ≫ 𝟙 U = a ≫ 𝟙 U) :
    arrow ((Obj.toObjFunctor.{w} J _ U).map φ) (i := i) (j := j) a a h = G.R.map a.op φ.arr := by
  refine (congrArg Fiber.Hom.arr (Obj.app_toObjFunctor_map_self φ a h)).trans ?_
  rw [toPseudofunctor_map_map_arr, toPseudofunctor_map_map_arr]
  exact congrArg (G.R.map a.op) congr($(G.R.map_id (op U)) φ.arr)

variable {x} in
/-- The arrows of the image in the quotient stack of an arrow of the groupoid object are its
restrictions. -/
@[simp]
lemma arrow_toObjFunctor_map {y : Fiber.{w'} G (op U)} (φ : x ⟶ y)
    ⦃T : C⦄ ⦃i j : PUnit.{w + 1}⦄ (a b : T ⟶ U) (h : a ≫ 𝟙 U = b ≫ 𝟙 U) :
    arrow ((Obj.toObjFunctor.{w} J (toPseudofunctor.{w'} G) U).map φ) (i := i) (j := j) a b h =
      G.R.map a.op φ.arr := by
  obtain rfl : a = b := by simpa using h
  exact arrow_toObjFunctor_map_self φ a h

variable (A : Obj.{w} J (toPseudofunctor.{w'} G) U)
  (r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄, (T ⟶ A.X i) → G.R.obj (op T))
  (s_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ (a : T ⟶ A.X i), G.s.app _ (r a) = G.X.map a.op (sec A i))
  (t_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ (a : T ⟶ A.X i), G.t.app _ (r a) = G.X.map (a ≫ A.f i).op x.as)
  (map_r : ∀ ⦃T : C⦄ ⦃i : A.ι⦄ (a : T ⟶ A.X i) ⦃T' : C⦄ (g : T' ⟶ T),
    G.R.map g.op (r a) = r (g ≫ a))
  (comm : ∀ ⦃T : C⦄ ⦃i i' : A.ι⦄ (a : T ⟶ A.X i) (a' : T ⟶ A.X i') (h : a ≫ A.f i = a' ≫ A.f i'),
    G.c (transition A a a' h) (r a') ((t_transition A a a' h).trans (s_r a').symm) = r a)

/-- The morphism from an object `A` of the quotient stack `[X/R]` to the image of a section `x` of
`X` given by arrows `r a` from the sections of `A` to the restrictions of `x`, which are compatible
with restriction and with the transition arrows of `A`. -/
def homToUnit : A ⟶ (Obj.toObjFunctor.{w} J (toPseudofunctor.{w'} G) U).obj x :=
  homOfArrow (fun _ _ _ a _ _ ↦ r a) (fun _ _ _ a _ _ ↦ s_r a)
    (fun T i j a (b : T ⟶ U) (h : _ = b ≫ 𝟙 U) ↦ by
      obtain rfl : a ≫ A.f i = b := h.trans (Category.comp_id b)
      exact (t_r a).trans (congrArg (G.X.map (a ≫ A.f i).op) (sec_toObjFunctor_obj x j).symm))
    (fun _ _ _ a _ _ _ g ↦ map_r a g)
    (fun T i i' j j' a a' (b b' : T ⟶ U) _ _ ha hb ↦ by
      exact (comm a a' ha).trans (by simp only [transition_toObjFunctor_obj, c_e']))

/-- The arrows of `homToUnit` are the given ones. -/
@[simp]
lemma arrow_homToUnit ⦃T : C⦄ ⦃i : A.ι⦄ ⦃j : PUnit.{w + 1}⦄ (a : T ⟶ A.X i) (b : T ⟶ U)
    (h : a ≫ A.f i = b ≫ 𝟙 U) :
    arrow (homToUnit x A r s_r t_r map_r comm) (j := j) a b h = r a := by
  rw [homToUnit]
  exact arrow_homOfArrow 
    (B := (Obj.toObjFunctor.{w} J (toPseudofunctor.{w'} G) U).obj x) (j := j) _ _ _ _ _ a b h

end Unit

end TauCeti.Stack.quotient

end
