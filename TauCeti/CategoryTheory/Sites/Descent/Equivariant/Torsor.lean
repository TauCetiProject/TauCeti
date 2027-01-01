/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.Equivariant.Basic
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Descent of equivariant objects along a torsor under a discrete group

Let `F` be a stack on a site `(C, J)`, let `H` act on the right on an object `X` of `C`, and let
`p : X ⟶ Y` be an invariant morphism. This file proves that if `p` is a torsor under `H`, then
pullback along `p` is an equivalence from `F(Y)` to the category of `H`-equivariant objects over `X`
(Vistoli, Theorem 4.46, for the constant group `H`).

The torsor condition `TauCeti.IsDiscreteTorsor` is stated for points `T ⟶ X`, so it needs neither
pullbacks nor coproducts in `C`: the morphism `p` is a covering, two points with the same image in
`Y` differ locally by an element of `H`, and different elements of `H` act differently on every
point of a nonempty `T`. Here `T` counts as empty if it is covered by the empty family.

For the proof, let `A` be an equivariant object over `X`. For two points `a` and `b` of `X` with the
same image in `Y` the translations `b^* A ≅ a^* A` by the elements `h` with `b = a h` exist locally
and do not depend on `h`, so they glue to an isomorphism. This defines a descent datum along `p`.

For a finite type `ι` and commuting automorphisms `φ_i` of `X`, an equivariant object for the action
of `∏_i φ_i^ℤ` on `X` is an object with a system of partial Frobenii in the sense of Fargues and
Scholze, and the theorem identifies these with objects over the quotient of `X` by the `φ_i`. They
use this for a product of copies of the diamond of the completed maximal unramified extension of a
local field, with the Frobenius maps of the factors, whose quotient is a product of copies of
`Div¹`, and for derived categories of solid sheaves. Here `F` has values in categories, so the
higher coherences of that setting are not treated.

## Main definitions and results

* `TauCeti.IsDiscreteTorsor J ρ p`: the torsor condition; `TauCeti.IsDiscreteTorsor.of_group` is a
  criterion for groups in terms of stabilisers.
* `TauCeti.IsDiscreteTorsor.descentData`: the descent datum of an equivariant object.
* `TauCeti.IsDiscreteTorsor.isEquivalence_toEquivariantObject`: for a prestack, descent data along
  a torsor are equivariant objects.
* `TauCeti.IsDiscreteTorsor.invariantPullbackEquivalence`: for a stack, the equivalence of `F(Y)`
  with equivariant objects over `X`.

## References

* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §4.4, Theorem 4.46.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §IX.3, the paragraph before
  Proposition IX.3.2, for partial Frobenii.
-/

public section

universe u v v' u' w

open CategoryTheory Bicategory Opposite Pseudofunctor.LocallyDiscreteOpToCat

namespace TauCeti

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {H : Type w} [Monoid H] {X Y : C} {ρ : H →* End (op X)} {p : X ⟶ Y}

/-- For two points `a b : T ⟶ X`, the sieve of the `g : T' ⟶ T` after which `b = a h` for some
element `h` of `H`. -/
def translateSieve (ρ : H →* End (op X)) {T : C} (a b : T ⟶ X) : Sieve T where
  arrows _ g := ∃ h, (g ≫ a) ≫ (ρ h).asHom.unop = g ≫ b
  downward_closed := by
    rintro _ _ g ⟨h, hg⟩ k
    exact ⟨h, by simp only [Category.assoc] at hg ⊢; rw [hg]⟩

@[simp]
lemma translateSieve_apply {T T' : C} (a b : T ⟶ X) (g : T' ⟶ T) :
    translateSieve ρ a b g ↔ ∃ h, (g ≫ a) ≫ (ρ h).asHom.unop = g ≫ b :=
  .rfl

/-- The morphism `p : X ⟶ Y` is a *torsor* under the constant monoid `H`, which acts on the right on
`X` by `ρ`: it is an invariant covering, two points of `X` with the same image in `Y` differ locally
by an element of `H`, and this element is unique unless the points are defined on an object covered
by the empty family.

The conditions make sense for a monoid, and nothing below uses inverses. -/
structure IsDiscreteTorsor (J : GrothendieckTopology C) (ρ : H →* End (op X)) (p : X ⟶ Y) :
    Prop where
  /-- The morphism `p` is invariant. -/
  comp_eq (h : H) : (ρ h).asHom.unop ≫ p = p
  /-- The morphism `p` is a covering. -/
  ofArrows_mem : Sieve.ofArrows (fun _ : PUnit.{1} ↦ X) (fun _ ↦ p) ∈ J Y
  /-- Two points of `X` with the same image in `Y` differ locally by an element of `H`. -/
  translateSieve_mem {T : C} {a b : T ⟶ X} (hab : a ≫ p = b ≫ p) : translateSieve ρ a b ∈ J T
  /-- If two elements of `H` have the same value at a point `T ⟶ X`, then they are equal or `T` is
  covered by the empty family. -/
  bot_mem {T : C} (a : T ⟶ X) {h h' : H} (hne : h ≠ h')
    (e : a ≫ (ρ h).asHom.unop = a ≫ (ρ h').asHom.unop) : ⊥ ∈ J T

namespace IsDiscreteTorsor

/-- For a group it suffices for the uniqueness in `IsDiscreteTorsor` that an element `h ≠ 1` fixes
no point `T ⟶ X`, unless `T` is covered by the empty family. -/
lemma of_group {G : Type w} [Group G] {ρ : G →* End (op X)} {J : GrothendieckTopology C}
    (comp_eq : ∀ h, (ρ h).asHom.unop ≫ p = p)
    (ofArrows_mem : Sieve.ofArrows (fun _ : PUnit.{1} ↦ X) (fun _ ↦ p) ∈ J Y)
    (translateSieve_mem : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → translateSieve ρ a b ∈ J T)
    (bot_mem : ∀ {T : C} (a : T ⟶ X) {h : G}, h ≠ 1 → a ≫ (ρ h).asHom.unop = a → ⊥ ∈ J T) :
    IsDiscreteTorsor J ρ p where
  comp_eq := comp_eq
  ofArrows_mem := ofArrows_mem
  translateSieve_mem := translateSieve_mem
  bot_mem a h h' hne e := by
    refine bot_mem a (h := h * h'⁻¹) (fun hh ↦ hne (mul_inv_eq_one.1 hh)) ?_
    rw [← End.unop_asHom_comp_unop_asHom, reassoc_of% e, End.unop_asHom_comp_unop_asHom,
      mul_inv_cancel, End.unop_asHom_map_one, Category.comp_id]

variable {J : GrothendieckTopology C} (hp : IsDiscreteTorsor J ρ p)

section Prestack

variable [F.IsPrestack J] (A : EquivariantObject H (F.ActionFiber ρ))

include hp

/-- Translations between the same points by two elements of `H` agree. -/
lemma translate_congr {h h' : H} {T : C} {a b : T ⟶ X} (e : a ≫ (ρ h).asHom.unop = b)
    (e' : a ≫ (ρ h').asHom.unop = b) : A.translate h a b e = A.translate h' a b e' := by
  by_cases hh : h = h'
  · subst hh; rfl
  · exact Pseudofunctor.IsPrestack.hom_ext (hp.bot_mem a hh (e.trans e'.symm)) fun _ _ hg ↦ hg.elim

/-- The morphism `b^* A ⟶ a^* A` for two points `a` and `b` of `X` with the same image in `Y`, glued
from the translations by the elements `h` with `b = a h`, which exist locally. -/
noncomputable def gluedHom {T : C} (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) :
    (F.map b.op.toLoc).toFunctor.obj A.fiberObj ⟶ (F.map a.op.toLoc).toFunctor.obj A.fiberObj :=
  Pseudofunctor.IsPrestack.glue (hp.translateSieve_mem hab)
    (fun _ _ b' a' hb ha hg ↦ A.translate hg.choose a' b' (by rw [← ha, ← hb, hg.choose_spec]))
    fun _ _ _ _ _ _ _ _ _ _ _ _ hb' ha' _ _ ↦ by
      rw [A.pullHom_translate]
      exact hp.translate_congr A _ _

/-- Where `b = a h`, the glued morphism is the translation by `h`. -/
lemma pullHom_gluedHom {T : C} {a b : T ⟶ X} (hab : a ≫ p = b ≫ p) {T' : C} (g : T' ⟶ T)
    {a' b' : T' ⟶ X} (ha : g ≫ a = a') (hb : g ≫ b = b') {h : H}
    (e : a' ≫ (ρ h).asHom.unop = b') :
    pullHom (hp.gluedHom A a b hab) g b' a' hb ha = A.translate h a' b' e :=
  (Pseudofunctor.IsPrestack.pullHom_glue _ _ _ g b' a' hb ha
    (show translateSieve ρ a b g from ⟨h, by rw [ha, hb, e]⟩)).trans
    (hp.translate_congr A _ _)

/-- If `b = a h` globally, the glued morphism is the translation by `h`. -/
lemma gluedHom_eq_translate {T : C} {a b : T ⟶ X} {h : H} (e : a ≫ (ρ h).asHom.unop = b) :
    hp.gluedHom A a b (by rw [← e, Category.assoc, hp.comp_eq]) = A.translate h a b e := by
  rw [← hp.pullHom_gluedHom A (by rw [← e, Category.assoc, hp.comp_eq]) (𝟙 T)
    (Category.id_comp a) (Category.id_comp b) e, pullHom_id]

/-- **The descent datum of an equivariant object.** Over a torsor `p : X ⟶ Y`, an equivariant object
over `X` has a descent datum along `p`, whose transition morphisms are glued from translations. -/
@[expose, simps]
noncomputable def descentData : F.DescentData (fun _ : PUnit.{1} ↦ p) where
  obj _ := A.fiberObj
  hom _ _ _ _ b a hb ha := hp.gluedHom A a b (ha.trans hb.symm)
  pullHom_hom T' T g q q' hq _ _ b a hb ha b' a' hb' ha' := by
    have hab : a' ≫ p = b' ≫ p := by rw [← ha', ← hb', Category.assoc, Category.assoc, ha, hb]
    refine Pseudofunctor.IsPrestack.pullHom_ext (hp.translateSieve_mem hab) fun S k ⟨h, hk⟩ ↦ ?_
    rw [pullHom_pullHom, hp.pullHom_gluedHom A _ (k ≫ g) (by rw [Category.assoc, ha'])
      (by rw [Category.assoc, hb']) hk, hp.pullHom_gluedHom A _ k rfl rfl hk]
  hom_self T q _ a _ := by
    rw [hp.gluedHom_eq_translate A (h := 1) (by rw [End.unop_asHom_map_one, Category.comp_id]),
      A.translate_one]
  hom_comp T q _ _ _ c b a hc hb ha := by
    refine Pseudofunctor.IsPrestack.pullHom_ext (J.intersection_covering
      (hp.translateSieve_mem (hb.trans hc.symm)) (hp.translateSieve_mem (ha.trans hb.symm)))
      fun S k ⟨⟨h', hk'⟩, ⟨h, hk⟩⟩ ↦ ?_
    rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ c) (k ≫ b) (k ≫ a),
      hp.pullHom_gluedHom A _ k rfl rfl hk, hp.pullHom_gluedHom A _ k rfl rfl hk',
      hp.pullHom_gluedHom A _ k rfl rfl (h := h * h')
        (by rw [← End.unop_asHom_comp_unop_asHom, ← Category.assoc, hk, hk']),
      A.translate_mul h h' _ _ _ hk hk']

/-- The equivariant object of the descent datum of `A` is `A`. -/
@[expose]
noncomputable def toEquivariantObjectDescentDataIso :
    (Pseudofunctor.DescentData.toEquivariantObject hp.comp_eq).obj (hp.descentData A) ≅ A :=
  EquivariantObject.isoOfFiber (Iso.refl A.fiberObj) fun h ↦ by
    have key : ((hp.descentData A).invariantIso hp.comp_eq h).hom = (A.fiberIso h).hom := by
      rw [← A.translate_id_comp_idIso_hom,
        ← hp.gluedHom_eq_translate A (Category.id_comp (ρ h).asHom.unop)]
      -- By definition, `invariantIso` is the transition morphism followed by `idIso`.
      rfl
    rw [Pseudofunctor.DescentData.fiberIso_toEquivariantObject_obj, key]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_hom :
    EquivariantObject.fiberHom (hp.toEquivariantObjectDescentDataIso A).hom = 𝟙 A.fiberObj :=
  rfl

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_inv :
    EquivariantObject.fiberHom (hp.toEquivariantObjectDescentDataIso A).inv = 𝟙 A.fiberObj :=
  rfl

/-- A morphism of the equivariant objects of two descent data along a torsor commutes with all
transition morphisms. -/
private lemma map_comp_hom_eq {D D' : F.DescentData (fun _ : PUnit.{1} ↦ p)}
    (f : D.obj ⟨⟩ ⟶ D'.obj ⟨⟩)
    (hf : ∀ h {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b),
      (F.map b.op.toLoc).toFunctor.map f ≫
          D'.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (a ≫ p) b a (by rw [← e, Category.assoc, hp.comp_eq]) =
        D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (a ≫ p) b a (by rw [← e, Category.assoc, hp.comp_eq]) ≫
          (F.map a.op.toLoc).toFunctor.map f)
    {T : C} (q : T ⟶ Y) (b a : T ⟶ X) (hb : b ≫ p = q) (ha : a ≫ p = q) :
    (F.map b.op.toLoc).toFunctor.map f ≫ D'.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q b a hb ha =
      D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q b a hb ha ≫ (F.map a.op.toLoc).toFunctor.map f := by
  refine Pseudofunctor.IsPrestack.pullHom_ext
    (hp.translateSieve_mem (ha.trans hb.symm)) fun S k ⟨h, hk⟩ ↦ ?_
  have e : k ≫ q = (k ≫ a) ≫ p := by rw [Category.assoc, ha]
  rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ b) (k ≫ a),
    Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ a) (k ≫ a),
    Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
    D.pullHom_hom k q _ e b a hb ha _ _ rfl rfl, D'.pullHom_hom k q _ e b a hb ha _ _ rfl rfl]
  exact hf h _ _ hk

/-- Along a torsor, a morphism of the equivariant objects of two descent data is a morphism of
descent data. -/
lemma full_toEquivariantObject :
    (Pseudofunctor.DescentData.toEquivariantObject (F := F) hp.comp_eq).Full where
  map_surjective {D D'} g :=
    ⟨{ hom _ := EquivariantObject.fiberHom g
       comm _ q _ _ b a hb ha := hp.map_comp_hom_eq (EquivariantObject.fiberHom g)
        (fun h _ a b e ↦ by
          have key := EquivariantObject.map_fiberHom_comp_translate g h a b e
          rw [D.translate_toEquivariantObject_obj hp.comp_eq h a b e (a ≫ p)
              (by rw [← e, Category.assoc, hp.comp_eq]) rfl,
            D'.translate_toEquivariantObject_obj hp.comp_eq h a b e (a ≫ p)
              (by rw [← e, Category.assoc, hp.comp_eq]) rfl] at key
          exact key) q b a hb ha }, rfl⟩

/-- **Descent data along a torsor are equivariant objects.** For a prestack `F` and a torsor
`p : X ⟶ Y` under `H`, the functor from descent data along `p` to `H`-equivariant objects over `X`
is an equivalence. -/
theorem isEquivalence_toEquivariantObject :
    (Pseudofunctor.DescentData.toEquivariantObject (F := F) hp.comp_eq).IsEquivalence where
  full := hp.full_toEquivariantObject
  essSurj := ⟨fun A ↦ ⟨_, ⟨hp.toEquivariantObjectDescentDataIso A⟩⟩⟩

end Prestack

include hp in
/-- **Descent along a torsor.** For a stack `F` and a torsor `p : X ⟶ Y` under `H`, pullback along
`p` is an equivalence from `F(Y)` to `H`-equivariant objects over `X`. -/
theorem isEquivalence_invariantPullback [F.IsStack J] :
    (F.invariantPullback hp.comp_eq).IsEquivalence := by
  have := hp.isEquivalence_toEquivariantObject (F := F)
  have := F.isEquivalence_toDescentData (fun _ : PUnit.{1} ↦ p) hp.ofArrows_mem
  unfold Pseudofunctor.invariantPullback
  infer_instance

variable (F) in
/-- **Descent along a torsor**, as an equivalence of categories: the functor is pullback along `p`.
-/
@[expose, simps! functor]
noncomputable def invariantPullbackEquivalence [F.IsStack J] :
    F.obj (.mk (op Y)) ≌ EquivariantObject H (F.ActionFiber ρ) :=
  have := hp.isEquivalence_invariantPullback (F := F)
  (F.invariantPullback hp.comp_eq).asEquivalence

end IsDiscreteTorsor

end TauCeti
