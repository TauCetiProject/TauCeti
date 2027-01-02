/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.Equivariant.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Discrete
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Descent of equivariant objects along a torsor under a discrete group

Let `F` be a stack on a site `(C, J)`, let `H` act on the right on an object `X` of `C`, and let
`p : X ⟶ Y` be an invariant morphism. This file proves that if `p` is a torsor under `H`, then
pullback along `p` is an equivalence from `F(Y)` to the category of `H`-equivariant objects over `X`
(Vistoli, Theorem 4.46, for the constant group `H`).

The torsor condition `TauCeti.IsDiscreteTorsor` is stated for points `T ⟶ X`, so it needs neither
pullbacks nor coproducts in `C`. Only the last step, from descent data to objects of `F(Y)`, uses
that `p` is a covering. So for a prestack and a pseudo-torsor
(`TauCeti.IsDiscretePseudoTorsor`) equivariant objects over `X` are descent data along `p`.

For the proof, let `A` be an equivariant object over `X`. For two points `a` and `b` of `X` with the
same image in `Y` the translations `b^* A ≅ a^* A` by the elements `h` with `b = a h` exist locally
and do not depend on `h`, so they glue to an isomorphism. This defines a descent datum along `p`.

For a finite type `ι` and commuting automorphisms `φ_i` of `X`, an equivariant object for the action
of `∏_i φ_i^ℤ` on `X` is an object with a system of partial Frobenii in the sense of Fargues and
Scholze. If a morphism `p : X ⟶ Y` is a torsor for this action, that is, if it satisfies
`TauCeti.IsDiscreteTorsor`, then the theorem identifies these with objects over `Y`. That the
automorphisms commute does not make a quotient map a torsor. Fargues and Scholze use such an
identification for a product of copies of the diamond of the completed maximal unramified extension
of a local field, with the Frobenius maps of the factors, whose quotient is a product of copies of
`Div¹`, and for derived categories of solid sheaves. Here `F` has values in categories, so the
higher coherences of that setting are not treated.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.DescentData.full_toEquivariantObject`: for a prestack and a locally
  transitive action, morphisms of equivariant objects are morphisms of descent data.
* `TauCeti.IsDiscretePseudoTorsor.descentData`: the descent datum of an equivariant object.
* `TauCeti.IsDiscretePseudoTorsor.isEquivalence_toEquivariantObject`: for a prestack, descent data
  along a pseudo-torsor are equivariant objects.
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

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {H : Type w} [Monoid H] {X Y : C} {ρ : H →* End (op X)} {p : X ⟶ Y} {J : GrothendieckTopology C}

namespace CategoryTheory.Pseudofunctor.DescentData

open TauCeti

variable [F.IsPrestack J] (hp : ∀ h, (ρ h).asHom.unop ≫ p = p)
  (htrans : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → ρ.translateSieve a b ∈ J T)

include htrans

/-- A morphism of the equivariant objects of two descent data commutes with all transition
morphisms, if points with the same image in `Y` differ locally by an element of `H`. -/
private lemma map_comp_hom_eq {D D' : F.DescentData (fun _ : PUnit.{1} ↦ p)}
    (f : D.obj ⟨⟩ ⟶ D'.obj ⟨⟩)
    (hf : ∀ h {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b),
      (F.map b.op.toLoc).toFunctor.map f ≫
          D'.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (a ≫ p) b a (by rw [← e, Category.assoc, hp]) =
        D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (a ≫ p) b a (by rw [← e, Category.assoc, hp]) ≫
          (F.map a.op.toLoc).toFunctor.map f)
    {T : C} (q : T ⟶ Y) (b a : T ⟶ X) (hb : b ≫ p = q) (ha : a ≫ p = q) :
    (F.map b.op.toLoc).toFunctor.map f ≫ D'.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q b a hb ha =
      D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q b a hb ha ≫ (F.map a.op.toLoc).toFunctor.map f := by
  refine Pseudofunctor.IsPrestack.pullHom_ext (htrans (ha.trans hb.symm)) fun S k hk ↦ ?_
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk
  have e : k ≫ q = (k ≫ a) ≫ p := by rw [Category.assoc, ha]
  rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ b) (k ≫ a),
    Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ a) (k ≫ a),
    Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
    D.pullHom_hom k q _ e b a hb ha _ _ rfl rfl, D'.pullHom_hom k q _ e b a hb ha _ _ rfl rfl]
  exact hf h _ _ hk

/-- **Fullness for transitive actions.** Let `F` be a prestack, and let `p : X ⟶ Y` be an invariant
morphism such that two points of `X` with the same image in `Y` differ locally by an element of `H`.
Then a morphism of the equivariant objects of two descent data is a morphism of descent data. The
action need not be free. -/
lemma full_toEquivariantObject : (toEquivariantObject (F := F) hp).Full where
  map_surjective {D D'} g :=
    ⟨{ hom _ := EquivariantObject.fiberHom g
       comm _ q _ _ b a hb ha := map_comp_hom_eq hp htrans (EquivariantObject.fiberHom g)
        (fun h _ a b e ↦ by
          have key := EquivariantObject.map_fiberHom_comp_translate g h a b e
          rw [D.translate_toEquivariantObject_obj hp h a b e (a ≫ p)
              (by rw [← e, Category.assoc, hp]) rfl,
            D'.translate_toEquivariantObject_obj hp h a b e (a ≫ p)
              (by rw [← e, Category.assoc, hp]) rfl] at key
          exact key) q b a hb ha },
      EquivariantObject.hom_ext (fiberHom_toEquivariantObject_map hp _)⟩

end CategoryTheory.Pseudofunctor.DescentData

namespace TauCeti

namespace IsDiscretePseudoTorsor

variable (hp : IsDiscretePseudoTorsor J ρ p) [F.IsPrestack J]
  (A : EquivariantObject H (F.ActionFiber ρ))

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
    (fun _ _ b' a' hb ha hg ↦ A.translate ((ρ.translateSieve_apply _ _ _).1 hg).choose a' b'
      (by rw [← ha, ← hb, ((ρ.translateSieve_apply _ _ _).1 hg).choose_spec]))
    fun _ _ _ _ _ _ _ _ _ _ _ _ hb' ha' _ _ ↦ by
      rw [A.pullHom_translate]
      exact hp.translate_congr A _ _

/-- Where `b = a h`, the glued morphism is the translation by `h`. -/
lemma pullHom_gluedHom {T : C} {a b : T ⟶ X} (hab : a ≫ p = b ≫ p) {T' : C} (g : T' ⟶ T)
    {a' b' : T' ⟶ X} (ha : g ≫ a = a') (hb : g ≫ b = b') {h : H}
    (e : a' ≫ (ρ h).asHom.unop = b') :
    pullHom (hp.gluedHom A a b hab) g b' a' hb ha = A.translate h a' b' e :=
  (Pseudofunctor.IsPrestack.pullHom_glue _ _ _ g b' a' hb ha
    ((ρ.translateSieve_apply _ _ _).2 ⟨h, by rw [ha, hb, e]⟩)).trans
    (hp.translate_congr A _ _)

/-- If `b = a h` globally, the glued morphism is the translation by `h`. -/
lemma gluedHom_eq_translate {T : C} {a b : T ⟶ X} {h : H} (e : a ≫ (ρ h).asHom.unop = b) :
    hp.gluedHom A a b (by rw [← e, Category.assoc, hp.comp_eq]) = A.translate h a b e := by
  rw [← hp.pullHom_gluedHom A (by rw [← e, Category.assoc, hp.comp_eq]) (𝟙 T)
    (Category.id_comp a) (Category.id_comp b) e, pullHom_id]

/-- **The descent datum of an equivariant object.** Over a pseudo-torsor `p : X ⟶ Y`, an
equivariant object over `X` has a descent datum along `p`, whose transition morphisms are glued from
translations. -/
@[expose, simps]
noncomputable def descentData : F.DescentData (fun _ : PUnit.{1} ↦ p) where
  obj _ := A.fiberObj
  hom _ _ _ _ b a hb ha := hp.gluedHom A a b (ha.trans hb.symm)
  pullHom_hom T' T g q q' hq _ _ b a hb ha b' a' hb' ha' := by
    have hab : a' ≫ p = b' ≫ p := by rw [← ha', ← hb', Category.assoc, Category.assoc, ha, hb]
    refine Pseudofunctor.IsPrestack.pullHom_ext (hp.translateSieve_mem hab) fun S k hk ↦ ?_
    obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk
    rw [pullHom_pullHom, hp.pullHom_gluedHom A _ (k ≫ g) (by rw [Category.assoc, ha'])
      (by rw [Category.assoc, hb']) hk, hp.pullHom_gluedHom A _ k rfl rfl hk]
  hom_self T q _ a _ := by
    rw [hp.gluedHom_eq_translate A (h := 1) (by simp), A.translate_one]
  hom_comp T q _ _ _ c b a hc hb ha := by
    refine Pseudofunctor.IsPrestack.pullHom_ext (J.intersection_covering
      (hp.translateSieve_mem (hb.trans hc.symm)) (hp.translateSieve_mem (ha.trans hb.symm)))
      fun S k hk ↦ ?_
    obtain ⟨h', hk'⟩ := (ρ.translateSieve_apply _ _ _).1 hk.1
    obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk.2
    rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ c) (k ≫ b) (k ≫ a),
      hp.pullHom_gluedHom A _ k rfl rfl hk, hp.pullHom_gluedHom A _ k rfl rfl hk',
      hp.pullHom_gluedHom A _ k rfl rfl (h := h * h')
        (by simpa using (congrArg (· ≫ (ρ h').asHom.unop) hk).trans hk'),
      A.translate_mul h h' _ _ _ hk hk']

/-- The glued morphism is an isomorphism. -/
instance isIso_gluedHom {T : C} (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) :
    IsIso (hp.gluedHom A a b hab) :=
  inferInstanceAs (IsIso ((hp.descentData A).hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (b ≫ p) b a rfl hab))

/-- The inverse of a glued morphism is the glued morphism with the two points exchanged. -/
@[simp]
lemma inv_gluedHom {T : C} (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) :
    inv (hp.gluedHom A a b hab) = hp.gluedHom A b a hab.symm :=
  IsIso.inv_eq_of_hom_inv_id <|
    (hp.descentData A).hom_comp (i₁ := ⟨⟩) (i₂ := ⟨⟩) (i₃ := ⟨⟩) (b ≫ p) b a b rfl hab rfl |>.trans
      ((hp.descentData A).hom_self (b ≫ p) b rfl)

/-- The equivariant object of the descent datum of `A` is `A`. -/
noncomputable def toEquivariantObjectDescentDataIso :
    (Pseudofunctor.DescentData.toEquivariantObject hp.comp_eq).obj (hp.descentData A) ≅ A :=
  EquivariantObject.isoOfFiber (Iso.refl A.fiberObj) fun h ↦ by
    have key : ((hp.descentData A).invariantIso hp.comp_eq h).hom = (A.fiberIso h).hom := by
      rw [Pseudofunctor.DescentData.invariantIso_hom, ← A.translate_id_comp_idIso_hom,
        ← hp.gluedHom_eq_translate A (Category.id_comp (ρ h).asHom.unop), descentData_hom]
      -- The object of `hp.descentData A` is `A.fiberObj` by definition.
      rfl
    rw [Pseudofunctor.DescentData.fiberIso_toEquivariantObject_obj, key]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_hom :
    EquivariantObject.fiberHom (hp.toEquivariantObjectDescentDataIso A).hom = 𝟙 A.fiberObj :=
  EquivariantObject.fiberHom_isoOfFiber_hom _ _

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_inv :
    EquivariantObject.fiberHom (hp.toEquivariantObjectDescentDataIso A).inv = 𝟙 A.fiberObj :=
  EquivariantObject.fiberHom_isoOfFiber_inv _ _

/-- **Descent data along a pseudo-torsor are equivariant objects.** For a prestack `F` and a
pseudo-torsor `p : X ⟶ Y` under `H`, the functor from descent data along `p` to `H`-equivariant
objects over `X` is an equivalence. -/
theorem isEquivalence_toEquivariantObject :
    (Pseudofunctor.DescentData.toEquivariantObject (F := F) hp.comp_eq).IsEquivalence where
  full := Pseudofunctor.DescentData.full_toEquivariantObject hp.comp_eq hp.translateSieve_mem
  essSurj := ⟨fun A ↦ ⟨_, ⟨hp.toEquivariantObjectDescentDataIso A⟩⟩⟩

end IsDiscretePseudoTorsor

namespace IsDiscreteTorsor

variable (hp : IsDiscreteTorsor J ρ p)

include hp in
/-- **Descent along a torsor.** For a stack `F` and a torsor `p : X ⟶ Y` under `H`, pullback along
`p` is an equivalence from `F(Y)` to `H`-equivariant objects over `X`. -/
theorem isEquivalence_invariantPullback [F.IsStack J] :
    (F.invariantPullback hp.comp_eq).IsEquivalence := by
  have := hp.isEquivalence_toEquivariantObject (F := F)
  have := F.isEquivalence_toDescentData (fun _ : PUnit.{1} ↦ p) hp.ofArrows_mem
  rw [Pseudofunctor.invariantPullback_eq_comp]
  infer_instance

variable (F) in
/-- **Descent along a torsor**, as an equivalence of categories: the functor is pullback along `p`.
-/
noncomputable def invariantPullbackEquivalence [F.IsStack J] :
    F.obj (.mk (op Y)) ≌ EquivariantObject H (F.ActionFiber ρ) :=
  have := hp.isEquivalence_invariantPullback (F := F)
  (F.invariantPullback hp.comp_eq).asEquivalence

@[simp]
lemma invariantPullbackEquivalence_functor [F.IsStack J] :
    (hp.invariantPullbackEquivalence F).functor = F.invariantPullback hp.comp_eq :=
  (rfl)

end IsDiscreteTorsor

end TauCeti
