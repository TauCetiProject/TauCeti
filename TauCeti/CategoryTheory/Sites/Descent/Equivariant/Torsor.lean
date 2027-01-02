/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.Equivariant.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Discrete
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Descent of equivariant objects along a torsor under a discrete monoid

Let `F` be a stack on a site `(C, J)`, let a monoid `H` act on the right on an object `X` of `C`,
and let `p : X ⟶ Y` be an invariant morphism. This file proves that if `p` is a torsor under `H`,
then pullback along `p` is an equivalence from `F(Y)` to the category of `H`-equivariant objects
over `X`. If `H` is a group, this is Vistoli's Theorem 4.46 for the constant group `H`.

The torsor condition `CategoryTheory.GrothendieckTopology.IsDiscreteTorsor` is stated for points
`T ⟶ X`, so it needs neither pullbacks nor coproducts in `C`. Only the last step, from descent data
to objects of `F(Y)`, uses that `p` is a covering. So for a prestack and a pseudo-torsor
(`CategoryTheory.GrothendieckTopology.IsDiscretePseudoTorsor`) equivariant objects over `X` are
descent data along `p`, and they are objects over `Y` if descent along `p` is effective for `F`.

For the proof, let `F` be a prestack and `A` an equivariant object over `X`. For two points `a` and
`b` of `X` with the same image in `Y` the translations `b^* A ≅ a^* A` by the elements `h` with
`b = a h` exist locally. If they do not depend on `h`, then they glue to an isomorphism, and this
defines a descent datum along `p`. Over a pseudo-torsor they never depend on `h`. For a general
action this is a condition on `A`.

For a finite type `ι` and commuting automorphisms `φ_i` of `X`, let the abstract group `∏_i ℤ` act
on `X` such that the `i`-th generator acts by `φ_i`. An equivariant object for this action is an
object with commuting isomorphisms `φ_i^* A ≅ A`. This is the analogue, for a pseudofunctor with
values in ordinary categories, of a system of partial Frobenii in the sense of Fargues and Scholze.
If a morphism `p : X ⟶ Y` is a torsor for this action, that is, if it satisfies
`CategoryTheory.GrothendieckTopology.IsDiscreteTorsor`, then the theorem identifies these with
objects over `Y`. That the automorphisms commute does not make a quotient map a torsor. Fargues and
Scholze use such an identification for a product of copies of the diamond of the completed maximal
unramified extension of a local field, with the Frobenius maps of the factors, whose quotient is a
product of copies of `Div¹`, and for derived categories of solid sheaves. The higher coherences of
that setting are not treated here.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.DescentData.full_toEquivariantObject`: for a prestack and a locally
  transitive action, morphisms of equivariant objects are morphisms of descent data. This follows
  from `CategoryTheory.Pseudofunctor.DescentData.full_toEquivariantObject_of_jointlyFaithful`, which
  needs no topology.
* `TauCeti.EquivariantObject.descentData`: for a prestack and a locally transitive action, the
  descent datum of an equivariant object whose translations depend only on the two points.
* `CategoryTheory.GrothendieckTopology.IsDiscretePseudoTorsor.isEquivalence_toEquivariantObject`:
  for a prestack, descent data along a pseudo-torsor are equivariant objects.
* `CategoryTheory.GrothendieckTopology.IsDiscretePseudoTorsor.invariantPullbackEquivalence`: for a
  prestack with effective descent along a pseudo-torsor `p : X ⟶ Y`, the equivalence of `F(Y)` with
  equivariant objects over `X`.
* `CategoryTheory.GrothendieckTopology.IsDiscreteTorsor.invariantPullbackEquivalence`: the same for
  a stack and a torsor.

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

variable (hp : ∀ h, (ρ h).asHom.unop ≫ p = p)

/-- A morphism of the equivariant objects of two descent data commutes with all transition
morphisms, if for points `a` and `b` with the same image in `Y` morphisms of `F` are determined by
their restrictions to the `g` after which `a` and `b` differ by an element of `H`. -/
private lemma map_comp_hom_eq
    (hF : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → JointlyFaithful
      fun g : (ρ.translateSieve a b).arrows.category ↦ (F.map g.obj.hom.op.toLoc).toFunctor)
    {D D' : F.DescentData (fun _ : PUnit.{1} ↦ p)}
    (f : D.obj ⟨⟩ ⟶ D'.obj ⟨⟩)
    (hf : ∀ h {T : C} (a b : T ⟶ X) (e : a ≫ (ρ h).asHom.unop = b),
      (F.map b.op.toLoc).toFunctor.map f ≫
          D'.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (a ≫ p) b a (by rw [← e, Category.assoc, hp]) =
        D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (a ≫ p) b a (by rw [← e, Category.assoc, hp]) ≫
          (F.map a.op.toLoc).toFunctor.map f)
    {T : C} (q : T ⟶ Y) (b a : T ⟶ X) (hb : b ≫ p = q) (ha : a ≫ p = q) :
    (F.map b.op.toLoc).toFunctor.map f ≫ D'.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q b a hb ha =
      D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q b a hb ha ≫ (F.map a.op.toLoc).toFunctor.map f := by
  refine (hF (ha.trans hb.symm)).map_injective fun ⟨g, hg⟩ ↦ ?_
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hg
  generalize g.hom = k at hk ⊢
  rw [map_eq_pullHom _ k (k ≫ b) (k ≫ a) rfl rfl, map_eq_pullHom _ k (k ≫ b) (k ≫ a) rfl rfl]
  congr 2
  have e : k ≫ q = (k ≫ a) ≫ p := by rw [Category.assoc, ha]
  rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ b) (k ≫ a),
    Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ a) (k ≫ a),
    Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
    D.pullHom_hom k q _ e b a hb ha _ _ rfl rfl, D'.pullHom_hom k q _ e b a hb ha _ _ rfl rfl]
  exact hf h _ _ hk

/-- **Fullness, without a topology.** Let `p : X ⟶ Y` be an invariant morphism such that, for two
points `a` and `b` of `X` with the same image in `Y`, the pullback functors of `F` along the `g`
after which `a` and `b` differ by an element of `H` are jointly faithful. Then a morphism of the
equivariant objects of two descent data is a morphism of descent data. -/
lemma full_toEquivariantObject_of_jointlyFaithful
    (hF : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → JointlyFaithful
      fun g : (ρ.translateSieve a b).arrows.category ↦ (F.map g.obj.hom.op.toLoc).toFunctor) :
    (toEquivariantObject (F := F) hp).Full where
  map_surjective {D D'} g :=
    ⟨{ hom _ := EquivariantObject.fiberHom g
       comm _ q _ _ b a hb ha := map_comp_hom_eq hp hF (EquivariantObject.fiberHom g)
        (fun h _ a b e ↦ by
          have key := EquivariantObject.map_fiberHom_comp_translate g h a b e
          rw [D.translate_toEquivariantObject_obj hp h a b e (a ≫ p)
              (by rw [← e, Category.assoc, hp]) rfl,
            D'.translate_toEquivariantObject_obj hp h a b e (a ≫ p)
              (by rw [← e, Category.assoc, hp]) rfl] at key
          exact key) q b a hb ha },
      EquivariantObject.hom_ext (fiberHom_toEquivariantObject_map hp _)⟩

/-- **Fullness for transitive actions.** Let `F` be a prestack, and let `p : X ⟶ Y` be an invariant
morphism such that two points of `X` with the same image in `Y` differ locally by an element of `H`.
Then a morphism of the equivariant objects of two descent data is a morphism of descent data. The
action need not be free. -/
lemma full_toEquivariantObject [F.IsPrestack J]
    (htrans : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → ρ.translateSieve a b ∈ J T) :
    (toEquivariantObject (F := F) hp).Full :=
  full_toEquivariantObject_of_jointlyFaithful hp fun hab ↦
    ⟨fun h ↦ Pseudofunctor.IsPrestack.hom_ext (htrans hab) fun _ g hg ↦ h ⟨Over.mk g, hg⟩⟩

end CategoryTheory.Pseudofunctor.DescentData

namespace TauCeti.EquivariantObject

variable [F.IsPrestack J]

/-- Let `F` be a prestack, and suppose that different elements of `H` act differently on every point
defined on an object which is not covered by the empty family. Then translations between the same
points by two elements of `H` agree: the elements are equal, or the points are defined on an object
covered by the empty family, where parallel morphisms of a prestack are equal. -/
lemma translate_congr (A : EquivariantObject H (F.ActionFiber ρ))
    (hfree : ∀ {T : C} (a : T ⟶ X) {h h' : H}, h ≠ h' →
      a ≫ (ρ h).asHom.unop = a ≫ (ρ h').asHom.unop → ⊥ ∈ J T)
    {T : C} {a b : T ⟶ X} {h h' : H} (e : a ≫ (ρ h).asHom.unop = b)
    (e' : a ≫ (ρ h').asHom.unop = b) : A.translate h a b e = A.translate h' a b e' := by
  by_cases hh : h = h'
  · subst hh; rfl
  · exact Pseudofunctor.IsPrestack.hom_ext (hfree a hh (e.trans e'.symm)) fun _ _ hg ↦ hg.elim

variable (A : EquivariantObject H (F.ActionFiber ρ))
  (htrans : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → ρ.translateSieve a b ∈ J T)
  (hA : ∀ {T : C} {a b : T ⟶ X} {h h' : H} (e : a ≫ (ρ h).asHom.unop = b)
    (e' : a ≫ (ρ h').asHom.unop = b), A.translate h a b e = A.translate h' a b e')

/-- Let `F` be a prestack, and suppose that two points of `X` with the same image in `Y` differ
locally by an element of `H` and that the translations of `A` depend only on the two points. This is
the morphism `b^* A ⟶ a^* A` for two points `a` and `b` of `X` with the same image in `Y`, glued
from the translations by the elements `h` with `b = a h`, which exist locally. -/
noncomputable def gluedHom {T : C} (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) :
    (F.map b.op.toLoc).toFunctor.obj A.fiberObj ⟶ (F.map a.op.toLoc).toFunctor.obj A.fiberObj :=
  Pseudofunctor.IsPrestack.glue (htrans hab)
    (fun _ _ b' a' hb ha hg ↦ A.translate ((ρ.translateSieve_apply _ _ _).1 hg).choose a' b'
      (by rw [← ha, ← hb, ((ρ.translateSieve_apply _ _ _).1 hg).choose_spec]))
    fun _ _ _ _ _ _ _ _ _ _ _ _ hb' ha' _ _ ↦ by
      rw [A.pullHom_translate]
      exact hA _ _

/-- Where `b = a h`, the glued morphism is the translation by `h`. -/
lemma pullHom_gluedHom_eq_translate {T : C} {a b : T ⟶ X} (hab : a ≫ p = b ≫ p) {T' : C}
    (g : T' ⟶ T) {a' b' : T' ⟶ X} (ha : g ≫ a = a') (hb : g ≫ b = b') {h : H}
    (e : a' ≫ (ρ h).asHom.unop = b') :
    pullHom (A.gluedHom htrans hA a b hab) g b' a' hb ha = A.translate h a' b' e :=
  (Pseudofunctor.IsPrestack.pullHom_glue _ _ _ g b' a' hb ha
    ((ρ.translateSieve_apply _ _ _).2 ⟨h, by rw [ha, hb, e]⟩)).trans (hA _ _)

/-- If `b = a h` globally, the glued morphism is the translation by `h`. -/
lemma gluedHom_eq_translate {T : C} {a b : T ⟶ X} (hab : a ≫ p = b ≫ p) {h : H}
    (e : a ≫ (ρ h).asHom.unop = b) : A.gluedHom htrans hA a b hab = A.translate h a b e := by
  rw [← A.pullHom_gluedHom_eq_translate htrans hA hab (𝟙 T) (Category.id_comp a)
    (Category.id_comp b) e, pullHom_id]

/-- Glued morphisms are compatible with restriction along `g : T' ⟶ T`. -/
@[simp]
lemma pullHom_gluedHom {T : C} {a b : T ⟶ X} (hab : a ≫ p = b ≫ p) {T' : C} (g : T' ⟶ T)
    {a' b' : T' ⟶ X} (ha : g ≫ a = a') (hb : g ≫ b = b') :
    pullHom (A.gluedHom htrans hA a b hab) g b' a' hb ha =
      A.gluedHom htrans hA a' b' (by rw [← ha, ← hb, Category.assoc, hab, Category.assoc]) := by
  have hab' : a' ≫ p = b' ≫ p := by rw [← ha, ← hb, Category.assoc, hab, Category.assoc]
  refine Pseudofunctor.IsPrestack.pullHom_ext (htrans hab') fun S k hk ↦ ?_
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk
  rw [pullHom_pullHom, A.pullHom_gluedHom_eq_translate htrans hA _ (k ≫ g)
    (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb]) hk,
    A.pullHom_gluedHom_eq_translate htrans hA _ k rfl rfl hk]

/-- The glued morphism for a point and itself is the identity. -/
@[simp]
lemma gluedHom_self {T : C} (a : T ⟶ X) : A.gluedHom htrans hA a a rfl = 𝟙 _ := by
  rw [A.gluedHom_eq_translate htrans hA rfl (h := 1) (by simp), A.translate_one]

/-- **The cocycle condition for glued morphisms.** For three points with the same image in `Y`, the
glued morphisms `c^* A ⟶ b^* A` and `b^* A ⟶ a^* A` compose to the glued morphism
`c^* A ⟶ a^* A`. -/
@[reassoc (attr := simp)]
lemma gluedHom_comp_gluedHom {T : C} (a b c : T ⟶ X) (hab : a ≫ p = b ≫ p) (hbc : b ≫ p = c ≫ p) :
    A.gluedHom htrans hA b c hbc ≫ A.gluedHom htrans hA a b hab =
      A.gluedHom htrans hA a c (hab.trans hbc) := by
  refine Pseudofunctor.IsPrestack.pullHom_ext (J.intersection_covering (htrans hbc) (htrans hab))
    fun S k hk ↦ ?_
  obtain ⟨h', hk'⟩ := (ρ.translateSieve_apply _ _ _).1 hk.1
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk.2
  rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ c) (k ≫ b) (k ≫ a),
    A.pullHom_gluedHom_eq_translate htrans hA _ k rfl rfl hk,
    A.pullHom_gluedHom_eq_translate htrans hA _ k rfl rfl hk',
    A.pullHom_gluedHom_eq_translate htrans hA _ k rfl rfl (h := h * h')
      (by simpa using (congrArg (· ≫ (ρ h').asHom.unop) hk).trans hk'),
    A.translate_mul h h' _ _ _ hk hk']

/-- The glued morphism is an isomorphism. -/
instance isIso_gluedHom {T : C} (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) :
    IsIso (A.gluedHom htrans hA a b hab) :=
  ⟨A.gluedHom htrans hA b a hab.symm, by simp, by simp⟩

/-- The inverse of a glued morphism is the glued morphism with the two points exchanged. -/
@[simp]
lemma inv_gluedHom {T : C} (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) :
    inv (A.gluedHom htrans hA a b hab) = A.gluedHom htrans hA b a hab.symm :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

variable {A} in
/-- Glued morphisms are natural in the equivariant object. This is not a `simp` lemma, since the
condition on the translations of `A` does not occur on the left-hand side. -/
@[reassoc]
lemma map_fiberHom_comp_gluedHom {B : EquivariantObject H (F.ActionFiber ρ)}
    (hB : ∀ {T : C} {a b : T ⟶ X} {h h' : H} (e : a ≫ (ρ h).asHom.unop = b)
      (e' : a ≫ (ρ h').asHom.unop = b), B.translate h a b e = B.translate h' a b e')
    (f : A ⟶ B) {T : C} (a b : T ⟶ X) (hab : a ≫ p = b ≫ p) :
    (F.map b.op.toLoc).toFunctor.map (fiberHom f) ≫ B.gluedHom htrans hB a b hab =
      A.gluedHom htrans hA a b hab ≫ (F.map a.op.toLoc).toFunctor.map (fiberHom f) := by
  refine Pseudofunctor.IsPrestack.pullHom_ext (htrans hab) fun S k hk ↦ ?_
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk
  rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ b) (k ≫ a),
    Pseudofunctor.pullHom_comp _ _ k (k ≫ b) (k ≫ a) (k ≫ a),
    Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
    A.pullHom_gluedHom_eq_translate htrans hA _ k rfl rfl hk,
    B.pullHom_gluedHom_eq_translate htrans hB _ k rfl rfl hk, map_fiberHom_comp_translate]

/-- **The descent datum of an equivariant object.** Let `F` be a prestack, and let `p : X ⟶ Y` be a
morphism such that two points of `X` with the same image in `Y` differ locally by an element of `H`.
An equivariant object over `X` whose translations depend only on the two points has a descent datum
along `p`, whose transition morphisms are glued from translations. -/
@[expose, simps]
noncomputable def descentData : F.DescentData (fun _ : PUnit.{1} ↦ p) where
  obj _ := A.fiberObj
  hom _ _ _ _ b a hb ha := A.gluedHom htrans hA a b (ha.trans hb.symm)
  pullHom_hom _ _ g _ _ _ _ _ _ _ _ _ _ _ hb' ha' := A.pullHom_gluedHom htrans hA _ g ha' hb'
  hom_self _ _ _ a _ := A.gluedHom_self htrans hA a
  hom_comp _ _ _ _ _ c b a hc hb ha :=
    A.gluedHom_comp_gluedHom htrans hA a b c (ha.trans hb.symm) (hb.trans hc.symm)

variable (hp : ∀ h, (ρ h).asHom.unop ≫ p = p)

/-- The canonical isomorphism from the equivariant object of the descent datum of `A` to `A`. Its
underlying morphism of `F(X)` is the identity. -/
noncomputable def toEquivariantObjectDescentDataIso :
    (Pseudofunctor.DescentData.toEquivariantObject hp).obj (A.descentData htrans hA) ≅ A :=
  isoOfFiber (Iso.refl A.fiberObj) fun h ↦ by
    have key : ((A.descentData htrans hA).equivarianceIso hp h).hom = (A.fiberIso h).hom := by
      rw [Pseudofunctor.DescentData.equivarianceIso_hom, ← A.translate_id_comp_idIso_hom,
        ← A.gluedHom_eq_translate htrans hA (by simp [hp]) (Category.id_comp (ρ h).asHom.unop),
        descentData_hom]
      -- The object of `A.descentData htrans hA` is `A.fiberObj` by definition.
      rfl
    rw [Pseudofunctor.DescentData.fiberIso_toEquivariantObject_obj, key]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_hom :
    fiberHom (A.toEquivariantObjectDescentDataIso htrans hA hp).hom = 𝟙 A.fiberObj :=
  fiberHom_isoOfFiber_hom _ _

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_inv :
    fiberHom (A.toEquivariantObjectDescentDataIso htrans hA hp).inv = 𝟙 A.fiberObj :=
  fiberHom_isoOfFiber_inv _ _

end TauCeti.EquivariantObject

namespace CategoryTheory.GrothendieckTopology

open TauCeti

namespace IsDiscretePseudoTorsor

variable (hp : J.IsDiscretePseudoTorsor ρ p) [F.IsPrestack J]

include hp

/-- **Descent data along a pseudo-torsor are equivariant objects.** For a prestack `F` and a
pseudo-torsor `p : X ⟶ Y` under `H`, the functor from descent data along `p` to `H`-equivariant
objects over `X` is an equivalence. -/
theorem isEquivalence_toEquivariantObject :
    (Pseudofunctor.DescentData.toEquivariantObject (F := F) hp.comp_eq).IsEquivalence where
  full := Pseudofunctor.DescentData.full_toEquivariantObject hp.comp_eq hp.translateSieve_mem
  essSurj := ⟨fun A ↦ ⟨_, ⟨A.toEquivariantObjectDescentDataIso hp.translateSieve_mem
    (A.translate_congr hp.bot_mem_of_ne_of_translate_eq) hp.comp_eq⟩⟩⟩

/-- **Descent along a pseudo-torsor.** For a prestack `F` and a pseudo-torsor `p : X ⟶ Y` under `H`
along which descent is effective for `F`, pullback along `p` is an equivalence from `F(Y)` to
`H`-equivariant objects over `X`. -/
theorem isEquivalence_invariantPullback
    (hF : F.IsStackFor (Presieve.ofArrows (fun _ : PUnit.{1} ↦ X) fun _ ↦ p)) :
    (F.invariantPullback hp.comp_eq).IsEquivalence := by
  have := hp.isEquivalence_toEquivariantObject (F := F)
  have := (F.isStackFor_ofArrows_iff _).1 hF
  rw [Pseudofunctor.invariantPullback_eq_comp]
  infer_instance

/-- **Descent along a pseudo-torsor**, as an equivalence of categories, for a prestack with
effective descent along `p`: the functor is pullback along `p`. -/
noncomputable def invariantPullbackEquivalence
    (hF : F.IsStackFor (Presieve.ofArrows (fun _ : PUnit.{1} ↦ X) fun _ ↦ p)) :
    F.obj (.mk (op Y)) ≌ EquivariantObject H (F.ActionFiber ρ) :=
  have := hp.isEquivalence_invariantPullback hF
  (F.invariantPullback hp.comp_eq).asEquivalence

@[simp]
lemma invariantPullbackEquivalence_functor
    (hF : F.IsStackFor (Presieve.ofArrows (fun _ : PUnit.{1} ↦ X) fun _ ↦ p)) :
    (hp.invariantPullbackEquivalence hF).functor = F.invariantPullback hp.comp_eq :=
  (rfl)

end IsDiscretePseudoTorsor

namespace IsDiscreteTorsor

variable (hp : J.IsDiscreteTorsor ρ p)

include hp in
/-- **Descent along a torsor.** For a stack `F` and a torsor `p : X ⟶ Y` under `H`, pullback along
`p` is an equivalence from `F(Y)` to `H`-equivariant objects over `X`. -/
theorem isEquivalence_invariantPullback [F.IsStack J] :
    (F.invariantPullback hp.comp_eq).IsEquivalence :=
  hp.toIsDiscretePseudoTorsor.isEquivalence_invariantPullback
    (F.isStackFor _ hp.ofArrows_mem)

variable (F) in
/-- **Descent along a torsor**, as an equivalence of categories: the functor is pullback along `p`.
-/
noncomputable def invariantPullbackEquivalence [F.IsStack J] :
    F.obj (.mk (op Y)) ≌ EquivariantObject H (F.ActionFiber ρ) :=
  hp.toIsDiscretePseudoTorsor.invariantPullbackEquivalence (F.isStackFor _ hp.ofArrows_mem)

@[simp]
lemma invariantPullbackEquivalence_functor [F.IsStack J] :
    (hp.invariantPullbackEquivalence F).functor = F.invariantPullback hp.comp_eq :=
  hp.toIsDiscretePseudoTorsor.invariantPullbackEquivalence_functor _

end IsDiscreteTorsor

end CategoryTheory.GrothendieckTopology
