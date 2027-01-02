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
`b` of `X` which differ locally by elements `h` of `H` with `b = a h`, the translations
`b^* A ≅ a^* A` by these `h` exist locally. If they do not depend on `h`, then they glue to an
isomorphism. If this applies to all pairs of points with the same image in `Y`, it defines a descent
datum along `p`. Over a pseudo-torsor the translations never depend on `h`. For a general action
this is a condition on `A`.

For a finite type `ι` and commuting automorphisms `φ_i` of `X`, let the abstract group `∏_i ℤ` act
on `X` such that the `i`-th generator acts by `φ_i`. An equivariant object for this action has an
isomorphism `h^* A ≅ A` for every element `h`, compatible with products. This is the analogue, for a
pseudofunctor with values in ordinary categories, of a system of partial Frobenii in the sense of
Fargues and Scholze. If a morphism `p : X ⟶ Y` is a torsor for this action, that is, if it satisfies
`CategoryTheory.GrothendieckTopology.IsDiscreteTorsor`, then the theorem identifies
`∏_i ℤ`-equivariant objects with objects over `Y`. That the automorphisms commute does not make a
quotient map a torsor. Fargues and Scholze use such an identification for a product of copies of the
diamond of the completed maximal unramified extension of a local field, with the Frobenius maps of
the factors, whose quotient is a product of copies of `Div¹`, and for derived categories of solid
sheaves. Neither the description of these equivariant objects by commuting isomorphisms
`φ_i^* A ≅ A` for the generators nor the higher coherences of that setting are treated here.

## Main definitions and results

* `CategoryTheory.Pseudofunctor.DescentData.full_toEquivariantObject`: for a prestack and a locally
  transitive action, morphisms of equivariant objects are morphisms of descent data. This follows
  from `CategoryTheory.Pseudofunctor.DescentData.full_toEquivariantObject_of_jointlyFaithful`, which
  needs no topology.
* `TauCeti.EquivariantObject.descentData`: for a prestack and a locally transitive action, the
  descent datum of an equivariant object whose translations depend only on the two points.
* `TauCeti.EquivariantObject.gluedHom`: its transition morphisms, for two points which differ
  locally by an element of `H`.
* `CategoryTheory.GrothendieckTopology.IsDiscretePseudoTorsor.isEquivalence_toEquivariantObject`:
  for a prestack, descent data along a pseudo-torsor are equivariant objects. This follows from
  `CategoryTheory.Pseudofunctor.DescentData.isEquivalence_toEquivariantObject_of_translate_congr`,
  where the action need not be free.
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
  rw [Pseudofunctor.pullHom_map_comp, Pseudofunctor.pullHom_comp_map,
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
          -- The underlying objects are `D.obj ⟨⟩` and `D'.obj ⟨⟩` by definition.
          exact key) q b a hb ha },
      EquivariantObject.fiberHom_ext (fiberHom_toEquivariantObject_map hp _)⟩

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

/-- Let `F` be a prestack. Translations between the same points `T ⟶ X` by two elements of `H`
agree, if the elements are equal unless `T` is covered by the empty family: in that case parallel
morphisms of a prestack over `T` are equal. -/
lemma translate_congr (A : EquivariantObject H (F.ActionFiber ρ)) {T : C} {a b : T ⟶ X} {h h' : H}
    (hT : h ≠ h' → ⊥ ∈ J T) (e : a ≫ (ρ h).asHom.unop = b) (e' : a ≫ (ρ h').asHom.unop = b) :
    A.translate h a b e = A.translate h' a b e' := by
  by_cases hh : h = h'
  · subst hh; rfl
  · exact Pseudofunctor.IsPrestack.hom_ext (hT hh) fun _ _ hg ↦ hg.elim

variable (A : EquivariantObject H (F.ActionFiber ρ))
  (hA : ∀ {T : C} {a b : T ⟶ X} {h h' : H} (e : a ≫ (ρ h).asHom.unop = b)
    (e' : a ≫ (ρ h').asHom.unop = b), A.translate h a b e = A.translate h' a b e')

/-- Let `F` be a prestack, and suppose that the translations of `A` depend only on the two points.
For two points `a` and `b` of `X` such that locally `b = a h` for an element `h` of `H`, this is the
morphism `b^* A ⟶ a^* A` glued from the translations by these elements. -/
noncomputable def gluedHom {T : C} (a b : T ⟶ X) (hab : ρ.translateSieve a b ∈ J T) :
    (F.map b.op.toLoc).toFunctor.obj A.fiberObj ⟶ (F.map a.op.toLoc).toFunctor.obj A.fiberObj :=
  Pseudofunctor.IsPrestack.glue hab
    (fun _ _ b' a' hb ha hg ↦ A.translate ((ρ.translateSieve_apply _ _ _).1 hg).choose a' b'
      (by rw [← ha, ← hb, ((ρ.translateSieve_apply _ _ _).1 hg).choose_spec]))
    fun _ _ _ _ _ _ _ _ _ _ _ _ hb' ha' _ _ ↦ by
      rw [A.pullHom_translate]
      exact hA _ _

/-- Where `b = a h`, the glued morphism is the translation by `h`. -/
lemma pullHom_gluedHom_eq_translate {T : C} {a b : T ⟶ X} (hab : ρ.translateSieve a b ∈ J T)
    {T' : C} (g : T' ⟶ T) {a' b' : T' ⟶ X} (ha : g ≫ a = a') (hb : g ≫ b = b') {h : H}
    (e : a' ≫ (ρ h).asHom.unop = b') :
    pullHom (A.gluedHom hA a b hab) g b' a' hb ha = A.translate h a' b' e :=
  (Pseudofunctor.IsPrestack.pullHom_glue _ _ _ g b' a' hb ha
    ((ρ.translateSieve_apply _ _ _).2 ⟨h, by rw [ha, hb, e]⟩)).trans (hA _ _)

/-- If `b = a h` globally, the glued morphism is the translation by `h`. -/
lemma gluedHom_eq_translate {T : C} {a b : T ⟶ X} (hab : ρ.translateSieve a b ∈ J T) {h : H}
    (e : a ≫ (ρ h).asHom.unop = b) : A.gluedHom hA a b hab = A.translate h a b e := by
  rw [← A.pullHom_gluedHom_eq_translate hA hab (𝟙 T) (Category.id_comp a) (Category.id_comp b) e,
    pullHom_id]

/-- Glued morphisms are compatible with restriction along `g : T' ⟶ T`. -/
@[simp]
lemma pullHom_gluedHom {T : C} {a b : T ⟶ X} (hab : ρ.translateSieve a b ∈ J T) {T' : C}
    (g : T' ⟶ T) {a' b' : T' ⟶ X} (ha : g ≫ a = a') (hb : g ≫ b = b') :
    pullHom (A.gluedHom hA a b hab) g b' a' hb ha =
      A.gluedHom (J := J) hA a' b' (by
        rw [← ha, ← hb, ← ρ.pullback_translateSieve]; exact J.pullback_stable g hab) := by
  have hab' : ρ.translateSieve a' b' ∈ J T' := by
    rw [← ha, ← hb, ← ρ.pullback_translateSieve]; exact J.pullback_stable g hab
  refine Pseudofunctor.IsPrestack.pullHom_ext hab' fun S k hk ↦ ?_
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk
  rw [pullHom_pullHom, A.pullHom_gluedHom_eq_translate hA _ (k ≫ g)
    (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb]) hk,
    A.pullHom_gluedHom_eq_translate hA _ k rfl rfl hk]

/-- The glued morphism for a point and itself is the identity. -/
@[simp]
lemma gluedHom_self {T : C} (a : T ⟶ X) (ha : ρ.translateSieve a a ∈ J T) :
    A.gluedHom hA a a ha = 𝟙 _ := by
  rw [A.gluedHom_eq_translate hA ha (h := 1) (by simp), A.translate_one]

/-- **The cocycle condition for glued morphisms.** If the points `a`, `b` and the points `b`, `c`
differ locally by elements of `H`, the glued morphisms `c^* A ⟶ b^* A` and `b^* A ⟶ a^* A` compose
to the glued morphism `c^* A ⟶ a^* A`. -/
@[reassoc (attr := simp)]
lemma gluedHom_comp_gluedHom {T : C} (a b c : T ⟶ X) (hab : ρ.translateSieve a b ∈ J T)
    (hbc : ρ.translateSieve b c ∈ J T) :
    A.gluedHom hA b c hbc ≫ A.gluedHom hA a b hab =
      A.gluedHom hA a c (J.superset_covering (ρ.translateSieve_inf_le a b c)
        (J.intersection_covering hab hbc)) := by
  refine Pseudofunctor.IsPrestack.pullHom_ext (J.intersection_covering hab hbc) fun S k hk ↦ ?_
  obtain ⟨h, hk₁⟩ := (ρ.translateSieve_apply _ _ _).1 hk.1
  obtain ⟨h', hk₂⟩ := (ρ.translateSieve_apply _ _ _).1 hk.2
  rw [Pseudofunctor.pullHom_comp _ _ k (k ≫ c) (k ≫ b) (k ≫ a),
    A.pullHom_gluedHom_eq_translate hA _ k rfl rfl hk₁,
    A.pullHom_gluedHom_eq_translate hA _ k rfl rfl hk₂,
    A.pullHom_gluedHom_eq_translate hA _ k rfl rfl (h := h * h')
      (by simpa using (congrArg (· ≫ (ρ h').asHom.unop) hk₁).trans hk₂),
    A.translate_mul h h' _ _ _ hk₁ hk₂]

/-- The glued morphism is an isomorphism, since translations are isomorphisms. -/
instance isIso_gluedHom {T : C} (a b : T ⟶ X) (hab : ρ.translateSieve a b ∈ J T) :
    IsIso (A.gluedHom hA a b hab) := by
  refine Pseudofunctor.IsPrestack.isIso_of_isIso_map hab _ fun S k hk ↦ ?_
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk
  rw [← isIso_pullHom_iff _ k (k ≫ b) (k ≫ a) rfl rfl,
    A.pullHom_gluedHom_eq_translate hA _ k rfl rfl hk]
  infer_instance

/-- If also `a = b h` locally for elements `h` of `H`, the inverse of the glued morphism for `a` and
`b` is the glued morphism for `b` and `a`. -/
@[simp]
lemma inv_gluedHom {T : C} (a b : T ⟶ X) (hab : ρ.translateSieve a b ∈ J T)
    (hba : ρ.translateSieve b a ∈ J T) :
    inv (A.gluedHom hA a b hab) = A.gluedHom hA b a hba :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

variable {A} in
/-- Glued morphisms are natural in the equivariant object. This is not a `simp` lemma, since the
condition on the translations of `A` does not occur on the left-hand side. -/
@[reassoc]
lemma map_fiberHom_comp_gluedHom {B : EquivariantObject H (F.ActionFiber ρ)}
    (hB : ∀ {T : C} {a b : T ⟶ X} {h h' : H} (e : a ≫ (ρ h).asHom.unop = b)
      (e' : a ≫ (ρ h').asHom.unop = b), B.translate h a b e = B.translate h' a b e')
    (f : A ⟶ B) {T : C} (a b : T ⟶ X) (hab : ρ.translateSieve a b ∈ J T) :
    (F.map b.op.toLoc).toFunctor.map (fiberHom f) ≫ B.gluedHom hB a b hab =
      A.gluedHom hA a b hab ≫ (F.map a.op.toLoc).toFunctor.map (fiberHom f) := by
  refine Pseudofunctor.IsPrestack.pullHom_ext hab fun S k hk ↦ ?_
  obtain ⟨h, hk⟩ := (ρ.translateSieve_apply _ _ _).1 hk
  rw [Pseudofunctor.pullHom_map_comp, Pseudofunctor.pullHom_comp_map,
    A.pullHom_gluedHom_eq_translate hA _ k rfl rfl hk,
    B.pullHom_gluedHom_eq_translate hB _ k rfl rfl hk, map_fiberHom_comp_translate]

variable (htrans : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → ρ.translateSieve a b ∈ J T)

/-- **The descent datum of an equivariant object.** Let `F` be a prestack, and let `p : X ⟶ Y` be a
morphism such that two points of `X` with the same image in `Y` differ locally by an element of `H`.
An equivariant object over `X` whose translations depend only on the two points has a descent datum
along `p`, whose transition morphisms are glued from translations. -/
@[expose, simps hom]
noncomputable def descentData : F.DescentData (fun _ : PUnit.{1} ↦ p) where
  obj _ := A.fiberObj
  hom _ _ _ _ b a hb ha := A.gluedHom hA a b (htrans (ha.trans hb.symm))
  pullHom_hom _ _ g _ _ _ _ _ _ _ _ _ _ _ hb' ha' := A.pullHom_gluedHom hA _ g ha' hb'
  hom_self _ _ _ a _ := A.gluedHom_self hA a _
  hom_comp _ _ _ _ _ c b a hc hb ha :=
    A.gluedHom_comp_gluedHom hA a b c (htrans (ha.trans hb.symm)) (htrans (hb.trans hc.symm))

/-- The object of the descent datum of `A` is the object of `F(X)` underlying `A`. -/
@[simp]
lemma descentData_obj (i : PUnit.{1}) : (A.descentData hA htrans).obj i = A.fiberObj :=
  rfl

variable (hp : ∀ h, (ρ h).asHom.unop ≫ p = p)

/-- The isomorphisms `h^* A ≅ A` given by the descent datum of `A` are those of `A`. -/
@[simp]
lemma equivarianceIso_descentData (h : H) :
    (A.descentData hA htrans).equivarianceIso hp h = A.fiberIso h := by
  refine Iso.ext ?_
  rw [Pseudofunctor.DescentData.equivarianceIso_hom, ← A.translate_id_comp_idIso_hom,
    ← A.gluedHom_eq_translate hA (htrans (by simp [hp])) (Category.id_comp (ρ h).asHom.unop),
    descentData_hom]
  -- The object of `A.descentData hA htrans` is `A.fiberObj` by definition.
  rfl

/-- The canonical isomorphism from the equivariant object of the descent datum of `A` to `A`. Its
underlying morphism of `F(X)` is the identity. -/
noncomputable def toEquivariantObjectDescentDataIso :
    (Pseudofunctor.DescentData.toEquivariantObject hp).obj (A.descentData hA htrans) ≅ A :=
  isoOfFiber (Iso.refl A.fiberObj) fun h ↦ by
    rw [Pseudofunctor.DescentData.fiberIso_toEquivariantObject_obj, equivarianceIso_descentData]
    -- The source is `A.fiberObj` by definition, but not syntactically, so `rw` does not apply.
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_hom :
    fiberHom (A.toEquivariantObjectDescentDataIso hA htrans hp).hom = 𝟙 A.fiberObj :=
  fiberHom_isoOfFiber_hom _ _

@[simp]
lemma fiberHom_toEquivariantObjectDescentDataIso_inv :
    fiberHom (A.toEquivariantObjectDescentDataIso hA htrans hp).inv = 𝟙 A.fiberObj :=
  fiberHom_isoOfFiber_inv _ _

end TauCeti.EquivariantObject

namespace CategoryTheory.Pseudofunctor.DescentData

open TauCeti in
/-- **Descent data are equivariant objects.** Let `F` be a prestack, and let `p : X ⟶ Y` be an
invariant morphism such that two points of `X` with the same image in `Y` differ locally by an
element of `H`. If the translations of every equivariant object over `X` depend only on the two
points, then the functor from descent data along `p` to equivariant objects is an equivalence. -/
theorem isEquivalence_toEquivariantObject_of_translate_congr
    [F.IsPrestack J] (hp : ∀ h, (ρ h).asHom.unop ≫ p = p)
    (htrans : ∀ {T : C} {a b : T ⟶ X}, a ≫ p = b ≫ p → ρ.translateSieve a b ∈ J T)
    (hA : ∀ (A : EquivariantObject H (F.ActionFiber ρ)) {T : C} {a b : T ⟶ X} {h h' : H}
      (e : a ≫ (ρ h).asHom.unop = b) (e' : a ≫ (ρ h').asHom.unop = b),
      A.translate h a b e = A.translate h' a b e') :
    (toEquivariantObject (F := F) hp).IsEquivalence where
  full := full_toEquivariantObject hp htrans
  essSurj := ⟨fun A ↦ ⟨_, ⟨A.toEquivariantObjectDescentDataIso (hA A) htrans hp⟩⟩⟩

end CategoryTheory.Pseudofunctor.DescentData

namespace CategoryTheory.GrothendieckTopology

open TauCeti

namespace IsDiscretePseudoTorsor

variable (hp : J.IsDiscretePseudoTorsor ρ p) [F.IsPrestack J]

include hp

/-- **Descent data along a pseudo-torsor are equivariant objects.** For a prestack `F` and a
pseudo-torsor `p : X ⟶ Y` under `H`, the functor from descent data along `p` to `H`-equivariant
objects over `X` is an equivalence. -/
theorem isEquivalence_toEquivariantObject :
    (Pseudofunctor.DescentData.toEquivariantObject (F := F) hp.comp_eq).IsEquivalence :=
  Pseudofunctor.DescentData.isEquivalence_toEquivariantObject_of_translate_congr hp.comp_eq
    hp.translateSieve_mem fun A _ a _ _ _ e e' ↦
      A.translate_congr (fun hne ↦ hp.bot_mem_of_ne_of_translate_eq a hne (e.trans e'.symm)) e e'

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
