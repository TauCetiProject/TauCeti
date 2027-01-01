/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Restrictions of local morphisms, read on a pulled-back object

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, `M` and `N` objects of `F` over `X`, and
`φ : f₁^* M ⟶ f₂^* N` a local morphism over `P`, for `f₁ f₂ : P ⟶ X`. Its restriction along
`k : Q ⟶ P` is Mathlib's `Pseudofunctor.LocallyDiscreteOpToCat.pullHom`, a morphism
`(k ≫ f₁)^* M ⟶ (k ≫ f₂)^* N`. When `k ≫ f₁` and `k ≫ f₂` factor through a morphism
`g : X₁ ⟶ X` as `a ≫ g` and `b ≫ g`, composing with the comparison isomorphisms
`a^* (g^* M) ≅ (a ≫ g)^* M` and `(b ≫ g)^* N ≅ b^* (g^* N)` of `F` reads this restriction as a
local morphism `a^* (g^* M) ⟶ b^* (g^* N)` between pullbacks of the objects `g^* M` and `g^* N`
over `X₁` (`CategoryTheory.Pseudofunctor.pullHomMapObj`).

This is how a descent datum on an object pulls back along a morphism `g` of the objects that carry
descent data: an isomorphism `φ` over the space of the original descent datum, restricted along the
comparison `k` of the two such spaces, becomes an isomorphism over the space of the new one. The
construction is compatible with composition and identities
(`CategoryTheory.Pseudofunctor.pullHomMapObj_comp`, `CategoryTheory.Pseudofunctor.pullHomMapObj_id`)
and with further restriction (`CategoryTheory.Pseudofunctor.pullHom_pullHomMapObj`), so cocycle and
unit conditions on `φ` give cocycle and unit conditions on its restriction. An isomorphism `φ`
gives an isomorphism (`CategoryTheory.Pseudofunctor.pullHomMapObjIso`).

The construction follows Mathlib's `CategoryTheory.Pseudofunctor.DescentData.pullFunctorObjHom`,
the same composite of comparison isomorphisms around a restriction, which
`CategoryTheory.Pseudofunctor.DescentData.pullFunctorObj` uses to transport the identity and
composition conditions of a descent datum. The difference is that `pullFunctorObjHom` restricts
the whole family of morphisms of a `CategoryTheory.Pseudofunctor.DescentData` along a map of
covering families, whereas here a single local morphism `pullHom φ k` is restricted, with no
family or cover in the statement.

Further restriction in `CategoryTheory.Pseudofunctor.pullHom_pullHomMapObj` keeps the base
`X₁` fixed. A second change of base along `g' : X₂ ⟶ X₁` replaces `g^* M` and `g^* N` by their
pullbacks along `g'`. Comparing these with the pullbacks along `g' ≫ g` requires a comparison
isomorphism at each endpoint of the local morphism.

## Main declarations

* `CategoryTheory.Pseudofunctor.pullHomMapObj`: the restriction of `φ` along `k`, read on the
  pullbacks of `M` and `N` along `g`.
* `CategoryTheory.Pseudofunctor.pullHomMapObjIso`: the same construction for an isomorphism `φ`.
* `CategoryTheory.Pseudofunctor.pullHom_pullHomMapObj`: restricting it further along `h` is
  restricting `φ` along `h ≫ k`.
* `CategoryTheory.Pseudofunctor.pullHom_pullHomMapObj_overMap`: evaluation at a point of the slice.
* `CategoryTheory.Pseudofunctor.pullHomMapObj_map`: the formula for a morphism from the base.
* `CategoryTheory.Pseudofunctor.pullHomMapObj_comp_map_mapComp'_hom`: compatibility with successive
  changes of base.
-/

public section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {X X₁ P Q : C} (g : X₁ ⟶ X)
  {M N L : F.obj (.mk (op X))} {f₁ f₂ f₃ : P ⟶ X}

/-- The restriction `pullHom φ k` of a local morphism `φ : f₁^* M ⟶ f₂^* N` along `k : Q ⟶ P`,
read on the pullbacks of `M` and `N` along `g : X₁ ⟶ X` when `k ≫ f₁ = a ≫ g` and
`k ≫ f₂ = b ≫ g`: the composite `a^* (g^* M) ≅ (a ≫ g)^* M ⟶ (b ≫ g)^* N ≅ b^* (g^* N)` of the
restriction with the comparison isomorphisms of `F`. -/
def pullHomMapObj
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj N)
    (k : Q ⟶ P) (a b : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g) :
    (F.map a.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj M) ⟶
      (F.map b.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj N) :=
  (F.mapComp' g.op.toLoc a.op.toLoc (a ≫ g).op.toLoc (by rfl)).inv.toNatTrans.app M ≫
    pullHom φ k (a ≫ g) (b ≫ g) ha hb ≫
    (F.mapComp' g.op.toLoc b.op.toLoc (b ≫ g).op.toLoc (by rfl)).hom.toNatTrans.app N

/-- The defining formula of `CategoryTheory.Pseudofunctor.pullHomMapObj`. -/
lemma pullHomMapObj_def
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj N)
    (k : Q ⟶ P) (a b : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g) :
    pullHomMapObj g φ k a b ha hb =
      (F.mapComp' g.op.toLoc a.op.toLoc (a ≫ g).op.toLoc (by rfl)).inv.toNatTrans.app M ≫
        pullHom φ k (a ≫ g) (b ≫ g) ha hb ≫
        (F.mapComp' g.op.toLoc b.op.toLoc (b ≫ g).op.toLoc (by rfl)).hom.toNatTrans.app N :=
  (rfl)

/-- Equal comparison morphisms give equal restrictions on the pulled-back objects. -/
lemma pullHomMapObj_congr
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj N)
    {k k' : Q ⟶ P} (a b : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g)
    (ha' : k' ≫ f₁ = a ≫ g) (hb' : k' ≫ f₂ = b ≫ g) (h : k = k') :
    pullHomMapObj g φ k a b ha hb = pullHomMapObj g φ k' a b ha' hb' := by
  subst k'
  rfl

/-- Reading restrictions on pulled-back objects is compatible with composition. -/
@[reassoc (attr := simp)]
lemma pullHomMapObj_comp
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj N)
    (ψ : (F.map f₂.op.toLoc).toFunctor.obj N ⟶ (F.map f₃.op.toLoc).toFunctor.obj L)
    (k : Q ⟶ P) (a b c : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g)
    (hc : k ≫ f₃ = c ≫ g) :
    pullHomMapObj g φ k a b ha hb ≫ pullHomMapObj g ψ k b c hb hc =
      pullHomMapObj g (φ ≫ ψ) k a c ha hc := by
  rw [pullHomMapObj, pullHomMapObj, pullHomMapObj, pullHom_comp _ _ k (a ≫ g) (b ≫ g) (c ≫ g)
    ha hb hc]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

/-- Reading the restriction of an identity on a pulled-back object gives an identity. -/
@[simp]
lemma pullHomMapObj_id (k : Q ⟶ P) (a : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) :
    pullHomMapObj g (𝟙 ((F.map f₁.op.toLoc).toFunctor.obj M)) k a a ha ha = 𝟙 _ := by
  simp [pullHomMapObj]

/-- Restricting a morphism pulled back from the base and reading it over the new base
gives the iterated pullback of that morphism. -/
@[simp]
lemma pullHomMapObj_map (φ : M ⟶ N) (k : Q ⟶ P) (a : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) :
    pullHomMapObj g ((F.map f₁.op.toLoc).toFunctor.map φ) k a a ha ha =
      (F.map a.op.toLoc).toFunctor.map ((F.map g.op.toLoc).toFunctor.map φ) := by
  rw [pullHomMapObj_def, pullHom_map, mapComp'_naturality_1]

/-- Reading on a pulled-back object the restriction along `k` of a restriction along `k₀` is
reading the restriction along `k ≫ k₀`. -/
@[simp]
lemma pullHomMapObj_pullHom {P₀ : C} {e₁ e₂ : P₀ ⟶ X}
    (φ : (F.map e₁.op.toLoc).toFunctor.obj M ⟶ (F.map e₂.op.toLoc).toFunctor.obj N)
    (k₀ : P ⟶ P₀) (h₁ : k₀ ≫ e₁ = f₁) (h₂ : k₀ ≫ e₂ = f₂) (k : Q ⟶ P) (a b : Q ⟶ X₁)
    (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g) :
    pullHomMapObj g (pullHom φ k₀ f₁ f₂ h₁ h₂) k a b ha hb =
      pullHomMapObj g φ (k ≫ k₀) a b (by rw [Category.assoc, h₁, ha])
        (by rw [Category.assoc, h₂, hb]) := by
  simp only [pullHomMapObj, pullHom_pullHom]

/-- Restricting along `h` a restriction along `k` read on pulled-back objects is reading the
restriction along `h ≫ k`. -/
@[simp]
lemma pullHom_pullHomMapObj
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj N)
    (k : Q ⟶ P) (a b : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g) {Q' : C}
    (h : Q' ⟶ Q) (a' b' : Q' ⟶ X₁) (ha' : h ≫ a = a') (hb' : h ≫ b = b') :
    pullHom (pullHomMapObj g φ k a b ha hb) h a' b' ha' hb' =
      pullHomMapObj g φ (h ≫ k) a' b' (by rw [← ha', Category.assoc, ha, Category.assoc])
        (by rw [← hb', Category.assoc, hb, Category.assoc]) := by
  subst ha' hb'
  -- Restrict each of the three factors of `pullHomMapObj` along `h`. The result is the defining
  -- composite of `pullHomMapObj` along `h ≫ k`, which the final unfolding closes.
  rw [pullHomMapObj, pullHom_comp _ _ h _ ((h ≫ a) ≫ g) _ rfl (by simp) rfl,
    pullHom_comp _ _ h _ ((h ≫ b) ≫ g) _ (by simp) (by simp) rfl,
    pullHom_mapComp'_inv (hk := rfl), pullHom_mapComp'_hom (hk := rfl), pullHom_pullHom,
    pullHomMapObj]

/-- Changing base twice on a local morphism agrees with changing base along the composite,
up to the comparison isomorphisms of the pseudofunctor at the two endpoints. -/
@[reassoc]
lemma pullHomMapObj_comp_map_mapComp'_hom
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M ⟶ (F.map f₂.op.toLoc).toFunctor.obj N)
    (k : Q ⟶ P) (a b : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g)
    {X₂ R : C} (g' : X₂ ⟶ X₁) (l : R ⟶ Q) (a' b' : R ⟶ X₂)
    (ha' : l ≫ a = a' ≫ g') (hb' : l ≫ b = b' ≫ g') :
    pullHomMapObj (g' ≫ g) φ (l ≫ k) a' b' (by rw [Category.assoc, ha, ← Category.assoc,
      ha', Category.assoc]) (by rw [Category.assoc, hb, ← Category.assoc, hb', Category.assoc]) ≫
        (F.map b'.op.toLoc).toFunctor.map
          ((F.mapComp' g.op.toLoc g'.op.toLoc (g' ≫ g).op.toLoc).hom.toNatTrans.app N) =
      (F.map a'.op.toLoc).toFunctor.map
          ((F.mapComp' g.op.toLoc g'.op.toLoc (g' ≫ g).op.toLoc).hom.toNatTrans.app M) ≫
        pullHomMapObj g' (pullHomMapObj g φ k a b ha hb) l a' b' ha' hb' := by
  rw [pullHomMapObj_def g',
    pullHom_pullHomMapObj g φ k a b ha hb l (a' ≫ g') (b' ≫ g') ha' hb']
  rw [pullHomMapObj_def (g' ≫ g), pullHomMapObj_def g]
  -- Expand the comparison at each end of the single base change.
  simp only [Category.assoc]
  rw [F.mapComp'₀₂₃_inv_app g.op.toLoc g'.op.toLoc a'.op.toLoc (g' ≫ g).op.toLoc
    (a' ≫ g').op.toLoc (a' ≫ g' ≫ g).op.toLoc rfl rfl rfl]
  rw [← F.mapComp'₀₁₃_hom_comp_whiskerLeft_mapComp'_hom_app g.op.toLoc g'.op.toLoc b'.op.toLoc
    (g' ≫ g).op.toLoc (b' ≫ g').op.toLoc (b' ≫ g' ≫ g).op.toLoc rfl rfl
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp])]
  simp only [Category.assoc]
  -- Reassociate the endpoints together with the proofs indexing the comparisons and pullHom.
  generalize_proofs
  rename_i ca ha'' hb'' cb
  revert ca ha'' hb'' cb
  rw [Category.assoc a' g' g, Category.assoc b' g' g]
  intros
  rfl

/-- The restriction of an isomorphism `e : f₁^* M ≅ f₂^* N` along `k`, read on the pullbacks of
`M` and `N` along `g`: the isomorphism `a^* (g^* M) ≅ b^* (g^* N)` with components
`CategoryTheory.Pseudofunctor.pullHomMapObj` of `e.hom` and of `e.inv`. -/
@[expose, simps]
def pullHomMapObjIso
    (e : (F.map f₁.op.toLoc).toFunctor.obj M ≅ (F.map f₂.op.toLoc).toFunctor.obj N)
    (k : Q ⟶ P) (a b : Q ⟶ X₁) (ha : k ≫ f₁ = a ≫ g) (hb : k ≫ f₂ = b ≫ g) :
    (F.map a.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj M) ≅
      (F.map b.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj N) where
  hom := pullHomMapObj g e.hom k a b ha hb
  inv := pullHomMapObj g e.inv k b a hb ha

/-- Reading a restriction on the pulled-back objects and evaluating at a point of the new slice
is the same as evaluating at its image and applying the comparison of presheaves of morphisms. -/
lemma pullHom_pullHomMapObj_overMap {P : Over X} {Q : Over X₁}
    (t : (Over.map g).obj Q ⟶ P)
    (a : (F.map P.hom.op.toLoc).toFunctor.obj M ⟶ (F.map P.hom.op.toLoc).toFunctor.obj N)
    {T : C} {q : T ⟶ X₁} (x : Over.mk q ⟶ Q) :
    pullHom (pullHomMapObj g a t.left Q.hom Q.hom (Over.w t) (Over.w t))
        x.left q q (Over.w x) (Over.w x) =
      (F.overMapCompPresheafHomIso M N g).hom.app (op (Over.mk q))
        (pullHom a ((Over.map g).map x ≫ t).left (q ≫ g) (q ≫ g)
          (Over.w ((Over.map g).map x ≫ t)) (Over.w ((Over.map g).map x ≫ t))) := by
  rw [pullHom_pullHomMapObj g a t.left Q.hom Q.hom (Over.w t) (Over.w t)
    x.left q q (Over.w x) (Over.w x)]
  have he : ((Over.map g).map x ≫ t).left = x.left ≫ t.left := by
    rw [Over.comp_left, Over.map_map_left]
  have hw : (x.left ≫ t.left) ≫ P.hom = q ≫ g := by
    rw [← he]
    exact Over.w ((Over.map g).map x ≫ t)
  rw [pullHomMapObj_congr g a q q hw hw (Over.w ((Over.map g).map x ≫ t))
    (Over.w ((Over.map g).map x ≫ t)) he.symm]
  simp only [pullHomMapObj_def, overMapCompPresheafHomIso_hom_app_mk, compIso_hom, compIso_inv]

end CategoryTheory.Pseudofunctor
