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

## Main declarations

* `CategoryTheory.Pseudofunctor.pullHomMapObj`: the restriction of `φ` along `k`, read on the
  pullbacks of `M` and `N` along `g`.
* `CategoryTheory.Pseudofunctor.pullHomMapObjIso`: the same construction for an isomorphism `φ`.
* `CategoryTheory.Pseudofunctor.pullHom_pullHomMapObj`: restricting it further along `h` is
  restricting `φ` along `h ≫ k`.
* `CategoryTheory.Pseudofunctor.pullHom_map_comp_comp_map`: restriction commutes with changing the
  two objects.
-/

public section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {X X₁ P Q : C} (g : X₁ ⟶ X)
  {M N L : F.obj (.mk (op X))} {f₁ f₂ f₃ : P ⟶ X}

/-- Restriction of local morphisms commutes with changing the two objects: the restriction along `k`
of the composite of `φ : f₁^* M' ⟶ f₂^* N` with the pullbacks of `a : M ⟶ M'` and `b : N ⟶ N'` is the
composite of the restriction of `φ` with the pullbacks of `a` and `b`. -/
lemma pullHom_map_comp_comp_map {Y₁ Y₂ : C} {M M' : F.obj (.mk (op Y₁))} {N N' : F.obj (.mk (op Y₂))}
    {f₁ : P ⟶ Y₁} {f₂ : P ⟶ Y₂} (a : M ⟶ M')
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M' ⟶ (F.map f₂.op.toLoc).toFunctor.obj N)
    (b : N ⟶ N') (k : Q ⟶ P) (x : Q ⟶ Y₁) (y : Q ⟶ Y₂) (hx : k ≫ f₁ = x) (hy : k ≫ f₂ = y) :
    pullHom ((F.map f₁.op.toLoc).toFunctor.map a ≫ φ ≫ (F.map f₂.op.toLoc).toFunctor.map b)
        k x y hx hy =
      (F.map x.op.toLoc).toFunctor.map a ≫ pullHom φ k x y hx hy ≫
        (F.map y.op.toLoc).toFunctor.map b := by
  simp only [pullHom, Functor.map_comp, Category.assoc]
  rw [← mapComp'_hom_naturality_assoc, mapComp'_inv_naturality]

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

end CategoryTheory.Pseudofunctor
