/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
public import TauCeti.CategoryTheory.Sites.Descent.AutomorphismGroup
public import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Twisting an object of a pseudofunctor by a cocycle

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, `S` an object of `C` and `G` a presheaf of
groups on `Over S`. A *representation* of `G` in `F` is an object `V` of `F` over `S` together with
an action of `G` on its pullbacks, that is, a morphism from `G` to the presheaf of automorphisms of
`V`. For the pseudofunctor of quasi-coherent modules and the functor of points of a group scheme
this is a linear action on a quasi-coherent module over the base.

Let `f i : X i ⟶ S` be a family of morphisms and `γ` a `1`-cocycle of `G` on this family (Mathlib's
`CategoryTheory.PresheafOfGroups.OneCocycle`). The pullbacks of `V` to the `X i`, glued by the
action of the values of `γ`, form a descent datum, the *twist* of `V` by `γ`. When descent along the
family is effective it comes from an object over `S`, the object *associated* with `V` and `γ`. Its
pullback to `X i` is identified with that of `V`, and over an object with maps to `X i₁` and `X i₂`
the two identifications differ by the action of `γ`. This property characterizes it up to a unique
isomorphism compatible with the identifications.

## Conventions

If `s i` are sections of a right `G`-torsor `P` over the `X i`, its cocycle is given by
`s i • γ i j = s j`. The gluing morphism from the restriction to `X i₁` to the restriction to `X i₂`
is the action of `γ i₂ i₁`. This is the rule `(s i₁, v) = (s i₂ • γ i₂ i₁, v) ∼ (s i₂, γ i₂ i₁ • v)`
in the quotient of `P × V` by `(t, v) ∼ (t • g, g⁻¹ • v)`. For sections `s i` of a left torsor the
cocycle is given by `γ i j • s j = s i`, and the same rule holds for the quotient by
`(t, v) ∼ (g • t, g • v)`.

## Main declarations

* `CategoryTheory.Pseudofunctor.Representation F G`: objects of `F` over `S` with an action of `G`,
  a category whose morphisms commute with the actions.
* `CategoryTheory.Pseudofunctor.Representation.ofAction`: the representation given by isomorphisms
  of the pullbacks of an object that satisfy the laws of an action.
* `CategoryTheory.PresheafOfGroups.OneCocycle.twist`: the functor from representations to descent
  data given by a cocycle.
* `CategoryTheory.PresheafOfGroups.OneCocycle.associated`: the functor sending a representation to
  its associated object over `S`, when descent along the family is effective.
* `CategoryTheory.PresheafOfGroups.OneCocycle.associatedCompMapIso`: the natural identification of
  the pullbacks to `X i`, with the overlap formula
  `pullHom_associatedCompMapIso_hom_app_comp_action_hom`.
* `CategoryTheory.PresheafOfGroups.OneCocycle.isoAssociated`: an object over `S` whose pullbacks to
  the `X i` are identified with those of `V` compatibly with `γ` is the associated object, by a
  unique isomorphism (`eq_isoAssociated`).

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.5.8, for the classical
  case: the sheaf on `X/H` associated with a representation of `H` and the torsor `X ⟶ X/H`.
* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*, 1990,
  Chapter III, Lemma 3.1(a), for the equivalence between vector bundles on the base of a torsor and
  equivariant vector bundles on the torsor.
* J. Giraud, *Cohomologie non abélienne*, 1971, Chapitre III, for torsors and contracted products.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

universe v v' u u'

variable {C : Type u} [Category.{v} C]

/-- A representation of a presheaf of groups `G` on `Over S` in a pseudofunctor `F`: an object of
`F` over `S` with a homomorphism from `G` to its presheaf of automorphisms. Use
`Representation.action` for the action of a section of `G` over `q : Y ⟶ S` on the pullback
along `q`. -/
structure Representation (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) {S : C}
    (G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}) where
  /-- The object on which the group acts. -/
  obj : F.obj (.mk (op S))
  /-- The homomorphism to the presheaf of automorphisms. -/
  ρ : G ⟶ F.automorphismPresheaf obj

namespace Representation

variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C} {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}}

/-- The automorphism by which a section `g` of `G` over `q : Y ⟶ S` acts on the pullback of a
representation along `q`. -/
def action (V : F.Representation G) {Y : C} (q : Y ⟶ S) (g : G.obj (op (Over.mk q))) :
    (F.map q.op.toLoc).toFunctor.obj V.obj ≅ (F.map q.op.toLoc).toFunctor.obj V.obj :=
  Aut.asIso (V.ρ.app (op (Over.mk q)) g)

/-- The action of a section of `G` is its image under the homomorphism `V.ρ`. -/
lemma action_def (V : F.Representation G) {Y : C} (q : Y ⟶ S) (g : G.obj (op (Over.mk q))) :
    V.action q g = Aut.asIso (V.ρ.app (op (Over.mk q)) g) := (rfl)

-- In the next three proofs, sections of `F.automorphismPresheaf V.obj` over `q` are by definition
-- automorphisms of the pullback of `V.obj` along `q`. The argument `X` lets the `Aut` lemmas apply.
@[simp]
lemma action_one (V : F.Representation G) {Y : C} (q : Y ⟶ S) : V.action q 1 = Iso.refl _ := by
  rw [action_def, map_one]
  exact Aut.one_asIso (X := (F.map q.op.toLoc).toFunctor.obj V.obj)

/-- The action is a left action: `g * h` acts by `h` followed by `g`. -/
@[simp]
lemma action_mul (V : F.Representation G) {Y : C} (q : Y ⟶ S) (g h : G.obj (op (Over.mk q))) :
    V.action q (g * h) = V.action q h ≪≫ V.action q g := by
  simp only [action_def, map_mul]
  exact Aut.mul_asIso (X := (F.map q.op.toLoc).toFunctor.obj V.obj) _ _

@[simp]
lemma action_inv (V : F.Representation G) {Y : C} (q : Y ⟶ S) (g : G.obj (op (Over.mk q))) :
    V.action q g⁻¹ = (V.action q g).symm := by
  simp only [action_def, map_inv]
  exact Aut.inv_asIso (X := (F.map q.op.toLoc).toFunctor.obj V.obj) _

/-- The action is compatible with pullback along `k : Y' ⟶ Y`. -/
@[simp↓]
lemma pullHom_action_hom (V : F.Representation G) {Y Y' : C} (k : Y' ⟶ Y) (q : Y ⟶ S)
    (q' : Y' ⟶ S) (hq : k ≫ q = q') (g : G.obj (op (Over.mk q))) :
    pullHom (V.action q g).hom k q' q' hq hq =
      (V.action q' (G.map (Over.homMk k hq : Over.mk q' ⟶ Over.mk q).op g)).hom := by
  have h := F.automorphismPresheaf_map_hom V.obj (Over.homMk k hq : Over.mk q' ⟶ Over.mk q).op
    (V.ρ.app (op (Over.mk q)) g)
  simp only [presheafHom_map, TypeCat.ofHom_apply, Quiver.Hom.unop_op, Over.homMk_left,
    Over.mk_hom] at h
  rw [action_def, action_def, NatTrans.naturality_apply V.ρ]
  exact h.symm

/-- A morphism of representations: a morphism of the underlying objects commuting with the action
of every section of `G`. -/
@[ext]
structure Hom (V W : F.Representation G) where
  /-- The morphism of underlying objects. -/
  hom : V.obj ⟶ W.obj
  /-- The morphism commutes with the action of every section of `G`. -/
  comm ⦃Y : C⦄ (q : Y ⟶ S) (g : G.obj (op (Over.mk q))) :
    (V.action q g).hom ≫ (F.map q.op.toLoc).toFunctor.map hom =
      (F.map q.op.toLoc).toFunctor.map hom ≫ (W.action q g).hom := by cat_disch

attribute [reassoc] Hom.comm

instance : Category (F.Representation G) where
  Hom := Hom
  id V := { hom := 𝟙 V.obj }
  comp φ ψ := { hom := φ.hom ≫ ψ.hom, comm Y q g := by simp [Hom.comm_assoc, Hom.comm] }

@[ext]
lemma hom_ext {V W : F.Representation G} {φ ψ : V ⟶ W} (h : φ.hom = ψ.hom) : φ = ψ :=
  Hom.ext h

@[simp]
lemma id_hom (V : F.Representation G) : Hom.hom (𝟙 V) = 𝟙 V.obj := (rfl)

@[simp, reassoc]
lemma comp_hom {V W U : F.Representation G} (φ : V ⟶ W) (ψ : W ⟶ U) :
    (φ ≫ ψ).hom = φ.hom ≫ ψ.hom := (rfl)

section Zero

variable [∀ X, Limits.HasZeroMorphisms (F.obj X)]
  [∀ ⦃X Y : LocallyDiscrete Cᵒᵖ⦄ (f : X ⟶ Y), (F.map f).toFunctor.PreservesZeroMorphisms]
  {V W : F.Representation G}

/-- The zero map of representations has underlying map zero. -/
instance : Zero (V ⟶ W) := ⟨{ hom := 0 }⟩

/-- Taking the underlying morphism preserves the zero morphism. -/
@[simp]
lemma zero_hom : (0 : V ⟶ W).hom = 0 := (rfl)

/-- Representations have zero morphisms when the fibres do and transitions preserve them. -/
instance : Limits.HasZeroMorphisms (F.Representation G) where

end Zero

/-- An isomorphism of the underlying objects commuting with the actions is an isomorphism of
representations. -/
def isoMk {V W : F.Representation G} (e : V.obj ≅ W.obj)
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ S) (g : G.obj (op (Over.mk q))),
      (V.action q g).hom ≫ (F.map q.op.toLoc).toFunctor.map e.hom =
        (F.map q.op.toLoc).toFunctor.map e.hom ≫ (W.action q g).hom := by cat_disch) : V ≅ W where
  hom := { hom := e.hom, comm := h }
  inv :=
    { hom := e.inv
      -- The components of `mapIso e` are the images of `e.hom` and `e.inv` by definition.
      comm Y q g := (CommSq.vert_inv (g := (F.map q.op.toLoc).toFunctor.mapIso e)
        (h := (F.map q.op.toLoc).toFunctor.mapIso e) ⟨h q g⟩).w }

@[simp]
lemma isoMk_hom_hom {V W : F.Representation G} (e : V.obj ≅ W.obj)
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ S) (g : G.obj (op (Over.mk q))),
      (V.action q g).hom ≫ (F.map q.op.toLoc).toFunctor.map e.hom =
        (F.map q.op.toLoc).toFunctor.map e.hom ≫ (W.action q g).hom) :
    (isoMk e h).hom.hom = e.hom := (rfl)

@[simp]
lemma isoMk_inv_hom {V W : F.Representation G} (e : V.obj ≅ W.obj)
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ S) (g : G.obj (op (Over.mk q))),
      (V.action q g).hom ≫ (F.map q.op.toLoc).toFunctor.map e.hom =
        (F.map q.op.toLoc).toFunctor.map e.hom ≫ (W.action q g).hom) :
    (isoMk e h).inv.hom = e.inv := (rfl)

variable (F G) in
/-- The functor forgetting the action of `G`. -/
-- Its object function is exposed so that the statements of `forget_map` and of the formulas for
-- `associatedCompMapIso` can treat morphisms of `(forget F G).obj V` as morphisms of `V.obj`.
@[expose, simps]
def forget : F.Representation G ⥤ F.obj (.mk (op S)) where
  obj V := V.obj
  map φ := φ.hom

/-- Forgetting the action preserves zero morphisms when the fibres have zero morphisms and
the transition functors preserve them. -/
instance [∀ X, Limits.HasZeroMorphisms (F.obj X)]
    [∀ ⦃X Y : LocallyDiscrete Cᵒᵖ⦄ (f : X ⟶ Y), (F.map f).toFunctor.PreservesZeroMorphisms] :
    (forget F G).PreservesZeroMorphisms where
  map_zero _ _ := by
    rw [forget_map]
    -- The underlying objects agree by definition (`forget_obj`).
    exact zero_hom

instance : (forget F G).Faithful where
  map_injective h := by
    rw [forget_map, forget_map] at h
    -- Only the objects `(forget F G).obj V` and `V.obj` remain to be identified (`forget_obj`).
    exact hom_ext h

instance : (forget F G).ReflectsIsomorphisms where
  reflects {V W} φ hφ := by
    rw [forget_map] at hφ
    -- As above, only the objects remain to be identified (`forget_obj`).
    have : IsIso φ.hom := hφ
    have h : (isoMk (asIso φ.hom) φ.comm).hom = φ := hom_ext (by rw [isoMk_hom_hom, asIso_hom])
    rw [← h]
    exact Iso.isIso_hom _

section ofAction

/-! A representation on `M` can be given by isomorphisms of the pullbacks of `M`. The
constructor is adapted from Richard Eager's unpublished Lean formalization of Grassmannians. -/

variable (M : F.obj (.mk (op S)))
  (a : ∀ ⦃Y : C⦄ (q : Y ⟶ S), G.obj (op (Over.mk q)) →
    ((F.map q.op.toLoc).toFunctor.obj M ≅ (F.map q.op.toLoc).toFunctor.obj M))
  (mul : ∀ ⦃Y : C⦄ (q : Y ⟶ S) (g h : G.obj (op (Over.mk q))), a q (g * h) = a q h ≪≫ a q g)
  (map : ∀ ⦃Y Y' : C⦄ (k : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S) (hq : k ≫ q = q')
    (g : G.obj (op (Over.mk q))),
    pullHom (a q g).hom k q' q' hq hq = (a q' (G.map (Over.homMk k hq).op g)).hom)

/-- The representation on `M` given by a family of isomorphisms `a q g`, for `q : Y ⟶ S` and a
section `g` of `G` over `q`, that satisfies the laws of a left action and is compatible with
pullback along morphisms `Y' ⟶ Y`. In the action of `g * h`, the isomorphism for `h` precedes
the one for `g`. -/
-- The type of `ofAction_action` identifies the underlying object with `M`.
@[expose]
def ofAction : F.Representation G where
  obj := M
  ρ := {
    app T := GrpCat.ofHom (MonoidHom.mk' (fun g ↦ Aut.of (a T.unop.hom g))
      (fun g h ↦ Aut.ext (mul _ g h)))
    naturality T T' f := by
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro g
      have h := F.automorphismPresheaf_map_hom M f (Aut.of (a T.unop.hom g))
      simp only [presheafHom_map, TypeCat.ofHom_apply] at h
      exact Aut.ext (Iso.ext (h.trans (map f.unop.left _ _ (Over.w f.unop) g)).symm) }

/-- The object of `ofAction M a` is `M`. -/
@[simp]
lemma ofAction_obj : (ofAction M a mul map).obj = M := rfl

/-- The action of a section on `ofAction M a` is the given isomorphism. -/
@[simp]
lemma ofAction_action ⦃Y : C⦄ (q : Y ⟶ S) (g : G.obj (op (Over.mk q))) :
    (ofAction M a mul map).action q g = a q g :=
  (action_def _ q g).trans (rfl)

end ofAction

end Representation

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.PresheafOfGroups.OneCocycle

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

universe t v v' u u'

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {S : C}
  {G : (Over S)ᵒᵖ ⥤ GrpCat.{v'}} {ι : Type t} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (γ : OneCocycle G fun i ↦ Over.mk (f i))

/-- **Twisting by a cocycle.** The functor sending a representation `V` of `G` to the descent datum
along `f` whose objects are the pullbacks of `V`, glued over `q : Y ⟶ S` with maps `f₁ : Y ⟶ X i₁`
and `f₂ : Y ⟶ X i₂` by the action of the value of `γ` on `(f₂, f₁)`. -/
-- Its object function is exposed so that the statements of `twist_obj_hom` and `twist_map_hom` can
-- treat morphisms of `(γ.twist.obj V).obj i` as morphisms of the pullback of `V.obj` along `f i`.
@[expose]
def twist : F.Representation G ⥤ F.DescentData f where
  obj V :=
    { obj i := (F.map (f i).op.toLoc).toFunctor.obj V.obj
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) V.obj).inv ≫
          (V.action q (γ.ev i₂ i₁ (Over.homMk f₂ hf₂) (Over.homMk f₁ hf₁))).hom ≫
          (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) V.obj).hom
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        subst hgf₁ hgf₂
        rw [pullHom_comp _ _ g _ q' _ rfl hq, pullHom_comp _ _ g _ q' _ hq hq]
        simp only [compIso_inv, compIso_hom, V.pullHom_action_hom g q q' hq, γ.ev_precomp,
          ← Over.homMk_comp, pullHom_mapComp'_inv _ _ _ _ hf₁, pullHom_mapComp'_hom _ _ _ _ hf₂]
      hom_self Y q i g hg := by simp
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := by
        rw [← γ.ev_trans i₃ i₂ i₁ _ (Over.homMk f₂ hf₂) _, Representation.action_mul]
        simp }
  map φ :=
    { hom i := (F.map (f i).op.toLoc).toFunctor.map φ.hom
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        simp only [Category.assoc]
        rw [← compIso_hom_naturality, compIso_inv_naturality_assoc, φ.comm_assoc] }

-- The proof is a bare `rfl` so that `simp` also rewrites the objects in the types of morphisms.
@[simp]
lemma twist_obj_obj (V : F.Representation G) (i : ι) :
    (γ.twist.obj V).obj i = (F.map (f i).op.toLoc).toFunctor.obj V.obj := rfl

/-- The gluing morphisms of the twist, up to the identifications of `f₁^* (f i₁)^* V` and
`f₂^* (f i₂)^* V` with `q^* V`, are given by the action of the cocycle. -/
lemma twist_obj_hom (V : F.Representation G) ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄
    (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q) :
    (γ.twist.obj V).hom q f₁ f₂ hf₁ hf₂ =
      (F.compIso (f i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) V.obj).inv ≫
        (V.action q (γ.ev i₂ i₁ (Over.homMk f₂ hf₂) (Over.homMk f₁ hf₁))).hom ≫
        (F.compIso (f i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) V.obj).hom := (rfl)

@[simp]
lemma twist_map_hom {V W : F.Representation G} (φ : V ⟶ W) (i : ι) :
    (γ.twist.map φ).hom i = (F.map (f i).op.toLoc).toFunctor.map φ.hom := (rfl)

section Associated

variable [(F.toDescentData f).IsEquivalence]

/-- **The associated object.** The functor sending a representation `V` of `G` to the object over
`S` obtained by descending the twist of `V` by the cocycle `γ`, for a family `f` along which descent
is effective. For a covering family and a stack, effectiveness is
`CategoryTheory.Pseudofunctor.isEquivalence_toDescentData`. -/
def associated : F.Representation G ⥤ F.obj (.mk (op S)) :=
  γ.twist ⋙ (F.toDescentData f).inv

/-- The canonical descent datum of the associated object is the twist by the cocycle. -/
def associatedCompToDescentDataIso : γ.associated ⋙ F.toDescentData f ≅ γ.twist :=
  -- The counit at `γ.twist` has this source and target by definition.
  (F.toDescentData f).asEquivalence.congrRight.counitIso.app γ.twist

/-- The pullback of the associated object to a member of the family is the pullback of the
underlying object of the representation, naturally in the representation. -/
def associatedCompMapIso (i : ι) :
    γ.associated ⋙ (F.map (f i).op.toLoc).toFunctor ≅
      Representation.forget F G ⋙ (F.map (f i).op.toLoc).toFunctor :=
  -- The components have the stated source and target by definition of `toDescentData`, `twist` and
  -- `forget`.
  NatIso.ofComponents (fun V ↦ DescentData.isoApp (γ.associatedCompToDescentDataIso.app V) i)
    fun φ ↦ by
      have h := congr(($(γ.associatedCompToDescentDataIso.hom.naturality φ)).hom i)
      simp only [Functor.comp_map, DescentData.comp_hom, toDescentData_map_hom, twist_obj_obj,
        twist_map_hom] at h
      simp only [DescentData.isoApp_hom, Iso.app_hom, Functor.comp_map, Representation.forget_map]
      -- Only the types of the two equations differ. They name the pullbacks through `toDescentData`
      -- in `h` and through `forget` in the goal, which agree by definition.
      exact h

/-- The identifications `associatedCompMapIso` are the components of the isomorphism between the
canonical descent datum of the associated object and the twist. -/
lemma associatedCompMapIso_hom_app (V : F.Representation G) (i : ι) :
    (γ.associatedCompMapIso i).hom.app V = (γ.associatedCompToDescentDataIso.hom.app V).hom i := by
  rw [associatedCompMapIso]
  -- The two sides name their objects through `forget` and `twist`, which agree by definition.
  exact (NatIso.ofComponents_hom_app _ _ _).trans (by rw [DescentData.isoApp_hom, Iso.app_hom])

/-- Morphisms to the associated object agree if they agree after pullback to every member of the
family and the identification `associatedCompMapIso`. -/
lemma associated_hom_ext {V : F.Representation G} {E : F.obj (.mk (op S))}
    {φ ψ : E ⟶ γ.associated.obj V}
    (h : ∀ i, (F.map (f i).op.toLoc).toFunctor.map φ ≫ (γ.associatedCompMapIso i).hom.app V =
      (F.map (f i).op.toLoc).toFunctor.map ψ ≫ (γ.associatedCompMapIso i).hom.app V) : φ = ψ :=
  ((F.faithful_toDescentData_iff f).1 inferInstance).map_injective fun i ↦ (cancel_mono _).mp (h i)

/-- Over `q : Y ⟶ S` with maps to `X i₁` and `X i₂`, the two identifications of the pullback of the
associated object with that of `V` differ by the action of the cocycle. -/
@[reassoc (attr := simp)]
lemma pullHom_associatedCompMapIso_hom_app_comp_action_hom (V : F.Representation G) ⦃Y : C⦄
    (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ f i₁ = q)
    (hf₂ : f₂ ≫ f i₂ = q) :
    pullHom (M₂ := V.obj) ((γ.associatedCompMapIso i₁).hom.app V) f₁ q q hf₁ hf₁ ≫
        (V.action q (γ.ev i₂ i₁ (Over.homMk f₂ hf₂) (Over.homMk f₁ hf₁))).hom =
      pullHom (M₂ := V.obj) ((γ.associatedCompMapIso i₂).hom.app V) f₂ q q hf₂ hf₂ := by
  rw [associatedCompMapIso_hom_app, associatedCompMapIso_hom_app]
  have h := (γ.associatedCompToDescentDataIso.hom.app V).comm q f₁ f₂ hf₁ hf₂
  rw [twist_obj_hom] at h
  -- The objects of both descent data over `X i` are the pullbacks along `f i` by definition.
  exact (DescentData.map_comp_conj_compIso_eq_iff q f₁ f₂ hf₁ hf₂ _ _ _).mp h

end Associated

section Recognition

variable (V : F.Representation G) {E : F.obj (.mk (op S))}
  (e : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj E ≅ (F.map (f i).op.toLoc).toFunctor.obj V.obj)
  (he : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : ι⦄ (f₁ : Y ⟶ X i₁) (f₂ : Y ⟶ X i₂)
    (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
    pullHom (e i₁).hom f₁ q q hf₁ hf₁ ≫
        (V.action q (γ.ev i₂ i₁ (Over.homMk f₂ hf₂) (Over.homMk f₁ hf₁))).hom =
      pullHom (e i₂).hom f₂ q q hf₂ hf₂)

/-- Identifications of the pullbacks of an object `E` over `S` with those of a representation `V`
which differ by the action of the cocycle identify the canonical descent datum of `E` with the twist
of `V`. -/
def toDescentDataIsoTwist : (F.toDescentData f).obj E ≅ γ.twist.obj V :=
  DescentData.isoMk (D₂ := γ.twist.obj V) e fun _ q _ _ f₁ f₂ hf₁ hf₂ ↦ by
    rw [twist_obj_hom]
    -- The objects of both descent data over `X i` are the pullbacks along `f i` by definition.
    exact (DescentData.map_comp_conj_compIso_eq_iff q f₁ f₂ hf₁ hf₂ _ _ _).mpr
      (he q f₁ f₂ hf₁ hf₂)

@[simp]
lemma toDescentDataIsoTwist_hom_hom (i : ι) :
    (γ.toDescentDataIsoTwist V e he).hom.hom i = (e i).hom := (rfl)

@[simp]
lemma toDescentDataIsoTwist_inv_hom (i : ι) :
    (γ.toDescentDataIsoTwist V e he).inv.hom i = (e i).inv := (rfl)

/-- **Recognition of the associated object.** An object `E` over `S` whose pullbacks to the members
of the family are identified with those of a representation `V`, so that the identifications differ
by the action of the cocycle, is isomorphic to the associated object. -/
def isoAssociated [(F.toDescentData f).IsEquivalence] : E ≅ γ.associated.obj V :=
  (F.toDescentData f).preimageIso
    (γ.toDescentDataIsoTwist V e he ≪≫ (γ.associatedCompToDescentDataIso.app V).symm)

/-- The isomorphism `isoAssociated` induces the given identifications of the pullbacks. -/
@[reassoc (attr := simp)]
lemma map_isoAssociated_hom_comp [(F.toDescentData f).IsEquivalence] (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map (γ.isoAssociated V e he).hom ≫
      (γ.associatedCompMapIso i).hom.app V = (e i).hom := by
  have h : (F.toDescentData f).map (γ.isoAssociated V e he).hom ≫
      γ.associatedCompToDescentDataIso.hom.app V = (γ.toDescentDataIsoTwist V e he).hom := by
    simp [isoAssociated]
  have hi := congr(($h).hom i)
  rw [DescentData.comp_hom, toDescentData_map_hom, toDescentDataIsoTwist_hom_hom] at hi
  rw [associatedCompMapIso_hom_app]
  -- As in `associatedCompMapIso`, only the names of the objects in the types differ.
  exact hi

/-- `isoAssociated` is the only isomorphism inducing the given identifications of the pullbacks. -/
lemma eq_isoAssociated [(F.toDescentData f).IsEquivalence] {e' : E ≅ γ.associated.obj V}
    (h : ∀ i, (F.map (f i).op.toLoc).toFunctor.map e'.hom ≫ (γ.associatedCompMapIso i).hom.app V =
      (e i).hom) : e' = γ.isoAssociated V e he :=
  Iso.ext (γ.associated_hom_ext fun i ↦ by rw [h, map_isoAssociated_hom_comp])

end Recognition

end CategoryTheory.PresheafOfGroups.OneCocycle
