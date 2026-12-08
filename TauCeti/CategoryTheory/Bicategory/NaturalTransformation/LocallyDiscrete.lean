/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# Pulling back pseudofunctors along naturally isomorphic functors

Let `F : LocallyDiscrete Λ ⥤ᵖ B` be a pseudofunctor, for instance a family of categories indexed
by a groupoid `Λ`. A functor `f : Γ ⥤ Λ` pulls `F` back to `f.toPseudofunctor.comp F`. This file
shows that the pullback depends on `f` in a two-functorial way: a natural transformation
`α : f ⟶ g` induces a strong transformation

`F.mapNatTrans α : f.toPseudofunctor.comp F ⟶ g.toPseudofunctor.comp F`

with components `F (α x)`, whose naturality isomorphism at `φ : x ⟶ y` is the isomorphism
`F (f φ) ≫ F (α y) ≅ F (α x) ≫ F (g φ)` of the naturality square of `α`. The construction sends
identities and composites of natural transformations to the identity and composites of strong
transformations, up to the invertible modifications `F.mapNatTransId` and `F.mapNatTransComp`
given by the unit and composition comparisons of `F`. Consequently a natural isomorphism
`α : f ≅ g` induces an adjoint equivalence `F.mapNatIso α` between the two pullbacks in the
bicategory of pseudofunctors.

This is the input needed to invert the pullback along an equivalence of parameter groupoids
`e : Γ ≌ Λ`: the unit and counit isomorphisms of `e` give equivalences between the pullbacks
along `𝟭 Γ` and `e.functor ⋙ e.inverse`, and along `e.inverse ⋙ e.functor` and `𝟭 Λ`, as in the
descent of families of local categories from the groupoid of opers to the groupoid of local
systems.

## Main definitions

* `CategoryTheory.Pseudofunctor.mapNatTrans`: the strong transformation induced by a natural
  transformation of functors into the indexing category;
* `CategoryTheory.Pseudofunctor.mapNatTransId`, `CategoryTheory.Pseudofunctor.mapNatTransComp`:
  its compatibility with identities and composites;
* `CategoryTheory.Pseudofunctor.mapNatIso`: the equivalence of pullbacks induced by a natural
  isomorphism;
* `CategoryTheory.Pseudofunctor.pullbackIdHom`, `CategoryTheory.Pseudofunctor.pullbackIdInv`:
  the strong transformations, with identity components, between the pullback along `𝟭 Γ` and
  the original pseudofunctor;
* `CategoryTheory.Pseudofunctor.pullbackCompHom`, `CategoryTheory.Pseudofunctor.pullbackCompInv`:
  the strong transformations, with identity components, between the pullback along `f ⋙ g` and
  the pullback along `g` and then along `f`;
* `CategoryTheory.Pseudofunctor.restrictFiberPullback`: the strong transformation, with identity
  components, comparing the strict fiber restriction of a pullback along `ψ × 𝟭` with the strict
  fiber restriction at `ψ l`.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055), for pseudofunctors, strong
  transformations and modifications.
* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007): the families of local categories over
  the groupoid of local Langlands parameters, and their descent to local systems.
-/

public section

universe w₃ v₃ u₃ v₂ u₂ v₁ u₁

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

variable {Γ : Type u₁} [Category.{v₁} Γ] {Λ : Type u₂} [Category.{v₂} Λ]
  {B : Type u₃} [Bicategory.{w₃, v₃} B] (F : LocallyDiscrete Λ ⥤ᵖ B)

/-- The strong transformation `f.toPseudofunctor.comp F ⟶ g.toPseudofunctor.comp F` induced by a
natural transformation `α : f ⟶ g`. Its component at `x` is `F (α x)`, and its naturality
isomorphism at `φ : x ⟶ y` is the isomorphism `F (f φ) ≫ F (α y) ≅ F (α x) ≫ F (g φ)` of the
naturality square of `α`. -/
-- The body is exposed so that the naturality isomorphisms can be stated in terms of the
-- components, as in `mapNatTrans_naturality`.
@[expose] def mapNatTrans {f g : Γ ⥤ Λ} (α : f ⟶ g) :
    f.toPseudofunctor.comp F ⟶ g.toPseudofunctor.comp F where
  app x := F.map (α.app x.as).toLoc
  naturality φ := F.isoMapOfCommSq (CommSq.mk (α.naturality φ.as)).toLoc
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The objects in the goal are values of `Functor.toPseudofunctor`, which the `simp` lemmas
    -- about whiskering do not match at reducible transparency. The statement is proved for
    -- arbitrary objects and then unified with the goal.
    have key {X Y Y' Z : B} (u : X ⟶ Y) (v : Y ⟶ Z) (u' : X ⟶ Y') (v' : Y' ⟶ Z)
        (θ : u ≫ v ≅ u' ≫ v') : 𝟙 u ▷ v ≫ θ.hom = θ.hom ≫ u' ◁ 𝟙 v' := by
      simp
    exact key _ _ _ _ _
  naturality_id x := by
    rw [comp_mapId_eq_mapId', comp_mapId_eq_mapId']
    exact F.isoMapOfCommSq_hom_whiskerLeft_mapId' _ _ _
  naturality_comp φ ψ := by
    rw [comp_mapComp_eq_mapComp', comp_mapComp_eq_mapComp']
    exact F.isoMapOfCommSq_hom_whiskerLeft_mapComp' _ _ _ _ _

@[simp]
lemma mapNatTrans_app {f g : Γ ⥤ Λ} (α : f ⟶ g) (x : LocallyDiscrete Γ) :
    (F.mapNatTrans α).app x = F.map (α.app x.as).toLoc :=
  (rfl)

@[simp]
lemma mapNatTrans_naturality {f g : Γ ⥤ Λ} (α : f ⟶ g) {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (F.mapNatTrans α).naturality φ = F.isoMapOfCommSq (CommSq.mk (α.naturality φ.as)).toLoc :=
  (rfl)

/-- The strong transformation induced by the identity natural transformation of `f` is
isomorphic to the identity strong transformation, by the unit comparisons of `F`. -/
def mapNatTransId (f : Γ ⥤ Λ) : F.mapNatTrans (𝟙 f) ≅ 𝟙 (f.toPseudofunctor.comp F) :=
  isoMk (fun x ↦ F.mapId' ((𝟙 f : f ⟶ f).app x.as).toLoc (by simp))
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapId'
      (CommSq.mk ((𝟙 f : f ⟶ f).naturality φ.as)).toLoc _ _).symm)

@[simp]
lemma mapNatTransId_hom_as_app (f : Γ ⥤ Λ) (x : LocallyDiscrete Γ) :
    (F.mapNatTransId f).hom.as.app x =
      (F.mapId' ((𝟙 f : f ⟶ f).app x.as).toLoc (by simp)).hom :=
  (rfl)

@[simp]
lemma mapNatTransId_inv_as_app (f : Γ ⥤ Λ) (x : LocallyDiscrete Γ) :
    (F.mapNatTransId f).inv.as.app x =
      (F.mapId' ((𝟙 f : f ⟶ f).app x.as).toLoc (by simp)).inv :=
  (rfl)

/-- The strong transformation induced by a composite `α ≫ β` of natural transformations is
isomorphic to the composite of the strong transformations induced by `α` and `β`, by the
composition comparisons of `F`. -/
def mapNatTransComp {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h) :
    F.mapNatTrans (α ≫ β) ≅ F.mapNatTrans α ≫ F.mapNatTrans β :=
  isoMk (fun x ↦ F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc ((α ≫ β).app x.as).toLoc
      (by simp [← Quiver.Hom.comp_toLoc]))
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapComp' (CommSq.mk (α.naturality φ.as)).toLoc
      (CommSq.mk (β.naturality φ.as)).toLoc (CommSq.mk ((α ≫ β).naturality φ.as)).toLoc
      _ _).symm)

@[simp]
lemma mapNatTransComp_hom_as_app {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h)
    (x : LocallyDiscrete Γ) :
    (F.mapNatTransComp α β).hom.as.app x =
      (F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc ((α ≫ β).app x.as).toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).hom :=
  (rfl)

@[simp]
lemma mapNatTransComp_inv_as_app {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h)
    (x : LocallyDiscrete Γ) :
    (F.mapNatTransComp α β).inv.as.app x =
      (F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc ((α ≫ β).app x.as).toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).inv :=
  (rfl)

/-- A natural isomorphism `α : f ≅ g` induces an adjoint equivalence between the pullbacks
`f.toPseudofunctor.comp F` and `g.toPseudofunctor.comp F` in the bicategory of pseudofunctors,
with `1`-morphisms the strong transformations induced by `α.hom` and `α.inv`. -/
def mapNatIso {f g : Γ ⥤ Λ} (α : f ≅ g) :
    Bicategory.Equivalence (f.toPseudofunctor.comp F) (g.toPseudofunctor.comp F) :=
  Equivalence.mkOfAdjointifyCounit
    ((F.mapNatTransId f).symm ≪≫ eqToIso (congrArg F.mapNatTrans α.hom_inv_id.symm) ≪≫
      F.mapNatTransComp α.hom α.inv)
    ((F.mapNatTransComp α.inv α.hom).symm ≪≫ eqToIso (congrArg F.mapNatTrans α.inv_hom_id) ≪≫
      F.mapNatTransId g)

@[simp]
lemma mapNatIso_hom {f g : Γ ⥤ Λ} (α : f ≅ g) : (F.mapNatIso α).hom = F.mapNatTrans α.hom := by
  rw [mapNatIso, Equivalence.mkOfAdjointifyCounit]

@[simp]
lemma mapNatIso_inv {f g : Γ ⥤ Λ} (α : f ≅ g) : (F.mapNatIso α).inv = F.mapNatTrans α.inv := by
  rw [mapNatIso, Equivalence.mkOfAdjointifyCounit]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

universe v₄ u₄

variable {B : Type u₃} [Bicategory.{w₃, v₃} B] {Γ : Type u₁} [Category.{v₁} Γ]
  {Λ : Type u₂} [Category.{v₂} Λ] {Λ' : Type u₄} [Category.{v₄} Λ']

/-! ### Pulling back along identity and composite functors -/

/-- The strong transformation `(𝟭 Γ).toPseudofunctor.comp F ⟶ F` with identity components and
naturality isomorphisms given by the unitors. -/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackIdHom (F : LocallyDiscrete Γ ⥤ᵖ B) : (𝟭 Γ).toPseudofunctor.comp F ⟶ F where
  app x := 𝟙 (F.obj x)
  naturality φ := ρ_ (F.map φ) ≪≫ (λ_ (F.map φ)).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- After identifying the unit and composition comparisons of the pullback with those of `F`,
  -- the conditions are those of the identity transformation of `F`.
  naturality_id x := by
    rw [toPseudofunctor_id_comp_mapId]
    exact (StrongTrans.id F).naturality_id x
  naturality_comp φ ψ := by
    rw [toPseudofunctor_id_comp_mapComp]
    exact (StrongTrans.id F).naturality_comp φ ψ

/-- The strong transformation `F ⟶ (𝟭 Γ).toPseudofunctor.comp F` with identity components and
naturality isomorphisms given by the unitors. -/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackIdInv (F : LocallyDiscrete Γ ⥤ᵖ B) : F ⟶ (𝟭 Γ).toPseudofunctor.comp F where
  app x := 𝟙 (F.obj x)
  naturality φ := ρ_ (F.map φ) ≪≫ (λ_ (F.map φ)).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- As in `pullbackIdHom`.
  naturality_id x := by
    rw [toPseudofunctor_id_comp_mapId]
    exact (StrongTrans.id F).naturality_id x
  naturality_comp φ ψ := by
    rw [toPseudofunctor_id_comp_mapComp]
    exact (StrongTrans.id F).naturality_comp φ ψ

/-- The strong transformation from the pullback along `f ⋙ g` to the pullback along `g` and then
along `f`, with identity components and naturality isomorphisms given by the unitors. -/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackCompHom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (f ⋙ g).toPseudofunctor.comp F ⟶ f.toPseudofunctor.comp (g.toPseudofunctor.comp F) where
  app x := 𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)
  naturality φ := ρ_ (F.map (g.map (f.map φ.as)).toLoc) ≪≫ (λ_ _).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- After identifying the unit and composition comparisons of the two pullbacks, the conditions
  -- are those of the identity transformation of the pullback along `f ⋙ g`.
  naturality_id x := by
    rw [← toPseudofunctor_comp_comp_mapId]
    exact (StrongTrans.id ((f ⋙ g).toPseudofunctor.comp F)).naturality_id x
  naturality_comp φ ψ := by
    rw [← toPseudofunctor_comp_comp_mapComp]
    exact (StrongTrans.id ((f ⋙ g).toPseudofunctor.comp F)).naturality_comp φ ψ

/-- The strong transformation from the pullback along `g` and then along `f` to the pullback
along `f ⋙ g`, with identity components and naturality isomorphisms given by the unitors. -/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackCompInv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    f.toPseudofunctor.comp (g.toPseudofunctor.comp F) ⟶ (f ⋙ g).toPseudofunctor.comp F where
  app x := 𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)
  naturality φ := ρ_ (F.map (g.map (f.map φ.as)).toLoc) ≪≫ (λ_ _).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- As in `pullbackCompHom`, with the roles of the two pullbacks exchanged.
  naturality_id x := by
    rw [toPseudofunctor_comp_comp_mapId]
    exact (StrongTrans.id (f.toPseudofunctor.comp (g.toPseudofunctor.comp F))).naturality_id x
  naturality_comp φ ψ := by
    rw [toPseudofunctor_comp_comp_mapComp]
    exact (StrongTrans.id
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F))).naturality_comp φ ψ

/-! ### Comparing strict fiber restrictions under pullback -/

private lemma restrictFiberPullback_naturality_id {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l (𝟙 a)) ≪≫ (λ_ _).symm).hom ≫
        𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) ◁ ((F.restrictFiber (ψ.obj l)).mapId a).hom =
      ((((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l).mapId a).hom ▷
          𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) ≫
        (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).hom ≫ (ρ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).inv := by
  have h {o : LocallyDiscrete (Γ × D)} {u₁ u₂ u₃ : o ⟶ o}
      (e : F.map u₁ = F.map u₂) (η₁ : u₂ ⟶ 𝟙 o) (η₂ : u₁ ⟶ u₃) (η₃ : u₃ ⟶ 𝟙 o) :
      (ρ_ (F.map u₁) ≪≫ eqToIso e ≪≫ (λ_ (F.map u₂)).symm).hom ≫
          𝟙 (F.obj o) ◁ (F.map₂ η₁ ≫ (F.mapId o).hom) =
        (F.map₂ η₂ ≫ F.map₂ η₃ ≫ (F.mapId o).hom) ▷ 𝟙 (F.obj o) ≫
          (λ_ (𝟙 (F.obj o))).hom ≫ (ρ_ (𝟙 (F.obj o))).inv := by
    obtain rfl := obj_ext_of_isDiscrete η₂
    obtain rfl := obj_ext_of_isDiscrete η₃
    obtain rfl := obj_ext_of_isDiscrete η₁
    obtain rfl := Subsingleton.elim η₂ (𝟙 _)
    obtain rfl := Subsingleton.elim η₃ η₁
    simp
  exact h _ _ _ _

private lemma restrictFiberPullback_naturality_comp {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ)
    {a b c : LocallyDiscrete D} (f : a ⟶ b) (g : b ⟶ c) :
    (ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l (f ≫ g)) ≪≫ (λ_ _).symm).hom ≫
        𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) ◁ ((F.restrictFiber (ψ.obj l)).mapComp f g).hom =
      ((((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l).mapComp f g).hom ▷
          𝟙 (F.obj ⟨(ψ.obj l, c.as)⟩) ≫
        (α_ _ _ _).hom ≫
          (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l).map f ◁
            (ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l g) ≪≫ (λ_ _).symm).hom ≫
          (α_ _ _ _).inv ≫
            (ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l f) ≪≫ (λ_ _).symm).hom ▷
              (F.restrictFiber (ψ.obj l)).map g ≫
            (α_ _ _ _).hom := by
  have hmap {x y : LocallyDiscrete D} (k : x ⟶ y) :
      (ψ.prod (𝟭 D)).toPseudofunctor.map ((Prod.sectR l D).toPseudofunctor.map k) =
        (Prod.sectR (ψ.obj l) D).toPseudofunctor.map k := by
    obtain ⟨k⟩ := k
    exact congrArg Quiver.Hom.toLoc (Prod.hom_ext (ψ.map_id l) rfl)
  have h {o₁ o₂ o₃ : LocallyDiscrete (Γ × D)} {u₁ u₂ u₃ : o₁ ⟶ o₃}
      {f₁ f₂ : o₁ ⟶ o₂} {g₁ g₂ : o₂ ⟶ o₃}
      (e₁ : F.map u₁ = F.map u₂) (e₂ : F.map f₁ = F.map f₂) (e₃ : F.map g₁ = F.map g₂)
      (η₁ : u₂ ⟶ f₂ ≫ g₂) (η₂ : u₁ ⟶ u₃) (η₃ : u₃ ⟶ f₁ ≫ g₁)
      (hf : f₁ = f₂) (hg : g₁ = g₂) :
      (ρ_ (F.map u₁) ≪≫ eqToIso e₁ ≪≫ (λ_ (F.map u₂)).symm).hom ≫
          𝟙 (F.obj o₁) ◁ (F.map₂ η₁ ≫ (F.mapComp f₂ g₂).hom) =
        (F.map₂ η₂ ≫ F.map₂ η₃ ≫ (F.mapComp f₁ g₁).hom) ▷ 𝟙 (F.obj o₃) ≫
          (α_ _ _ _).hom ≫
            F.map f₁ ◁ (ρ_ (F.map g₁) ≪≫ eqToIso e₃ ≪≫ (λ_ (F.map g₂)).symm).hom ≫
              (α_ _ _ _).inv ≫
                (ρ_ (F.map f₁) ≪≫ eqToIso e₂ ≪≫ (λ_ (F.map f₂)).symm).hom ▷ F.map g₂ ≫
                  (α_ _ _ _).hom := by
    subst hf hg
    obtain rfl := obj_ext_of_isDiscrete η₂
    obtain rfl := obj_ext_of_isDiscrete η₃
    obtain rfl := obj_ext_of_isDiscrete η₁
    obtain rfl := Subsingleton.elim η₂ (𝟙 _)
    obtain rfl := Subsingleton.elim η₃ η₁
    simp
  exact h _ _ _ _ _ _ (hmap f) (hmap g)

/-- The comparison of the restriction to the strict fiber at `l` of the composite of `F` with
`ψ × 𝟭 : Λ × D ⥤ Γ × D` with the restriction of `F` to the strict fiber at `ψ l`. The two
restrictions have the same value `F (ψ l, d)` on objects, and their values
`F (ψ.map (𝟙 l) ×ₘ f).toLoc` and `F (𝟙 (ψ l) ×ₘ f).toLoc` on arrows are equal by `ψ.map_id`. The
components are identities, and the naturality isomorphisms are induced by these equalities and the
unitors. -/
-- The body is exposed so that the component of a composite with this transformation is
-- definitionally the component of the other factor, as used by `EquivariantGroupoidLift.pullback`.
@[expose] def restrictFiberPullback {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    StrongTrans (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l)
      (F.restrictFiber (ψ.obj l)) where
  app a := 𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩)
  naturality f := ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l f) ≪≫ (λ_ _).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    have key {X Y : B} {u v : X ⟶ Y} (h : u = v) :
        𝟙 u ▷ 𝟙 Y ≫ (ρ_ u ≪≫ eqToIso h ≪≫ (λ_ v).symm).hom =
          (ρ_ u ≪≫ eqToIso h ≪≫ (λ_ v).symm).hom ≫ 𝟙 X ◁ 𝟙 v := by
      subst h; simp
    exact key _
  naturality_id a := by exact restrictFiberPullback_naturality_id F ψ l a
  naturality_comp f g := by exact restrictFiberPullback_naturality_comp F ψ l f g

/-- The components of `restrictFiberPullback` are identities. -/
@[simp]
lemma restrictFiberPullback_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullback F ψ l).app a = 𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) :=
  rfl

/-- The naturality isomorphisms of `restrictFiberPullback` are induced by
`restrictFiber_comp_prod_map` and the unitors. -/
@[simp]
lemma restrictFiberPullback_naturality {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ)
    {a b : LocallyDiscrete D} (f : a ⟶ b) :
    (restrictFiberPullback F ψ l).naturality f =
      ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l f) ≪≫ (λ_ _).symm :=
  rfl

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Functor

open Bicategory
open scoped Pseudofunctor.StrongTrans

/-- Promote a natural transformation into a strict bicategory using `Pseudofunctor.mapNatTrans`
for the promoted identity functor. -/
def toPseudofunctorNatTrans {D B : Type*} [Category* D] [Bicategory B] [Strict B] {F K : D ⥤ B}
    (e : F ⟶ K) : F.toPseudofunctor' ⟶ K.toPseudofunctor' :=
  cast (congrArg₂ Pseudofunctor.StrongTrans
    (F.toPseudofunctor_comp_id_eq_toPseudofunctor')
    (K.toPseudofunctor_comp_id_eq_toPseudofunctor')) ((𝟭 B).toPseudofunctor'.mapNatTrans e)

/-- A promoted natural transformation has the original components. -/
@[simp]
theorem toPseudofunctorNatTrans_app {D B : Type*} [Category* D] [Bicategory B] [Strict B]
    {F K : D ⥤ B} (e : F ⟶ K) (x : LocallyDiscrete D) :
    (toPseudofunctorNatTrans e).app x = e.app x.as := by
  have aux {P P' Q Q' : LocallyDiscrete D ⥤ᵖ B} (hP : P = P') (hQ : Q = Q')
      (η : P ⟶ Q) : HEq ((cast (congrArg₂ Pseudofunctor.StrongTrans hP hQ) η).app x) (η.app x) := by
    subst P' Q'
    rfl
  exact eq_of_heq (aux (F.toPseudofunctor_comp_id_eq_toPseudofunctor')
    (K.toPseudofunctor_comp_id_eq_toPseudofunctor') _)

/-- The naturality isomorphism of a promoted transformation comes from the original naturality
equality. The heterogeneous equality accounts for the component types of the two isomorphisms. -/
theorem toPseudofunctorNatTrans_naturality {D B : Type*} [Category* D] [Bicategory B] [Strict B]
    {F K : D ⥤ B} (e : F ⟶ K) {x y : LocallyDiscrete D} (f : x ⟶ y) :
    HEq ((toPseudofunctorNatTrans e).naturality f) (eqToIso (e.naturality f.as)) := by
  have aux {P P' Q Q' : LocallyDiscrete D ⥤ᵖ B} (hP : P = P') (hQ : Q = Q')
      (η : P ⟶ Q) :
      HEq ((cast (congrArg₂ Pseudofunctor.StrongTrans hP hQ) η).naturality f) (η.naturality f) := by
    subst P' Q'
    rfl
  refine (aux (F.toPseudofunctor_comp_id_eq_toPseudofunctor')
    (K.toPseudofunctor_comp_id_eq_toPseudofunctor') _).trans (heq_of_eq ?_)
  rw [Pseudofunctor.mapNatTrans_naturality]
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ _ rfl]
  -- The comparisons for the promoted identity are all induced by equalities.
  simp only [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
    Functor.toPseudofunctor'_mapComp]
  repeat erw [eqToIso_trans]
  all_goals rfl

end CategoryTheory.Functor
