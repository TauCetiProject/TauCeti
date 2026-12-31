/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.Products.Basic

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Adjunction
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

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
  its compatibility with identities and composites, and
  `CategoryTheory.Pseudofunctor.mapNatTransId'`, `CategoryTheory.Pseudofunctor.mapNatTransComp'`
  for an identity or a composite known up to equality;
* `CategoryTheory.Pseudofunctor.mapNatTransIsoOfCommSq`: its compatibility with commutative squares
  of natural transformations;
* `CategoryTheory.Pseudofunctor.map_app_map_comp_eq_mapNatTrans_naturality_comp`: its compatibility
  with a family of objects in the fibres of `F` and morphisms from their pullbacks to each other;
* `CategoryTheory.Pseudofunctor.IsMapCompCompatible`,
  `CategoryTheory.Pseudofunctor.IsMapCompatible`: isomorphisms between the pullbacks of a family of
  objects are compatible with composition, respectively with a morphism of pseudofunctors. The first
  implies the second for `F.mapNatTrans`
  (`CategoryTheory.Pseudofunctor.IsMapCompCompatible.isMapCompatible_mapNatTrans`);
* `CategoryTheory.Pseudofunctor.mapNatIso`: the equivalence of pullbacks induced by a natural
  isomorphism;
* `CategoryTheory.Pseudofunctor.pullbackIdHom`, `CategoryTheory.Pseudofunctor.pullbackIdInv`,
  `CategoryTheory.Pseudofunctor.pullbackIdEquiv`: the strong transformations, with identity
  components, and adjoint equivalence between the pullback along `𝟭 Γ` and the original
  pseudofunctor;
* `CategoryTheory.Pseudofunctor.pullbackCompHom`, `CategoryTheory.Pseudofunctor.pullbackCompInv`,
  `CategoryTheory.Pseudofunctor.pullbackCompEquiv`: the strong transformations, with identity
  components, and adjoint equivalence between the pullback along `f ⋙ g` and the pullback along
  `g` and then along `f`;
* `CategoryTheory.Pseudofunctor.pullbackCompOfEqHom`,
  `CategoryTheory.Pseudofunctor.pullbackCompOfEqInv`,
  `CategoryTheory.Pseudofunctor.pullbackCompOfEqEquiv`: the strong transformations and adjoint
  equivalence between the pullback along `h` and the iterated pullback along `g` then `f`, given
  `f ⋙ g = h`;
* `CategoryTheory.Pseudofunctor.restrictFiberPullback`,
  `CategoryTheory.Pseudofunctor.restrictFiberPullbackInv`,
  `CategoryTheory.Pseudofunctor.restrictFiberPullbackEquiv`: the strong transformations, with
  identity components, and adjoint equivalence comparing the strict fiber restriction of a
  pullback along `ψ × 𝟭` with the strict fiber restriction at `ψ l`;
* `CategoryTheory.Pseudofunctor.restrictFiberPullbackId`,
  `CategoryTheory.Pseudofunctor.restrictFiberPullbackComp`: the compatibility of this comparison
  with identity and composite functors `ψ`.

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

/-- The strong transformation induced by `α`, where `α = 𝟙 f`, is isomorphic to the identity
strong transformation, by the unit comparisons of `F`. -/
def mapNatTransId' {f : Γ ⥤ Λ} (α : f ⟶ f) (hα : α = 𝟙 f) :
    F.mapNatTrans α ≅ 𝟙 (f.toPseudofunctor.comp F) :=
  isoMk (fun x ↦ F.mapId' (α.app x.as).toLoc (by simp [hα]))
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapId'
      (CommSq.mk (α.naturality φ.as)).toLoc _ _).symm)

@[simp]
lemma mapNatTransId'_hom_as_app {f : Γ ⥤ Λ} (α : f ⟶ f) (hα : α = 𝟙 f)
    (x : LocallyDiscrete Γ) :
    (F.mapNatTransId' α hα).hom.as.app x =
      (F.mapId' (α.app x.as).toLoc (by simp [hα])).hom :=
  (rfl)

@[simp]
lemma mapNatTransId'_inv_as_app {f : Γ ⥤ Λ} (α : f ⟶ f) (hα : α = 𝟙 f)
    (x : LocallyDiscrete Γ) :
    (F.mapNatTransId' α hα).inv.as.app x =
      (F.mapId' (α.app x.as).toLoc (by simp [hα])).inv :=
  (rfl)

/-- The strong transformation induced by the identity natural transformation of `f` is
isomorphic to the identity strong transformation, by the unit comparisons of `F`. -/
def mapNatTransId (f : Γ ⥤ Λ) : F.mapNatTrans (𝟙 f) ≅ 𝟙 (f.toPseudofunctor.comp F) :=
  F.mapNatTransId' (𝟙 f) rfl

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

/-- The strong transformation induced by `γ`, where `α ≫ β = γ`, is isomorphic to the composite
of the strong transformations induced by `α` and `β`, by the composition comparisons of `F`. -/
def mapNatTransComp' {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h) (γ : f ⟶ h) (hγ : α ≫ β = γ) :
    F.mapNatTrans γ ≅ F.mapNatTrans α ≫ F.mapNatTrans β :=
  isoMk (fun x ↦ F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc (γ.app x.as).toLoc
      (by simp [← hγ, ← Quiver.Hom.comp_toLoc]))
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapComp' (CommSq.mk (α.naturality φ.as)).toLoc
      (CommSq.mk (β.naturality φ.as)).toLoc (CommSq.mk (γ.naturality φ.as)).toLoc _ _).symm)

@[simp]
lemma mapNatTransComp'_hom_as_app {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h) (γ : f ⟶ h)
    (hγ : α ≫ β = γ) (x : LocallyDiscrete Γ) :
    (F.mapNatTransComp' α β γ hγ).hom.as.app x =
      (F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc (γ.app x.as).toLoc
        (by simp [← hγ, ← Quiver.Hom.comp_toLoc])).hom :=
  (rfl)

@[simp]
lemma mapNatTransComp'_inv_as_app {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h) (γ : f ⟶ h)
    (hγ : α ≫ β = γ) (x : LocallyDiscrete Γ) :
    (F.mapNatTransComp' α β γ hγ).inv.as.app x =
      (F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc (γ.app x.as).toLoc
        (by simp [← hγ, ← Quiver.Hom.comp_toLoc])).inv :=
  (rfl)

/-- The strong transformation induced by a composite `α ≫ β` of natural transformations is
isomorphic to the composite of the strong transformations induced by `α` and `β`, by the
composition comparisons of `F`. -/
def mapNatTransComp {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h) :
    F.mapNatTrans (α ≫ β) ≅ F.mapNatTrans α ≫ F.mapNatTrans β :=
  F.mapNatTransComp' α β (α ≫ β) rfl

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

/-- For a commutative square `t ≫ r = l ≫ b` of natural transformations, the isomorphism between the
composites of the strong transformations induced by its sides, by the composition comparisons
of `F`. -/
def mapNatTransIsoOfCommSq {f g g' h : Γ ⥤ Λ} {t : f ⟶ g} {l : f ⟶ g'} {r : g ⟶ h} {b : g' ⟶ h}
    (sq : CommSq t l r b) :
    F.mapNatTrans t ≫ F.mapNatTrans r ≅ F.mapNatTrans l ≫ F.mapNatTrans b :=
  (F.mapNatTransComp' t r (t ≫ r) rfl).symm ≪≫ F.mapNatTransComp' l b (t ≫ r) sq.w.symm

@[simp]
lemma mapNatTransIsoOfCommSq_hom_as_app {f g g' h : Γ ⥤ Λ} {t : f ⟶ g} {l : f ⟶ g'} {r : g ⟶ h}
    {b : g' ⟶ h} (sq : CommSq t l r b) (x : LocallyDiscrete Γ) :
    (F.mapNatTransIsoOfCommSq sq).hom.as.app x =
      (F.isoMapOfCommSq (CommSq.mk (congr_app sq.w x.as)).toLoc).hom :=
  -- The components of a composite of modifications are the composites of the components.
  congrArg Iso.hom (F.isoMapOfCommSq_eq (CommSq.mk (congr_app sq.w x.as)).toLoc
    ((t ≫ r).app x.as).toLoc rfl).symm

@[simp]
lemma mapNatTransIsoOfCommSq_inv_as_app {f g g' h : Γ ⥤ Λ} {t : f ⟶ g} {l : f ⟶ g'} {r : g ⟶ h}
    {b : g' ⟶ h} (sq : CommSq t l r b) (x : LocallyDiscrete Γ) :
    (F.mapNatTransIsoOfCommSq sq).inv.as.app x =
      (F.isoMapOfCommSq (CommSq.mk (congr_app sq.w x.as)).toLoc).inv :=
  -- As for `mapNatTransIsoOfCommSq_hom_as_app`.
  congrArg Iso.inv (F.isoMapOfCommSq_eq (CommSq.mk (congr_app sq.w x.as)).toLoc
    ((t ≫ r).app x.as).toLoc rfl).symm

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

/-- The adjoint equivalence between the pullback along `𝟭 Γ` and the original pseudofunctor, with
`1`-morphisms `pullbackIdHom` and `pullbackIdInv`. -/
-- The body is exposed so that `hom` and `inv` reduce to `pullbackIdHom` and `pullbackIdInv` in
-- downstream statements.
@[expose] def pullbackIdEquiv (F : LocallyDiscrete Γ ⥤ᵖ B) :
    Bicategory.Equivalence ((𝟭 Γ).toPseudofunctor.comp F) F where
  hom := pullbackIdHom F
  inv := pullbackIdInv F
  unit := isoMk (fun x ↦ (λ_ (𝟙 (F.obj x))).symm)
    (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv _)
  counit := isoMk (fun x ↦ λ_ (𝟙 (F.obj x)))
    (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor _)
  left_triangle := by
    apply Iso.ext
    apply (left_triangle_iff_components _ _).mpr
    -- The components of the unit and of the counit are unitors by definition.
    exact fun x ↦ leftZigzag_leftUnitor_id (F.obj x)

@[simp]
lemma pullbackIdEquiv_hom (F : LocallyDiscrete Γ ⥤ᵖ B) :
    (pullbackIdEquiv F).hom = pullbackIdHom F :=
  rfl

@[simp]
lemma pullbackIdEquiv_inv (F : LocallyDiscrete Γ ⥤ᵖ B) :
    (pullbackIdEquiv F).inv = pullbackIdInv F :=
  rfl

@[simp]
lemma pullbackIdEquiv_unit_hom_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackIdEquiv F).unit.hom.as.app x = (λ_ (𝟙 (F.obj x))).inv :=
  (rfl)

@[simp]
lemma pullbackIdEquiv_unit_inv_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackIdEquiv F).unit.inv.as.app x = (λ_ (𝟙 (F.obj x))).hom :=
  (rfl)

@[simp]
lemma pullbackIdEquiv_counit_hom_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackIdEquiv F).counit.hom.as.app x = (λ_ (𝟙 (F.obj x))).hom :=
  (rfl)

@[simp]
lemma pullbackIdEquiv_counit_inv_as_app (F : LocallyDiscrete Γ ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackIdEquiv F).counit.inv.as.app x = (λ_ (𝟙 (F.obj x))).inv :=
  (rfl)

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

section Cat

universe v₅ u₅

variable (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ Cat.{v₅, u₅})
  {G : LocallyDiscrete Γ ⥤ᵖ Cat.{v₅, u₅}}

/-- The naturality isomorphisms of `pullbackCompHom`, for pseudofunctors into `Cat`, have identity
components. -/
lemma pullbackCompHom_naturality_hom_app {x y : LocallyDiscrete Γ} (φ : x ⟶ y)
    (Y : F.obj ⟨g.obj (f.obj x.as)⟩) :
    ((pullbackCompHom f g F).naturality φ).hom.toNatTrans.app Y =
      𝟙 ((F.map (g.map (f.map φ.as)).toLoc).toFunctor.obj Y) :=
  -- The isomorphism is a composite of unitors, whose components in `Cat` are identities by
  -- definition.
  Category.id_comp (𝟙 _)

/-- Composing with `pullbackCompHom` does not change the naturality isomorphisms of a strong
transformation into `Cat`: the components of `pullbackCompHom`, and of its naturality isomorphisms,
are identities. -/
@[simp]
lemma pullbackCompHom_comp_naturality (θ : f.toPseudofunctor.comp (g.toPseudofunctor.comp F) ⟶ G)
    {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (pullbackCompHom f g F ≫ θ).naturality φ = θ.naturality φ := by
  ext Y
  refine (StrongTrans.comp_naturality_hom_app (pullbackCompHom f g F) θ φ Y).trans ?_
  -- The objects are written through the components `𝟙 _` of `pullbackCompHom`, so the lemmas are
  -- applied as terms.
  exact (congrArg (· ≫ _) ((congrArg (θ.app y).toFunctor.map
    (pullbackCompHom_naturality_hom_app f g F φ Y)).trans ((θ.app y).toFunctor.map_id _))).trans
      (Category.id_comp _)

/-- The naturality isomorphisms of `pullbackCompInv`, for pseudofunctors into `Cat`, have identity
components. -/
lemma pullbackCompInv_naturality_hom_app {x y : LocallyDiscrete Γ} (φ : x ⟶ y)
    (Y : F.obj ⟨g.obj (f.obj x.as)⟩) :
    ((pullbackCompInv f g F).naturality φ).hom.toNatTrans.app Y =
      𝟙 ((F.map (g.map (f.map φ.as)).toLoc).toFunctor.obj Y) :=
  -- The isomorphism is a composite of unitors, whose components in `Cat` are identities by
  -- definition.
  Category.id_comp (𝟙 _)

/-- Composing with `pullbackCompInv` does not change the naturality isomorphisms of a strong
transformation into `Cat`: the components of `pullbackCompInv`, and of its naturality isomorphisms,
are identities. -/
@[simp]
lemma pullbackCompInv_comp_naturality (θ : (f ⋙ g).toPseudofunctor.comp F ⟶ G)
    {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (pullbackCompInv f g F ≫ θ).naturality φ = θ.naturality φ := by
  ext Y
  refine (StrongTrans.comp_naturality_hom_app (pullbackCompInv f g F) θ φ Y).trans ?_
  -- The objects are written through the components `𝟙 _` of `pullbackCompInv`, so the lemmas are
  -- applied as terms.
  exact (congrArg (· ≫ _) ((congrArg (θ.app y).toFunctor.map
    (pullbackCompInv_naturality_hom_app f g F φ Y)).trans ((θ.app y).toFunctor.map_id _))).trans
      (Category.id_comp _)

end Cat

section CatNaturality

open Opposite

universe v₆ u₆

/-- Let `x U` be objects in the fibres of a pseudofunctor `F` to categories, and let `m a` be
morphisms from the pullback of `x U` along `a : U ⟶ V` to `x V` that are compatible with the
composition isomorphisms of `F`. Then the morphisms `m (α.app i)`, for a natural transformation `α`,
are compatible with the naturality isomorphisms of `F.mapNatTrans α`. -/
lemma map_app_map_comp_eq_mapNatTrans_naturality_comp
    {F : LocallyDiscrete Λ ⥤ᵖ Cat.{v₆, u₆}} {x : ∀ U : Λ, F.obj (.mk U)}
    {m : ∀ ⦃U V : Λ⦄ (a : U ⟶ V), (F.map a.toLoc).toFunctor.obj (x U) ⟶ x V}
    (hm : ∀ ⦃U V W : Λ⦄ (a : U ⟶ V) (b : V ⟶ W) (ab : U ⟶ W) (h : a ≫ b = ab),
      (F.mapComp' a.toLoc b.toLoc ab.toLoc
          (congrArg Quiver.Hom.toLoc h)).hom.toNatTrans.app (x U) ≫
        (F.map b.toLoc).toFunctor.map (m a) ≫ m b = m ab)
    {f g : Γ ⥤ Λ} (α : f ⟶ g) {i j : Γ} (φ : i ⟶ j) :
    (F.map (α.app j).toLoc).toFunctor.map (m (f.map φ)) ≫ m (α.app j) =
      ((F.mapNatTrans α).naturality φ.toLoc).hom.toNatTrans.app (x (f.obj i)) ≫
        (F.map (g.map φ).toLoc).toFunctor.map (m (α.app i)) ≫ m (g.map φ) := by
  have sq : CommSq (f.map φ).toLoc (α.app i).toLoc (α.app j).toLoc (g.map φ).toLoc :=
    (CommSq.mk (α.naturality φ)).toLoc
  have h := (hm (α.app i) (g.map φ) _ (α.naturality φ).symm).trans
    (hm (f.map φ) (α.app j) _ rfl).symm
  have key : (F.isoMapOfCommSq sq).hom.toNatTrans.app (x (f.obj i)) ≫
      (F.map (g.map φ).toLoc).toFunctor.map (m (α.app i)) ≫ m (g.map φ) =
        (F.map (α.app j).toLoc).toFunctor.map (m (f.map φ)) ≫ m (α.app j) := by
    rw [F.isoMapOfCommSq_eq sq _ (Quiver.Hom.comp_toLoc _ _).symm]
    simp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom₂.comp_app, Category.assoc]
    exact (congrArg (_ ≫ ·) h).trans (Cat.Hom.inv_hom_id_toNatTrans_app_assoc _ _ _)
  -- The naturality isomorphism of `F.mapNatTrans α` is the one that `F` attaches to the naturality
  -- square of `α`, by `mapNatTrans_naturality`.
  exact key.symm

variable {F F' : Pseudofunctor (LocallyDiscrete Λᵒᵖ) Cat.{v₆, u₆}}

/-- For objects `x U` in the fibres of a pseudofunctor `F` and isomorphisms `m a` from the pullback
of `x U` along `a : V ⟶ U` to `x V`: the condition that the isomorphisms `m a` are compatible with
the composition isomorphisms of `F`. -/
-- The bodies of this condition and of the next are exposed, so that they can be proved and applied
-- for given objects and morphisms.
@[expose]
def IsMapCompCompatible (F : Pseudofunctor (LocallyDiscrete Λᵒᵖ) Cat.{v₆, u₆})
    (x : ∀ U : Λ, F.obj (.mk (op U)))
    (m : ∀ {U V : Λ} (a : V ⟶ U), (F.map a.op.toLoc).toFunctor.obj (x U) ≅ x V) : Prop :=
  -- The condition `h` is the one that `mapComp'` takes. For specific `F`, the kernel is slow to
  -- apply the statement with `b ≫ a = ab` instead.
  ∀ ⦃U V W : Λ⦄ (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : a.op.toLoc ≫ b.op.toLoc = ab.op.toLoc),
    (F.mapComp' a.op.toLoc b.op.toLoc ab.op.toLoc h).hom.toNatTrans.app (x U) ≫
        (F.map b.op.toLoc).toFunctor.map (m a).hom ≫ (m b).hom = (m ab).hom

/-- For a morphism `θ : F ⟶ F'` of pseudofunctors, objects `x U` and `x' U` in their fibres and
isomorphisms `m a` and `m' a` from the pullbacks of these objects along `a : V ⟶ U` to those over
`V`: the condition that isomorphisms `c U` from the image of `x U` to `x' U` are compatible with
pullback. -/
@[expose]
def IsMapCompatible (θ : F ⟶ F') (x : ∀ U : Λ, F.obj (.mk (op U)))
    (x' : ∀ U : Λ, F'.obj (.mk (op U)))
    (m : ∀ {U V : Λ} (a : V ⟶ U), (F.map a.op.toLoc).toFunctor.obj (x U) ≅ x V)
    (m' : ∀ {U V : Λ} (a : V ⟶ U), (F'.map a.op.toLoc).toFunctor.obj (x' U) ≅ x' V)
    (c : ∀ U : Λ, (θ.app (.mk (op U))).toFunctor.obj (x U) ≅ x' U) : Prop :=
  ∀ ⦃U V : Λ⦄ (a : V ⟶ U),
    (θ.app (.mk (op V))).toFunctor.map (m a).hom ≫ (c V).hom =
      (θ.naturality a.op.toLoc).hom.toNatTrans.app (x U) ≫
        (F'.map a.op.toLoc).toFunctor.map (c U).hom ≫ (m' a).hom

/-- If isomorphisms `m a` from the pullbacks of the objects `x U` to `x V` are compatible with
composition, the isomorphisms `m (β.app T)`, for a natural transformation `β : K' ⟶ K`, are
compatible with pullback. This is `map_app_map_comp_eq_mapNatTrans_naturality_comp` for a
pseudofunctor on an opposite category. -/
lemma IsMapCompCompatible.isMapCompatible_mapNatTrans {x : ∀ U : Λ, F.obj (.mk (op U))}
    {m : ∀ {U V : Λ} (a : V ⟶ U), (F.map a.op.toLoc).toFunctor.obj (x U) ≅ x V}
    (hm : F.IsMapCompCompatible x m) {K K' : Γ ⥤ Λ} (β : K' ⟶ K) :
    IsMapCompatible (F.mapNatTrans (NatTrans.op β)) (fun T ↦ x (K.obj T)) (fun T ↦ x (K'.obj T))
      (fun g ↦ m (K.map g)) (fun g ↦ m (K'.map g)) (fun T ↦ m (β.app T)) :=
  fun _ _ g ↦ map_app_map_comp_eq_mapNatTrans_naturality_comp (F := F)
    (x := fun U ↦ x U.unop) (m := fun U V a ↦ (m (U := U.unop) (V := V.unop) a.unop).hom)
    (fun _ _ _ a b ab h ↦ hm a.unop b.unop ab.unop (congrArg Quiver.Hom.toLoc h))
    (f := K.op) (g := K'.op) (NatTrans.op β) g.op

end CatNaturality

/-- The adjoint equivalence between the pullback along `f ⋙ g` and the pullback along `g` and then
along `f`, with `1`-morphisms `pullbackCompHom` and `pullbackCompInv`. -/
-- The body is exposed so that `hom` and `inv` reduce to `pullbackCompHom` and `pullbackCompInv`
-- in downstream statements.
@[expose] def pullbackCompEquiv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    Bicategory.Equivalence ((f ⋙ g).toPseudofunctor.comp F)
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F)) where
  hom := pullbackCompHom f g F
  inv := pullbackCompInv f g F
  unit := isoMk (fun x ↦ (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).symm)
    (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv _)
  counit := isoMk (fun x ↦ λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)))
    (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor _)
  left_triangle := by
    apply Iso.ext
    apply (left_triangle_iff_components _ _).mpr
    -- The components of the unit and of the counit are unitors by definition.
    exact fun x ↦ leftZigzag_leftUnitor_id (F.obj ⟨g.obj (f.obj x.as)⟩)

@[simp]
lemma pullbackCompEquiv_hom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompEquiv f g F).hom = pullbackCompHom f g F :=
  rfl

@[simp]
lemma pullbackCompEquiv_inv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompEquiv f g F).inv = pullbackCompInv f g F :=
  rfl

@[simp]
lemma pullbackCompEquiv_unit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).unit.hom.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv :=
  (rfl)

@[simp]
lemma pullbackCompEquiv_unit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).unit.inv.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom :=
  (rfl)

@[simp]
lemma pullbackCompEquiv_counit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).counit.hom.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom :=
  (rfl)

@[simp]
lemma pullbackCompEquiv_counit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).counit.inv.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv :=
  (rfl)

/-- The strong transformation from the pullback along `h` to the pullback along `g` and then along
`f`, given `he : f ⋙ g = h`. Its components are `eqToHom` along `he.symm` (which reduces
definitionally to the identity when `h.obj` is definitionally `(f ⋙ g).obj`), and its naturality
and coherence are inherited from `pullbackCompHom`. -/
-- The body is exposed so that the components reduce to `eqToHom` (and to `𝟙 _` when `h.obj` is
-- definitionally `(f ⋙ g).obj`).
@[expose] def pullbackCompOfEqHom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    h.toPseudofunctor.comp F ⟶ f.toPseudofunctor.comp (g.toPseudofunctor.comp F) where
  app x := eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he.symm)
  naturality φ := by subst he; exact (pullbackCompHom f g F).naturality φ
  naturality_naturality η := by subst he; exact (pullbackCompHom f g F).naturality_naturality η
  naturality_id x := by subst he; exact (pullbackCompHom f g F).naturality_id x
  naturality_comp φ ψ := by subst he; exact (pullbackCompHom f g F).naturality_comp φ ψ

/-- The strong transformation from the pullback along `g` and then along `f` to the pullback along
`h`, given `he : f ⋙ g = h`. Its components are `eqToHom` along `he` (which reduces definitionally
to the identity when `h.obj` is definitionally `(f ⋙ g).obj`), and its naturality and coherence
are inherited from `pullbackCompInv`. -/
-- The body is exposed so that the components reduce to `eqToHom` (and to `𝟙 _` when `h.obj` is
-- definitionally `(f ⋙ g).obj`).
@[expose] def pullbackCompOfEqInv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    f.toPseudofunctor.comp (g.toPseudofunctor.comp F) ⟶ h.toPseudofunctor.comp F where
  app x := eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he)
  naturality φ := by subst he; exact (pullbackCompInv f g F).naturality φ
  naturality_naturality η := by subst he; exact (pullbackCompInv f g F).naturality_naturality η
  naturality_id x := by subst he; exact (pullbackCompInv f g F).naturality_id x
  naturality_comp φ ψ := by subst he; exact (pullbackCompInv f g F).naturality_comp φ ψ

@[simp]
lemma pullbackCompOfEqHom_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqHom f g h he F).app x =
      eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he.symm) :=
  rfl

@[simp]
lemma pullbackCompOfEqInv_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqInv f g h he F).app x =
      eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he) :=
  rfl

/-- The naturality isomorphism of `pullbackCompOfEqHom` is transported along `he` from that of
`pullbackCompHom`. -/
lemma pullbackCompOfEqHom_naturality (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (pullbackCompOfEqHom f g h he F).naturality φ =
      cast (by subst he; rfl) ((pullbackCompHom f g F).naturality φ) := by
  subst he
  rfl

/-- The naturality isomorphism of `pullbackCompOfEqInv` is transported along `he` from that of
`pullbackCompInv`. -/
lemma pullbackCompOfEqInv_naturality (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (pullbackCompOfEqInv f g h he F).naturality φ =
      cast (by subst he; rfl) ((pullbackCompInv f g F).naturality φ) := by
  subst he
  rfl

/-- The adjoint equivalence between the pullback along `h` and the pullback along `g` and then
along `f`, given `he : f ⋙ g = h`, with `1`-morphisms `pullbackCompOfEqHom` and
`pullbackCompOfEqInv`. -/
-- The body is exposed so that `hom` and `inv` reduce to `pullbackCompOfEqHom` and
-- `pullbackCompOfEqInv` in downstream statements.
@[expose] def pullbackCompOfEqEquiv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    Bicategory.Equivalence (h.toPseudofunctor.comp F)
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F)) where
  hom := pullbackCompOfEqHom f g h he F
  inv := pullbackCompOfEqInv f g h he F
  unit := by subst he; exact (pullbackCompEquiv f g F).unit
  counit := by subst he; exact (pullbackCompEquiv f g F).counit
  left_triangle := by subst he; exact (pullbackCompEquiv f g F).left_triangle

@[simp]
lemma pullbackCompOfEqEquiv_hom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompOfEqEquiv f g h he F).hom = pullbackCompOfEqHom f g h he F :=
  rfl

@[simp]
lemma pullbackCompOfEqEquiv_inv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompOfEqEquiv f g h he F).inv = pullbackCompOfEqInv f g h he F :=
  rfl

/-- The forward unit component is the corresponding unitor transported along `he`. -/
lemma pullbackCompOfEqEquiv_unit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).unit.hom.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv := by
  subst he
  rfl

/-- The inverse unit component is the corresponding unitor transported along `he`. -/
lemma pullbackCompOfEqEquiv_unit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).unit.inv.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom := by
  subst he
  rfl

/-- The forward counit component is the corresponding unitor transported along `he`. -/
lemma pullbackCompOfEqEquiv_counit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).counit.hom.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom := by
  subst he
  rfl

/-- The inverse counit component is the corresponding unitor transported along `he`. -/
lemma pullbackCompOfEqEquiv_counit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).counit.inv.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv := by
  subst he
  rfl

/-! ### Comparing strict fiber restrictions under pullback -/

/-- The comparison of the restriction to the strict fiber at `l` of the composite of `F` with
`ψ × 𝟭 : Λ × D ⥤ Γ × D` with the restriction of `F` to the strict fiber at `ψ l`. The two
restrictions have the same value `F (ψ l, d)` on objects, and their values
`F (ψ.map (𝟙 l) ×ₘ f).toLoc` and `F (𝟙 (ψ l) ×ₘ f).toLoc` on arrows are equal by `ψ.map_id`. The
components are definitionally identities, and the naturality isomorphisms are induced by these
equalities and the unitors. -/
-- The body is exposed so that the component reduces definitionally to
-- `𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩)`. In `Cat` (as used by `EquivariantGroupoidLift.pullback`),
-- precomposing with this identity component yields definitionally the other factor's component;
-- in an arbitrary bicategory, the composite component is identified with the other component by
-- a unitor.
@[expose] def restrictFiberPullback {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    StrongTrans (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l)
      (F.restrictFiber (ψ.obj l)) :=
  pullbackCompOfEqInv (Prod.sectR l D) (ψ.prod (𝟭 D)) (Prod.sectR (ψ.obj l) D)
    (Prod.sectR_comp_prod_id_eq ψ l) F

/-- The inverse comparison to `restrictFiberPullback`, from the strict fiber restriction of `F` at
`ψ l` to the strict fiber restriction at `l` of the pullback of `F` along `ψ × 𝟭`. -/
-- The body is exposed so that the component reduces definitionally to
-- `𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩)`, matching `restrictFiberPullback`.
@[expose] def restrictFiberPullbackInv {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    StrongTrans (F.restrictFiber (ψ.obj l))
      (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l) :=
  pullbackCompOfEqHom (Prod.sectR l D) (ψ.prod (𝟭 D)) (Prod.sectR (ψ.obj l) D)
    (Prod.sectR_comp_prod_id_eq ψ l) F

/-- The adjoint equivalence between the strict fiber restriction at `l` of the pullback of `F`
along `ψ × 𝟭` and the strict fiber restriction of `F` at `ψ l`, with forward arrow
`restrictFiberPullback` and reverse arrow `restrictFiberPullbackInv`. -/
-- The body is exposed so that `hom` and `inv` reduce definitionally to `restrictFiberPullback`
-- and `restrictFiberPullbackInv`.
@[expose] def restrictFiberPullbackEquiv {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    Bicategory.Equivalence (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l)
      (F.restrictFiber (ψ.obj l)) :=
  (pullbackCompOfEqEquiv (Prod.sectR l D) (ψ.prod (𝟭 D)) (Prod.sectR (ψ.obj l) D)
    (Prod.sectR_comp_prod_id_eq ψ l) F).symm

/-- The components of `restrictFiberPullback` are identities. -/
@[simp]
lemma restrictFiberPullback_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullback F ψ l).app a = 𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) :=
  rfl

/-- The components of `restrictFiberPullbackInv` are identities. -/
@[simp]
lemma restrictFiberPullbackInv_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackInv F ψ l).app a = 𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) :=
  rfl

/-- The naturality isomorphisms of `restrictFiberPullback` are induced by
`restrictFiber_comp_prod_map` and the unitors. -/
@[simp]
lemma restrictFiberPullback_naturality {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ)
    {a b : LocallyDiscrete D} (f : a ⟶ b) :
    (restrictFiberPullback F ψ l).naturality f =
      ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l f) ≪≫ (λ_ _).symm :=
  (pullbackCompOfEqInv_naturality (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F f).trans
      (cast_rightUnitor_trans_leftUnitor_symm rfl (restrictFiber_comp_prod_map F ψ l f))

/-- The naturality isomorphisms of `restrictFiberPullbackInv` are induced by
`(restrictFiber_comp_prod_map).symm` and the unitors. -/
@[simp]
lemma restrictFiberPullbackInv_naturality {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ)
    {a b : LocallyDiscrete D} (f : a ⟶ b) :
    (restrictFiberPullbackInv F ψ l).naturality f =
      ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l f).symm ≪≫ (λ_ _).symm :=
  (pullbackCompOfEqHom_naturality (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F f).trans
      (cast_rightUnitor_trans_leftUnitor_symm (restrictFiber_comp_prod_map F ψ l f) rfl)

@[simp]
lemma restrictFiberPullbackEquiv_hom {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    (restrictFiberPullbackEquiv F ψ l).hom = restrictFiberPullback F ψ l :=
  rfl

@[simp]
lemma restrictFiberPullbackEquiv_inv {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    (restrictFiberPullbackEquiv F ψ l).inv = restrictFiberPullbackInv F ψ l :=
  rfl

-- The two functors in `Prod.sectR_comp_prod_id_eq ψ l` agree definitionally on
-- objects. Both send `a.as` to `(ψ.obj l, a.as)`. Hence the comparison components
-- are identities, and the casts in the four unitor formulas have identical source
-- and target types. The equivalence here is reversed, interchanging unit and counit.
@[simp]
lemma restrictFiberPullbackEquiv_unit_hom_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).unit.hom.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).inv :=
  (pullbackCompOfEqEquiv_counit_inv_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

@[simp]
lemma restrictFiberPullbackEquiv_unit_inv_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).unit.inv.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).hom :=
  (pullbackCompOfEqEquiv_counit_hom_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

@[simp]
lemma restrictFiberPullbackEquiv_counit_hom_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).counit.hom.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).hom :=
  (pullbackCompOfEqEquiv_unit_inv_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

@[simp]
lemma restrictFiberPullbackEquiv_counit_inv_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).counit.inv.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).inv :=
  (pullbackCompOfEqEquiv_unit_hom_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

/-- The naturality square of `restrictFiberPullbackId`, for the value `T` of `F` on an arrow. The
equation `h` holds by reflexivity, but arises as an application of `Functor.map_id`. -/
private lemma whiskerLeft_id_comp_rightUnitor_eqToIso_leftUnitor {a b : B} {T : a ⟶ b}
    (h : T = T) :
    T ◁ 𝟙 (𝟙 b) ≫ (ρ_ T ≪≫ eqToIso h ≪≫ (λ_ T).symm).hom =
      (ρ_ T ≪≫ (λ_ T).symm).hom ≫ 𝟙 (𝟙 a) ▷ T := by
  simp

/-- The naturality square of `restrictFiberPullbackComp`, for the values `T`, `U`, `V` of `F` on
arrows. -/
private lemma whiskerLeft_id_comp_rightUnitor_eqToIso_leftUnitor_comp {a b : B} {T U V : a ⟶ b}
    (h₁ : T = U) (h₂ : U = V) (h₃ : T = V) :
    T ◁ 𝟙 (𝟙 b ≫ 𝟙 b) ≫ ((α_ _ _ _).inv ≫ (ρ_ T ≪≫ eqToIso h₁ ≪≫ (λ_ U).symm).hom ▷ 𝟙 b ≫
        (α_ _ _ _).hom ≫ 𝟙 a ◁ (ρ_ U ≪≫ eqToIso h₂ ≪≫ (λ_ V).symm).hom ≫ (α_ _ _ _).inv) =
      ((α_ _ _ _).inv ≫ (ρ_ T ≪≫ (λ_ T).symm).hom ▷ 𝟙 b ≫
        (α_ _ _ _).hom ≫ 𝟙 a ◁ (ρ_ T ≪≫ eqToIso h₃ ≪≫ (λ_ V).symm).hom ≫ (α_ _ _ _).inv) ≫
        𝟙 (𝟙 a ≫ 𝟙 a) ▷ V := by
  subst h₁ h₂; simp

/-- For `ψ = 𝟭 Γ`, the comparison `restrictFiberPullback` of strict fiber restrictions is the
restriction to the fiber of the comparison `pullbackIdHom` between the pullback along the identity
and the original pseudofunctor. The components of this modification are identities. -/
def restrictFiberPullbackId {D : Type*} [Category* D] (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ) :
    (Prod.sectR p D).toPseudofunctor.whiskerLeft F.pullbackIdHom ≅
      (restrictFiberPullback F (𝟭 Γ) p : _ ⟶ F.restrictFiber p) :=
  isoMk (fun a ↦ Iso.refl (𝟙 (F.obj ⟨(p, a.as)⟩))) (fun f ↦ by
    rw [restrictFiberPullback_naturality]
    -- The pullback along `𝟭 Γ × 𝟭 D` has the same values as `F` only up to unfolding, so the
    -- naturality square is proved for arbitrary `1`-morphisms and applied by unification.
    exact whiskerLeft_id_comp_rightUnitor_eqToIso_leftUnitor
      (restrictFiber_comp_prod_map F (𝟭 Γ) p f))

@[simp]
lemma restrictFiberPullbackId_hom_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackId F p).hom.as.app a = 𝟙 (𝟙 (F.obj ⟨(p, a.as)⟩)) :=
  (rfl)

@[simp]
lemma restrictFiberPullbackId_inv_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (p : Γ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackId F p).inv.as.app a = 𝟙 (𝟙 (F.obj ⟨(p, a.as)⟩)) :=
  (rfl)

/-- For a composite `χ ⋙ ψ`, the comparison `restrictFiberPullback` of strict fiber restrictions
is the composite of those for `χ` and for `ψ`, once the pullback along `χ ⋙ ψ` is identified with
the iterated pullback by `pullbackCompInv`. The components of this modification are identities. -/
def restrictFiberPullbackComp {D : Type*} [Category* D] (F : LocallyDiscrete (Γ × D) ⥤ᵖ B)
    (ψ : Λ ⥤ Γ) (χ : Λ' ⥤ Λ) (l : Λ') :
    (Prod.sectR l D).toPseudofunctor.whiskerLeft
        (pullbackCompInv (χ.prod (𝟭 D)) (ψ.prod (𝟭 D)) F) ≫
          (restrictFiberPullback F (χ ⋙ ψ) l : _ ⟶ F.restrictFiber (ψ.obj (χ.obj l))) ≅
      (restrictFiberPullback ((ψ.prod (𝟭 D)).toPseudofunctor.comp F) χ l :
          _ ⟶ ((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber (χ.obj l)) ≫
        (restrictFiberPullback F ψ (χ.obj l) : _ ⟶ F.restrictFiber (ψ.obj (χ.obj l))) :=
  isoMk (fun a ↦ Iso.refl (𝟙 (F.obj ⟨(ψ.obj (χ.obj l), a.as)⟩) ≫ 𝟙 _)) (fun f ↦ by
    rw [categoryStruct_comp_naturality_hom, categoryStruct_comp_naturality_hom,
      restrictFiberPullback_naturality, restrictFiberPullback_naturality,
      restrictFiberPullback_naturality]
    -- As for `restrictFiberPullbackId`.
    exact whiskerLeft_id_comp_rightUnitor_eqToIso_leftUnitor_comp
      (restrictFiber_comp_prod_map ((ψ.prod (𝟭 D)).toPseudofunctor.comp F) χ l f)
      (restrictFiber_comp_prod_map F ψ (χ.obj l) f) (restrictFiber_comp_prod_map F (χ ⋙ ψ) l f))

@[simp]
lemma restrictFiberPullbackComp_hom_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (χ : Λ' ⥤ Λ) (l : Λ')
    (a : LocallyDiscrete D) :
    (restrictFiberPullbackComp F ψ χ l).hom.as.app a =
      𝟙 (𝟙 (F.obj ⟨(ψ.obj (χ.obj l), a.as)⟩) ≫ 𝟙 _) :=
  (rfl)

@[simp]
lemma restrictFiberPullbackComp_inv_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (χ : Λ' ⥤ Λ) (l : Λ')
    (a : LocallyDiscrete D) :
    (restrictFiberPullbackComp F ψ χ l).inv.as.app a =
      𝟙 (𝟙 (F.obj ⟨(ψ.obj (χ.obj l), a.as)⟩) ≫ 𝟙 _) :=
  (rfl)

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Functor

open Bicategory
open scoped Pseudofunctor.StrongTrans

/-- Promote a natural transformation into a strict bicategory using `Pseudofunctor.mapNatTrans`
for the promoted identity functor. -/
def toPseudofunctorNatTrans {D B : Type*} [Category* D] [Bicategory B] [Strict B] {F K : D ⥤ B}
    (e : F ⟶ K) : F.toPseudofunctor' ⟶ K.toPseudofunctor' :=
  cast (congrArg₂ Pseudofunctor.StrongTrans
    (F.toPseudofunctor_comp_toPseudofunctor' (𝟭 B))
    (K.toPseudofunctor_comp_toPseudofunctor' (𝟭 B))) ((𝟭 B).toPseudofunctor'.mapNatTrans e)

/-- A promoted natural transformation has the original components. -/
@[simp]
theorem toPseudofunctorNatTrans_app {D B : Type*} [Category* D] [Bicategory B] [Strict B]
    {F K : D ⥤ B} (e : F ⟶ K) (x : LocallyDiscrete D) :
    (toPseudofunctorNatTrans e).app x = e.app x.as := by
  have aux {P P' Q Q' : LocallyDiscrete D ⥤ᵖ B} (hP : P = P') (hQ : Q = Q')
      (η : P ⟶ Q) : HEq ((cast (congrArg₂ Pseudofunctor.StrongTrans hP hQ) η).app x) (η.app x) := by
    subst P' Q'
    rfl
  exact eq_of_heq (aux (F.toPseudofunctor_comp_toPseudofunctor' (𝟭 B))
    (K.toPseudofunctor_comp_toPseudofunctor' (𝟭 B)) _)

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
  refine (aux (F.toPseudofunctor_comp_toPseudofunctor' (𝟭 B))
    (K.toPseudofunctor_comp_toPseudofunctor' (𝟭 B)) _).trans (heq_of_eq ?_)
  rw [Pseudofunctor.mapNatTrans_naturality]
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ _ rfl]
  -- The comparisons for the promoted identity are all induced by equalities.
  simp only [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
    Functor.toPseudofunctor'_mapComp]
  repeat erw [eqToIso_trans]
  all_goals rfl

end CategoryTheory.Functor
