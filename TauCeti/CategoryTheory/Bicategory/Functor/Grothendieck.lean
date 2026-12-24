/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Grothendieck.Basic

import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-!
# Pseudofunctors on a Grothendieck construction: base change between the fibres

Let `C : A ⥤ Cat` be a family of categories and let `F` be a pseudofunctor on the Grothendieck
construction of `C`. For every `c : A`, restricting `F` along the fibre inclusion `ι C c` gives a
pseudofunctor `F_c` on `C.obj c`. This file constructs, for every arrow `u : c ⟶ d` of `A` whose
action on fibres is presented by a functor `G : C.obj c ⥤ C.obj d`, the *base change*

`F.fiberBaseChange u G : F_c ⟶ G^* F_d`,

a strong transformation whose component at `x` is `F` applied to the transport arrow
`(c, x) ⟶ (d, G x)`. Its naturality isomorphisms express that base change commutes with the
functors `F_c φ` and `F_d (G φ)` for the arrows `φ` of the fibre.

Base change is itself coherent in `u`: it has a unit isomorphism `fiberBaseChangeId` at `𝟙 c` and a
composition isomorphism `fiberBaseChangeComp` at a composite `u ≫ v = w`, both invertible
modifications. For pseudofunctors into `Cat` the associativity law for three composable arrows and
the two unit laws are stated on objects. A pseudofunctor on the Grothendieck construction thus
unpacks to a family of pseudofunctors `F_c`, with coherent base change along the arrows of `A`.

The functor `G` is a variable, with a proof that it is `C.map u`, because the pullbacks along
`C.map (𝟙 c)` and `C.map (u ≫ v)` are not definitionally those along `𝟭` and
`C.map u ⋙ C.map v`.

## Main declarations

* `CategoryTheory.Pseudofunctor.fiberBaseChange`: the base change strong transformation;
* `CategoryTheory.Pseudofunctor.fiberBaseChangeId`,
  `CategoryTheory.Pseudofunctor.fiberBaseChangeComp`: its unit and composition isomorphisms;
* `CategoryTheory.Pseudofunctor.fiberBaseChangeComp_associativity`,
  `CategoryTheory.Pseudofunctor.fiberBaseChangeComp_left_unitality`,
  `CategoryTheory.Pseudofunctor.fiberBaseChangeComp_right_unitality`: their coherence laws.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): pseudofunctors, strong transformations,
  modifications and the Grothendieck construction.
-/

public section

universe w₃ v₃ u₃ v₂ u₂ v₁ u₁

namespace CategoryTheory

namespace Pseudofunctor

open Bicategory StrongTrans Grothendieck

/-- Adding right unitors to a pasting equation of naturality isomorphisms: if the isomorphisms `s₁`
and `s₂` of two vertically adjacent squares paste to `s`, along `cl` and `cr`, then the same holds
for the right-unit corrected isomorphisms, with `s` whiskered as in the naturality isomorphism of a
composite with a strong transformation with identity components. -/
private lemma pasting_comp_id {B : Type*} [Bicategory B] {X₁ Y₁ X₂ Y₂ X₃ Y₃ : B}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₃} {r : Y₁ ⟶ Y₃} {l₁ : X₁ ⟶ X₂} {l₂ : X₂ ⟶ X₃} {r₁ : Y₁ ⟶ Y₂}
    {r₂ : Y₂ ⟶ Y₃} {b : X₃ ⟶ Y₃} {m : X₂ ⟶ Y₂} (s : t ≫ r ≅ l ≫ b) (s₁ : t ≫ r₁ ≅ l₁ ≫ m)
    (s₂ : m ≫ r₂ ≅ l₂ ≫ b) (cl : l ≅ l₁ ≫ l₂) (cr : r ≅ r₁ ≫ r₂)
    (hs : s.hom ≫ cl.hom ▷ b = t ◁ cr.hom ≫ (α_ _ _ _).inv ≫ s₁.hom ▷ r₂ ≫
      (α_ _ _ _).hom ≫ l₁ ◁ s₂.hom ≫ (α_ _ _ _).inv) :
    t ◁ (ρ_ r ≪≫ cr).hom ≫ (α_ _ _ _).inv ≫ s₁.hom ▷ r₂ ≫ (α_ _ _ _).hom ≫
        l₁ ◁ s₂.hom ≫ (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ s.hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫ l ◁ (ρ_ b ≪≫ (λ_ b).symm).hom ≫
        (α_ _ _ _).inv) ≫ (ρ_ l ≪≫ cl).hom ▷ b := by
  simp only [Iso.trans_hom, whiskerLeft_comp, Category.assoc, ← hs]
  simp

variable {A : Type u₁} [Category.{v₁} A] {C : A ⥤ Cat.{v₂, u₂}}

section Bicategory

variable {B : Type u₃} [Bicategory.{w₃, v₃} B] (F : LocallyDiscrete (Grothendieck C) ⥤ᵖ B)

/-- **Base change between the fibre restrictions of a pseudofunctor on a Grothendieck
construction.** For `u : c ⟶ d` acting on fibres by `G`, this is the strong transformation from the
restriction of `F` to the fibre over `c` to the pullback along `G` of its restriction to the fibre
over `d`. Its component at `x` is `F` applied to the transport arrow `(c, x) ⟶ (d, G x)` over `u`,
and its naturality isomorphisms are those of `F.mapNatTrans (ιNatTransOfEq u G h)`. -/
-- The body is exposed so that the components unfold to values of `F`: the types of the naturality
-- isomorphisms and of the components of `fiberBaseChangeId` and `fiberBaseChangeComp` mention them.
@[expose] def fiberBaseChange {c d : A} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h : (C.map u).toFunctor = G) :
    (ι C c).toPseudofunctor.comp F ⟶
      G.toPseudofunctor.comp ((ι C d).toPseudofunctor.comp F) where
  app := (F.mapNatTrans (ιNatTransOfEq u G h)).app
  naturality := (F.mapNatTrans (ιNatTransOfEq u G h)).naturality
  naturality_naturality := (F.mapNatTrans (ιNatTransOfEq u G h)).naturality_naturality
  -- The pullback along `G ⋙ ι C d` and the iterated pullback have the same unit and composition
  -- comparisons, so the coherence conditions are those of `F.mapNatTrans`.
  naturality_id x := by
    rw [← toPseudofunctor_comp_comp_mapId]
    exact (F.mapNatTrans (ιNatTransOfEq u G h)).naturality_id x
  naturality_comp φ ψ := by
    rw [← toPseudofunctor_comp_comp_mapComp]
    exact (F.mapNatTrans (ιNatTransOfEq u G h)).naturality_comp φ ψ

@[simp]
lemma fiberBaseChange_app {c d : A} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h : (C.map u).toFunctor = G) (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChange u G h).app x = F.map ((ιNatTransOfEq u G h).app x.as).toLoc :=
  rfl

@[simp]
lemma fiberBaseChange_naturality {c d : A} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h : (C.map u).toFunctor = G) {x y : LocallyDiscrete (C.obj c)} (φ : x ⟶ y) :
    (F.fiberBaseChange u G h).naturality φ =
      F.isoMapOfCommSq (CommSq.mk ((ιNatTransOfEq u G h).naturality φ.as)).toLoc :=
  rfl

/-- Base change along `𝟙 c` is the canonical transformation to the pullback along `𝟭`, by the unit
comparisons of `F`. -/
def fiberBaseChangeId (c : A) (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c)) :
    F.fiberBaseChange (𝟙 c) (𝟭 (C.obj c)) h ≅ pullbackIdInv ((ι C c).toPseudofunctor.comp F) :=
  StrongTrans.isoMk (fun x ↦ F.mapId' ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).app x.as).toLoc rfl)
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapId'
      (CommSq.mk ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).naturality φ.as)).toLoc rfl rfl).symm)

@[simp]
lemma fiberBaseChangeId_hom_as_app (c : A) (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c))
    (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeId c h).hom.as.app x =
      (F.mapId' ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).app x.as).toLoc rfl).hom :=
  (rfl)

@[simp]
lemma fiberBaseChangeId_inv_as_app (c : A) (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c))
    (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeId c h).inv.as.app x =
      (F.mapId' ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).app x.as).toLoc rfl).inv :=
  (rfl)

section Comp

variable {c d e : A} (u : c ⟶ d) (v : d ⟶ e) (w : c ⟶ e) (hw : u ≫ v = w)
  (G : C.obj c ⥤ C.obj d) (G' : C.obj d ⥤ C.obj e) (h : (C.map u).toFunctor = G)
  (h' : (C.map v).toFunctor = G') (h'' : (C.map w).toFunctor = G ⋙ G')

include hw in
/-- The transport arrows over `u` and `v` compose to that over `u ≫ v = w`: this is
`Grothendieck.ιNatTransOfEq_comp_whiskerLeft` at `x`, in the locally discrete bicategory. -/
lemma _root_.CategoryTheory.Grothendieck.ιNatTransOfEq_app_toLoc_comp (x : C.obj c) :
    ((ιNatTransOfEq u G h).app x).toLoc ≫ ((ιNatTransOfEq v G' h').app (G.obj x)).toLoc =
      ((ιNatTransOfEq w (G ⋙ G') h'').app x).toLoc :=
  congrArg (fun α ↦ (α.app x).toLoc) (ιNatTransOfEq_comp_whiskerLeft u v w hw G G' h h' h'')

/-- Base change along a composite `u ≫ v = w` is the composite of the base changes along `u` and
`v`, by the composition comparisons of `F`. The base change along `w` is followed by the canonical
transformation from the pullback along `G ⋙ G'` to the iterated pullback. -/
def fiberBaseChangeComp :
    F.fiberBaseChange w (G ⋙ G') h'' ≫ pullbackCompHom G G' ((ι C e).toPseudofunctor.comp F) ≅
      F.fiberBaseChange u G h ≫ G.toPseudofunctor.whiskerLeft (F.fiberBaseChange v G' h') :=
  StrongTrans.isoMk
    (fun x ↦ ρ_ _ ≪≫ F.mapComp' _ _ _ (ιNatTransOfEq_app_toLoc_comp u v w hw G G' h h' h'' x.as))
    (fun {x y} φ ↦ pasting_comp_id _ _ _ _ _ <| F.isoMapOfCommSq_hom_whiskerRight_mapComp'
      (CommSq.mk ((ιNatTransOfEq u G h).naturality φ.as)).toLoc
      (CommSq.mk ((ιNatTransOfEq v G' h').naturality (G.map φ.as))).toLoc
      (CommSq.mk ((ιNatTransOfEq w (G ⋙ G') h'').naturality φ.as)).toLoc
      (ιNatTransOfEq_app_toLoc_comp u v w hw G G' h h' h'' x.as)
      (ιNatTransOfEq_app_toLoc_comp u v w hw G G' h h' h'' y.as))

@[simp]
lemma fiberBaseChangeComp_hom_as_app (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeComp u v w hw G G' h h' h'').hom.as.app x = (ρ_ _).hom ≫
      (F.mapComp' _ _ _ (ιNatTransOfEq_app_toLoc_comp u v w hw G G' h h' h'' x.as)).hom :=
  (rfl)

@[simp]
lemma fiberBaseChangeComp_inv_as_app (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeComp u v w hw G G' h h' h'').inv.as.app x =
      (F.mapComp' _ _ _ (ιNatTransOfEq_app_toLoc_comp u v w hw G G' h h' h'' x.as)).inv ≫
        (ρ_ _).inv :=
  (rfl)

end Comp

end Bicategory

/-! ### Coherence of base change for pseudofunctors into `Cat` -/

section Cat

variable (F : LocallyDiscrete (Grothendieck C) ⥤ᵖ Cat.{v₃, u₃})

/-- The composition isomorphism of base change on objects: the right unitor in
`fiberBaseChangeComp_hom_as_app` has identity components. -/
lemma fiberBaseChangeComp_hom_app {c d e : A} (u : c ⟶ d) (v : d ⟶ e) (w : c ⟶ e)
    (hw : u ≫ v = w) (G : C.obj c ⥤ C.obj d) (G' : C.obj d ⥤ C.obj e)
    (h : (C.map u).toFunctor = G) (h' : (C.map v).toFunctor = G')
    (h'' : (C.map w).toFunctor = G ⋙ G') (x : LocallyDiscrete (C.obj c))
    (X : F.obj ⟨(ι C c).obj x.as⟩) :
    ((F.fiberBaseChangeComp u v w hw G G' h h' h'').hom.as.app x).toNatTrans.app X =
      (F.mapComp' _ _ _
        (ιNatTransOfEq_app_toLoc_comp u v w hw G G' h h' h'' x.as)).hom.toNatTrans.app X := by
  rw [fiberBaseChangeComp_hom_as_app]
  exact Category.id_comp _

/-- **Associativity of base change.** For three composable arrows `u`, `v`, `w`, the two ways of
comparing base change along `u ≫ v ≫ w` with the three successive base changes agree. -/
lemma fiberBaseChangeComp_associativity {c d e f : A} (u : c ⟶ d) (v : d ⟶ e) (w : e ⟶ f)
    (uv : c ⟶ e) (vw : d ⟶ f) (uvw : c ⟶ f) (huv : u ≫ v = uv) (hvw : v ≫ w = vw)
    (huvw : uv ≫ w = uvw) (G : C.obj c ⥤ C.obj d) (G' : C.obj d ⥤ C.obj e)
    (G'' : C.obj e ⥤ C.obj f) (h : (C.map u).toFunctor = G) (h' : (C.map v).toFunctor = G')
    (h'' : (C.map w).toFunctor = G'') (h₁ : (C.map uv).toFunctor = G ⋙ G')
    (h₂ : (C.map vw).toFunctor = G' ⋙ G'') (h₃ : (C.map uvw).toFunctor = G ⋙ G' ⋙ G'')
    (x : LocallyDiscrete (C.obj c)) (X : F.obj ⟨(ι C c).obj x.as⟩) :
    ((F.fiberBaseChangeComp uv w uvw huvw (G ⋙ G') G'' h₁ h'' h₃).hom.as.app x).toNatTrans.app X ≫
        ((F.fiberBaseChange w G'' h'').app ⟨G'.obj (G.obj x.as)⟩).toFunctor.map
          (((F.fiberBaseChangeComp u v uv huv G G' h h' h₁).hom.as.app x).toNatTrans.app X) =
      ((F.fiberBaseChangeComp u vw uvw (by rw [← hvw, ← Category.assoc, huv, huvw]) G (G' ⋙ G'')
          h h₂ h₃).hom.as.app x).toNatTrans.app X ≫
        ((F.fiberBaseChangeComp v w vw hvw G' G'' h' h'' h₂).hom.as.app
          ⟨G.obj x.as⟩).toNatTrans.app (((F.fiberBaseChange u G h).app x).toFunctor.obj X) := by
  simp only [fiberBaseChangeComp_hom_app]
  -- The last factor is taken at an object of `G^* F_d`, so its component formula is applied as a
  -- term rather than by rewriting.
  exact (F.mapComp'_hom_app_comp_map_mapComp'_hom_app _ _ _ _ _ _ _ _ _ X).trans
    (congrArg (_ ≫ ·) (F.fiberBaseChangeComp_hom_app v w vw hvw G' G'' h' h'' h₂
      ⟨G.obj x.as⟩ _).symm)

/-- **Left unit law of base change.** Splitting off base change along `𝟙 c` before base change
along `u`, and then removing it with the unit isomorphism, is the identity. -/
lemma fiberBaseChangeComp_left_unitality {c d : A} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h₀ : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c)) (h : (C.map u).toFunctor = G)
    (x : LocallyDiscrete (C.obj c)) (X : F.obj ⟨(ι C c).obj x.as⟩) :
    ((F.fiberBaseChangeComp (𝟙 c) u u (Category.id_comp u) (𝟭 (C.obj c)) G h₀ h
          h).hom.as.app x).toNatTrans.app X ≫
        ((F.fiberBaseChange u G h).app x).toFunctor.map
          (((F.fiberBaseChangeId c h₀).hom.as.app x).toNatTrans.app X) = 𝟙 _ := by
  rw [fiberBaseChangeComp_hom_app, fiberBaseChangeId_hom_as_app]
  exact F.mapComp'_hom_app_comp_map_mapId'_hom_app _ rfl _ X

/-- **Right unit law of base change.** Splitting off base change along `𝟙 d` after base change
along `u`, and then removing it with the unit isomorphism, is the identity. -/
lemma fiberBaseChangeComp_right_unitality {c d : A} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h₀ : (C.map (𝟙 d)).toFunctor = 𝟭 (C.obj d)) (h : (C.map u).toFunctor = G)
    (x : LocallyDiscrete (C.obj c)) (X : F.obj ⟨(ι C c).obj x.as⟩) :
    ((F.fiberBaseChangeComp u (𝟙 d) u (Category.comp_id u) G (𝟭 (C.obj d)) h h₀
          h).hom.as.app x).toNatTrans.app X ≫
        ((F.fiberBaseChangeId d h₀).hom.as.app ⟨G.obj x.as⟩).toNatTrans.app
          (((F.fiberBaseChange u G h).app x).toFunctor.obj X) = 𝟙 _ := by
  rw [fiberBaseChangeComp_hom_app, fiberBaseChangeId_hom_as_app]
  exact F.mapComp'_hom_app_comp_mapId'_hom_app _ rfl _ X

end Cat

end Pseudofunctor

end CategoryTheory
