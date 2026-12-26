/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Grothendieck.Basic

import TauCeti.CategoryTheory.Bicategory.Basic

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
modifications, which satisfy an associativity law for three composable arrows and two unit laws. A
pseudofunctor on the Grothendieck construction thus unpacks to a family of pseudofunctors `F_c`,
with coherent base change along the arrows of `A`.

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

/-- The transport arrows over `𝟙 c` are identities: this is `Grothendieck.ιNatTransOfEq_id` at `x`,
in the locally discrete bicategory. -/
lemma _root_.CategoryTheory.Grothendieck.ιNatTransOfEq_id_app_toLoc (c : A)
    (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c)) (x : C.obj c) :
    ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).app x).toLoc = 𝟙 _ :=
  congrArg (fun α ↦ (α.app x).toLoc) (ιNatTransOfEq_id c h)

/-- Base change along `𝟙 c` is the canonical transformation to the pullback along `𝟭`, by the unit
comparisons of `F`. -/
-- The naturality isomorphisms of `fiberBaseChange` are the isomorphisms of `F` at the squares of
-- `ιNatTransOfEq`, and those of `pullbackIdInv` are composites of unitors, by definition, so the
-- unit equation of these squares is applied as a term.
def fiberBaseChangeId (c : A) (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c)) :
    F.fiberBaseChange (𝟙 c) (𝟭 (C.obj c)) h ≅ pullbackIdInv ((ι C c).toPseudofunctor.comp F) :=
  StrongTrans.isoMk (fun x ↦ F.mapId' ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).app x.as).toLoc
      (ιNatTransOfEq_id_app_toLoc c h x.as))
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapId'
      (CommSq.mk ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).naturality φ.as)).toLoc
      (ιNatTransOfEq_id_app_toLoc c h _) (ιNatTransOfEq_id_app_toLoc c h _)).symm)

@[simp]
lemma fiberBaseChangeId_hom_as_app (c : A) (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c))
    (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeId c h).hom.as.app x =
      (F.mapId' ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).app x.as).toLoc
        (ιNatTransOfEq_id_app_toLoc c h x.as)).hom :=
  (rfl)

@[simp]
lemma fiberBaseChangeId_inv_as_app (c : A) (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c))
    (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeId c h).inv.as.app x =
      (F.mapId' ((ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h).app x.as).toLoc
        (ιNatTransOfEq_id_app_toLoc c h x.as)).inv :=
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
-- By definition, the naturality isomorphisms of the composites on the two sides are the pastings
-- of those of the factors: the isomorphisms of `F` at the squares of `ιNatTransOfEq` for the base
-- changes, and composites of unitors for `pullbackCompHom`. The pasting equation of these squares
-- is therefore applied as a term.
def fiberBaseChangeComp :
    F.fiberBaseChange w (G ⋙ G') h'' ≫ pullbackCompHom G G' ((ι C e).toPseudofunctor.comp F) ≅
      F.fiberBaseChange u G h ≫ G.toPseudofunctor.whiskerLeft (F.fiberBaseChange v G' h') :=
  StrongTrans.isoMk
    (fun x ↦ ρ_ _ ≪≫ F.mapComp' _ _ _ (ιNatTransOfEq_app_toLoc_comp u v w hw G G' h h' h'' x.as))
    (fun {x y} φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_pasting _ _ _ _ _ <|
      F.isoMapOfCommSq_hom_whiskerRight_mapComp'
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

/-! ### Coherence of base change

The composition isomorphism `fiberBaseChangeComp` starts at `β_w ≫ 𝟙 _`, where `β_w` is the base
change along `w`, so the laws contain right unitors. -/

/-- **Associativity of base change.** For three composable arrows `u`, `v`, `w`, the two ways of
comparing base change along `u ≫ v ≫ w` with the three successive base changes agree. -/
lemma fiberBaseChangeComp_associativity {c d e f : A} (u : c ⟶ d) (v : d ⟶ e) (w : e ⟶ f)
    (uv : c ⟶ e) (vw : d ⟶ f) (uvw : c ⟶ f) (huv : u ≫ v = uv) (hvw : v ≫ w = vw)
    (huvw : uv ≫ w = uvw) (G : C.obj c ⥤ C.obj d) (G' : C.obj d ⥤ C.obj e)
    (G'' : C.obj e ⥤ C.obj f) (h : (C.map u).toFunctor = G) (h' : (C.map v).toFunctor = G')
    (h'' : (C.map w).toFunctor = G'') (h₁ : (C.map uv).toFunctor = G ⋙ G')
    (h₂ : (C.map vw).toFunctor = G' ⋙ G'') (h₃ : (C.map uvw).toFunctor = G ⋙ G' ⋙ G'')
    (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeComp uv w uvw huvw (G ⋙ G') G'' h₁ h'' h₃).hom.as.app x ≫
        ((ρ_ _).inv ≫ (F.fiberBaseChangeComp u v uv huv G G' h h' h₁).hom.as.app x) ▷
          (F.fiberBaseChange w G'' h'').app ⟨G'.obj (G.obj x.as)⟩ =
      (F.fiberBaseChangeComp u vw uvw (by rw [← hvw, ← Category.assoc, huv, huvw]) G (G' ⋙ G'')
          h h₂ h₃).hom.as.app x ≫
        (F.fiberBaseChange u G h).app x ◁
          ((ρ_ _).inv ≫ (F.fiberBaseChangeComp v w vw hvw G' G'' h' h'' h₂).hom.as.app
            ⟨G.obj x.as⟩) ≫ (α_ _ _ _).inv := by
  simp only [fiberBaseChangeComp_hom_as_app]
  -- The unitors cancel. The components of `fiberBaseChange` are values of `F`, by definition, so
  -- this is applied by unification.
  have cancel {b₀ b₁ b₂ b₃ : B} {p : b₀ ⟶ b₃} {l : b₀ ⟶ b₁} {m : b₁ ⟶ b₂} {r : b₂ ⟶ b₃}
      {lm : b₀ ⟶ b₂} {mr : b₁ ⟶ b₃} (s : p ⟶ lm ≫ r) (s' : lm ⟶ l ≫ m) (t : p ⟶ l ≫ mr)
      (t' : mr ⟶ m ≫ r) (hst : s ≫ s' ▷ r = t ≫ l ◁ t' ≫ (α_ _ _ _).inv) :
      ((ρ_ p).hom ≫ s) ≫ ((ρ_ lm).inv ≫ (ρ_ lm).hom ≫ s') ▷ r =
        ((ρ_ p).hom ≫ t) ≫ l ◁ ((ρ_ mr).inv ≫ (ρ_ mr).hom ≫ t') ≫ (α_ _ _ _).inv := by
    simp [hst]
  exact cancel _ _ _ _ (F.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight _ _ _ _ _ _ _ _
    (ιNatTransOfEq_app_toLoc_comp uv w uvw huvw (G ⋙ G') G'' h₁ h'' h₃ x.as))

/-- **Left unit law of base change.** Splitting off base change along `𝟙 c` before base change
along `u`, and then removing it with the unit isomorphism, is the identity up to unitors. -/
lemma fiberBaseChangeComp_left_unitality {c d : A} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h₀ : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c)) (h : (C.map u).toFunctor = G)
    (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeComp (𝟙 c) u u (Category.id_comp u) (𝟭 (C.obj c)) G h₀ h h).hom.as.app x ≫
        (F.fiberBaseChangeId c h₀).hom.as.app x ▷ (F.fiberBaseChange u G h).app x =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [fiberBaseChangeComp_hom_as_app, fiberBaseChangeId_hom_as_app]
  -- The components of `fiberBaseChange` are values of `F`, by definition, so the left unit law of
  -- `F` is applied as a term.
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (F.mapComp'_hom_comp_mapId'_hom_whiskerRight _
      (ιNatTransOfEq_id_app_toLoc c h₀ x.as) _))

/-- **Right unit law of base change.** Splitting off base change along `𝟙 d` after base change
along `u`, and then removing it with the unit isomorphism, is the identity. -/
lemma fiberBaseChangeComp_right_unitality {c d : A} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h₀ : (C.map (𝟙 d)).toFunctor = 𝟭 (C.obj d)) (h : (C.map u).toFunctor = G)
    (x : LocallyDiscrete (C.obj c)) :
    (F.fiberBaseChangeComp u (𝟙 d) u (Category.comp_id u) G (𝟭 (C.obj d)) h h₀ h).hom.as.app x ≫
        (F.fiberBaseChange u G h).app x ◁ (F.fiberBaseChangeId d h₀).hom.as.app ⟨G.obj x.as⟩ =
      𝟙 _ := by
  rw [fiberBaseChangeComp_hom_as_app, fiberBaseChangeId_hom_as_app]
  -- As above, the right unit law of `F` is applied as a term.
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (F.mapComp'_hom_comp_whiskerLeft_mapId'_hom _
      (ιNatTransOfEq_id_app_toLoc d h₀ (G.obj x.as)) _)).trans
      (ρ_ _).hom_inv_id)

end Bicategory

end Pseudofunctor

end CategoryTheory
