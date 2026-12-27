/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Composition

/-!
# Descent of relative gerbes

A strong transformation is a relative gerbe if its base change along a locally essentially
surjective strong transformation is a relative gerbe.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_of_twoFiberProduct_snd`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_of_twoFiberProduct_fst`: descent, for
  the second and for the first projection of the 2-fibre product.

## References

* [The Stacks Project, Lemma 8.11.7](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite Bicategory Limits TauCeti.Stack
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}}
  (α : StrongTrans F H) (β : StrongTrans G H) {J : GrothendieckTopology C}

/-- If the second projection of the canonical 2-fibre product is locally essentially surjective,
then so is `α`, provided that `β` is locally essentially surjective. -/
private theorem isLocallyEssSurj_of_twoFiberProduct_snd [β.IsLocallyEssSurj J]
    [(twoFiberProduct.snd α β).IsLocallyEssSurj J] : α.IsLocallyEssSurj J where
  exists_covering_lift {U} z := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := β) (J := J) z
    choose y e using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦ h f hf
    choose S hS hLift using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      IsLocallyEssSurj.exists_covering_lift (η := twoFiberProduct.snd α β) (J := J) (y hf)
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨P, ⟨a⟩⟩ := hLift hf g hg
    obtain ⟨b⟩ := e hf
    -- The second projection in the iso-comma fibre is the second component functor.
    change twoFiberProduct.Fiber α β (op W) at P
    change P.snd ≅ (G.map g.op.toLoc).toFunctor.obj (y hf) at a
    exact ⟨P.fst, ⟨P.iso ≪≫ (β.app (.mk (op W))).toFunctor.mapIso a ≪≫
      β.restrictImageIso g ((H.map g.op.toLoc).toFunctor.mapIso b)⟩⟩

/-- When two objects of the 2-fibre product have the same second component, local lifting of the
identity on that component lifts the composite of their two structure isomorphisms. -/
private theorem exists_covering_liftIso_of_twoFiberProduct_snd
    [(twoFiberProduct.snd α β).IsRelativeGerbe J] {V : C}
    {x x' : F.obj (.mk (op V))} {y : G.obj (.mk (op V))}
    (e : (α.app (.mk (op V))).toFunctor.obj x ≅ (β.app (.mk (op V))).toFunctor.obj y)
    (e' : (α.app (.mk (op V))).toFunctor.obj x' ≅ (β.app (.mk (op V))).toFunctor.obj y) :
    ∃ S ∈ J V, ∀ ⦃W : C⦄ (g : W ⟶ V), S g →
      ∃ a : (F.map g.op.toLoc).toFunctor.obj x ≅ (F.map g.op.toLoc).toFunctor.obj x',
        α.mapPullHom a.hom = (H.map g.op.toLoc).toFunctor.map (e.hom ≫ e'.inv) := by
  let P : twoFiberProduct.Fiber α β (op V) := ⟨x, y, e⟩
  let Q : twoFiberProduct.Fiber α β (op V) := ⟨x', y, e'⟩
  obtain ⟨S, hS, h⟩ := IsRelativeGerbe.exists_covering_liftIso (η := twoFiberProduct.snd α β)
    (J := J) (x := P) (x' := Q) (Iso.refl y)
  refine ⟨S, hS, fun W g hg ↦ ?_⟩
  obtain ⟨a, ha⟩ := h g hg
  -- Use the explicit iso-comma pullback functor to read the two components of the lift.
  change (twoFiberProduct.map α β g.op).obj P ≅ (twoFiberProduct.map α β g.op).obj Q at a
  refine ⟨(CategoricalPullback.π₁ _ _).mapIso a, ?_⟩
  change a.hom.snd = 𝟙 _ ≫ (G.map g.op.toLoc).toFunctor.map (𝟙 y) ≫ 𝟙 _ at ha
  rw [Functor.map_id, Category.id_comp, Category.id_comp] at ha
  have hw := a.hom.w
  change (α.app (.mk (op W))).toFunctor.map a.hom.fst ≫
      (twoFiberProduct.mapIso α β g.op Q).hom =
    (twoFiberProduct.mapIso α β g.op P).hom ≫
      (β.app (.mk (op W))).toFunctor.map a.hom.snd at hw
  rw [ha] at hw
  -- The pulled-back second component of the iso-comma object is definitionally G(g)(y).
  erw [Functor.map_id, Category.comp_id] at hw
  have key : (α.app (.mk (op W))).toFunctor.map a.hom.fst =
      (twoFiberProduct.mapIso α β g.op P).hom ≫
        (twoFiberProduct.mapIso α β g.op Q).inv :=
    (Iso.eq_comp_inv _).2 hw
  rw [mapPullHom_def]
  -- The first projection functor sends the hom of the mapped isomorphism to a.hom.fst.
  -- This computation is definitional through the categorical pullback projection.
  change (α.naturality g.op.toLoc).inv.toNatTrans.app x ≫
      (α.app (.mk (op W))).toFunctor.map a.hom.fst ≫
        (α.naturality g.op.toLoc).hom.toNatTrans.app x' = _
  have hconjugate :
      (α.app (.mk (op W))).toFunctor.map a.hom.fst =
        (α.naturality g.op.toLoc).hom.toNatTrans.app x ≫
          (H.map g.op.toLoc).toFunctor.map (e.hom ≫ e'.inv) ≫
            (α.naturality g.op.toLoc).inv.toNatTrans.app x' :=
    key.trans (twoFiberProduct.mapIso_hom_comp_mapIso_inv α β g.op e e')
  calc
    _ = (α.naturality g.op.toLoc).inv.toNatTrans.app x ≫
        ((α.naturality g.op.toLoc).hom.toNatTrans.app x ≫
          (H.map g.op.toLoc).toFunctor.map (e.hom ≫ e'.inv) ≫
            (α.naturality g.op.toLoc).inv.toNatTrans.app x') ≫
              (α.naturality g.op.toLoc).hom.toNatTrans.app x' :=
      congrArg (fun t ↦ (α.naturality g.op.toLoc).inv.toNatTrans.app x ≫
        t ≫ (α.naturality g.op.toLoc).hom.toNatTrans.app x') hconjugate
    _ = _ := by simp

/-- Relative gerbes descend along locally essentially surjective strong transformations. -/
theorem isRelativeGerbe_of_twoFiberProduct_snd [β.IsLocallyEssSurj J]
    [(twoFiberProduct.snd α β).IsRelativeGerbe J] : α.IsRelativeGerbe J where
  toIsLocallyEssSurj := isLocallyEssSurj_of_twoFiberProduct_snd α β
  exists_covering_liftIso {U} x x' b := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := β) (J := J)
      ((α.app (.mk (op U))).toFunctor.obj x')
    choose y e using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦ h f hf
    let d ⦃V : C⦄ ⦃f : V ⟶ U⦄ (hf : R f) := (e hf).some
    let e' ⦃V : C⦄ ⦃f : V ⟶ U⦄ (hf : R f) :=
      α.naturalityObjIso f.op.toLoc x' ≪≫ (d hf).symm
    let e₀ ⦃V : C⦄ ⦃f : V ⟶ U⦄ (hf : R f) :=
      α.naturalityObjIso f.op.toLoc x ≪≫ (H.map f.op.toLoc).toFunctor.mapIso b ≪≫ (d hf).symm
    choose S hS hLift using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      exists_covering_liftIso_of_twoFiberProduct_snd α β (J := J) (e₀ hf) (e' hf)
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨a, ha⟩ := hLift hf g hg
    let a' := F.compIso f.op g.op (g ≫ f).op op_comp.symm x ≪≫
      a ≪≫ (F.compIso f.op g.op (g ≫ f).op op_comp.symm x').symm
    refine ⟨a', ?_⟩
    have hlocal :
        α.mapPullHom a.hom =
          (H.map g.op.toLoc).toFunctor.map
            ((α.naturalityObjIso f.op.toLoc x).hom ≫
              (H.map f.op.toLoc).toFunctor.map b.hom ≫
                (α.naturalityObjIso f.op.toLoc x').inv) := by
      rw [ha]
      congr 1
      simp [e₀, e']
    have hc : α.mapPullHom a'.hom =
        (H.map (g ≫ f).op.toLoc).toFunctor.map b.hom :=
      (α.mapPullHom_compIso_of_eq f f g a.hom _ hlocal).trans (pullHom_map b.hom f g (g ≫ f) rfl)
    rw [mapPullHom_def] at hc
    rw [← hc]
    simp

/-- Relative gerbes descend along locally essentially surjective strong transformations, stated for
the first projection of the 2-fibre product. -/
theorem isRelativeGerbe_of_twoFiberProduct_fst [α.IsLocallyEssSurj J]
    [h : (twoFiberProduct.fst α β).IsRelativeGerbe J] : β.IsRelativeGerbe J :=
  have := (isRelativeGerbe_comp_iff_left (twoFiberProduct.swap β α) (twoFiberProduct.fst α β)
    (J := J) fun _ ↦ inferInstance).2 h
  have := isRelativeGerbe_of_iso (J := J) (twoFiberProduct.swapCompFst β α)
  isRelativeGerbe_of_twoFiberProduct_snd β α

end CategoryTheory.Pseudofunctor.StrongTrans
