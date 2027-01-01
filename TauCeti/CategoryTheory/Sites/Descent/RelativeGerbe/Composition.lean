/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Composition of relative gerbes

For a fixed Grothendieck topology, it suffices to check the relative-gerbe property on the two
factors to conclude that their composite is a relative gerbe. Conversely, if `α ≫ β` is a relative
gerbe and `β` has fully faithful components, then `α` is a relative gerbe. So composing with a
transformation whose components are equivalences, on either side, does not change whether a
transformation is a relative gerbe. Applied to the swap of the factors of a 2-fibre product, this
gives the stability of relative gerbes under base change for the first projection.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_comp`: composites.
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_of_comp`: cancellation.
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_comp_iff_left`,
  `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_comp_iff_right`: invariance under
  equivalences of the source and of the target.
* `CategoryTheory.Pseudofunctor.StrongTrans.isRelativeGerbe_twoFiberProduct_fst`: base change, for
  the first projection.

## References

* [Stacks Project, Lemma 8.11.6](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (α : F ⟶ G) (β : G ⟶ H) {J : GrothendieckTopology C}

/-- The composite of relative gerbes for the same topology is a relative gerbe. -/
theorem isRelativeGerbe_comp [α.IsRelativeGerbe J] [β.IsRelativeGerbe J] :
    (α ≫ β).IsRelativeGerbe J where
  toIsLocallyEssSurj := isLocallyEssSurj_comp α β
  exists_covering_liftIso {U} x x' b := by
    -- The composite component is the composite of the two component functors.
    change (β.app (.mk (op U))).toFunctor.obj ((α.app (.mk (op U))).toFunctor.obj x) ≅
      (β.app (.mk (op U))).toFunctor.obj ((α.app (.mk (op U))).toFunctor.obj x') at b
    -- Lift along β, then lift along α over the resulting cover.
    obtain ⟨R, hR, h⟩ := exists_covering_liftIso_mapPullHom β (J := J) b
    choose y hy using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦ h f hf
    let y' ⦃V : C⦄ ⦃f : V ⟶ U⦄ (hf : R f) :=
      α.naturalityObjIso f.op.toLoc x ≪≫ y hf ≪≫ (α.naturalityObjIso f.op.toLoc x').symm
    choose S hS hLift using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      exists_covering_liftIso_mapPullHom α (J := J) (y' hf)
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨a, ha⟩ := hLift hf g hg
    let a' := F.compIso f.op g.op (g ≫ f).op op_comp.symm x ≪≫
      a ≪≫ (F.compIso f.op g.op (g ≫ f).op op_comp.symm x').symm
    refine ⟨a', ((α ≫ β).mapPullHom_eq_map_iff a'.hom
      ((H.map (g ≫ f).op.toLoc).toFunctor.map b.hom)).1 ?_⟩
    rw [comp_mapPullHom]
    have hα : α.mapPullHom a'.hom = pullHom (y hf).hom g (g ≫ f) (g ≫ f) rfl rfl := by
      -- Expand the hom of the transported isomorphism to apply the composition rule.
      change α.mapPullHom ((F.compIso f.op g.op (g ≫ f).op op_comp.symm x).hom ≫
        a.hom ≫ (F.compIso f.op g.op (g ≫ f).op op_comp.symm x').inv) = _
      rw [mapPullHom_comp, mapPullHom_comp, ha, pullHom_eq_compIso]
      simp only [compIso_hom, compIso_inv, mapPullHom_mapComp'_hom, mapPullHom_mapComp'_inv,
        Category.assoc]
      -- Undo the transport of the first lift before applying the pullback functor.
      have hcancel : (α.naturalityObjIso f.op.toLoc x).inv ≫ (y' hf).hom ≫
          (α.naturalityObjIso f.op.toLoc x').hom = (y hf).hom := by
        simp [y']
      have hmap := congrArg (G.map g.op.toLoc).toFunctor.map hcancel
      simp only [Functor.map_comp, naturalityObjIso_hom, naturalityObjIso_inv] at hmap
      rw [reassoc_of% hmap]
    rw [hα, mapPullHom_pullHom, hy, pullHom_map]
    rfl

/-- If a composite `α ≫ β` is a relative gerbe and the components of `β` are fully faithful, then
`α` is a relative gerbe. -/
theorem isRelativeGerbe_of_comp [(α ≫ β).IsRelativeGerbe J]
    (hβ : ∀ U : C, (β.app (.mk (op U))).toFunctor.FullyFaithful) : α.IsRelativeGerbe J where
  exists_covering_lift {U} y := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := α ≫ β) (J := J)
      ((β.app (.mk (op U))).toFunctor.obj y)
    exact ⟨R, hR, fun V f hf ↦ (h f hf).imp fun x ⟨a⟩ ↦
      ⟨(hβ V).preimageIso (a ≪≫ (β.naturalityObjIso f.op.toLoc y).symm)⟩⟩
  exists_covering_liftIso {U} x x' b := by
    obtain ⟨R, hR, h⟩ := exists_covering_liftIso_mapPullHom (α ≫ β) (J := J)
      ((β.app (.mk (op U))).toFunctor.mapIso b)
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨a, ha⟩ := h f hf
    refine ⟨a, (α.mapPullHom_eq_map_iff a.hom _).1 ?_⟩
    rw [comp_mapPullHom] at ha
    have hb := ha.trans (β.mapPullHom_map b.hom f).symm
    exact (hβ V).map_injective
      ((cancel_mono (β.naturalityObjIso f.op.toLoc _).hom).1
        ((cancel_epi (β.naturalityObjIso f.op.toLoc _).inv).1 (by
          rw [naturalityObjIso_hom, naturalityObjIso_inv, ← mapPullHom_def, ← mapPullHom_def]
          exact hb)))

/-- Precomposition with a transformation whose components are equivalences does not change whether a
transformation is a relative gerbe. -/
theorem isRelativeGerbe_comp_iff_left
    (hα : ∀ U : C, (α.app (.mk (op U))).toFunctor.IsEquivalence) :
    (α ≫ β).IsRelativeGerbe J ↔ β.IsRelativeGerbe J := by
  refine ⟨fun h ↦ ?_, fun h ↦ have := isRelativeGerbe_of_isEquivalence (J := J) α hα
    isRelativeGerbe_comp α β⟩
  have (S : LocallyDiscrete Cᵒᵖ) : (α.app S).toFunctor.IsEquivalence := hα S.as.unop
  -- `β` is the composite of an inverse of `α` with `α ≫ β`.
  let E := equivalenceOfIsEquivalence α
  have hinv : IsRelativeGerbe E.inv J :=
    isRelativeGerbe_of_isEquivalence _ fun _ ↦ E.isEquivalence_inv_app _
  -- By definition, `E.hom` is `α`.
  have : IsRelativeGerbe (E.inv ≫ E.hom ≫ β) J := isRelativeGerbe_comp E.inv (α ≫ β)
  exact isRelativeGerbe_of_iso (E.invCompCompIso β)

/-- Postcomposition with a transformation whose components are equivalences does not change whether
a transformation is a relative gerbe. -/
theorem isRelativeGerbe_comp_iff_right
    (hβ : ∀ U : C, (β.app (.mk (op U))).toFunctor.IsEquivalence) :
    (α ≫ β).IsRelativeGerbe J ↔ α.IsRelativeGerbe J :=
  ⟨fun _ ↦ isRelativeGerbe_of_comp α β fun U ↦ have := hβ U; .ofFullyFaithful _,
    fun _ ↦ have := isRelativeGerbe_of_isEquivalence (J := J) β hβ
      isRelativeGerbe_comp α β⟩

section BaseChange

variable {F₁ G₁ H₁ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}}
  (α : StrongTrans F₁ H₁) (β : StrongTrans G₁ H₁)

open TauCeti.Stack

/-- The first projection of the 2-fibre product of an arbitrary strong transformation with a
relative gerbe is a relative gerbe. -/
theorem isRelativeGerbe_twoFiberProduct_fst [β.IsRelativeGerbe J] :
    (twoFiberProduct.fst α β).IsRelativeGerbe J :=
  have := (isRelativeGerbe_comp_iff_left (twoFiberProduct.swap α β) (twoFiberProduct.snd β α)
    (J := J) fun _ ↦ inferInstance).2 (isRelativeGerbe_twoFiberProduct_snd β α)
  isRelativeGerbe_of_iso (twoFiberProduct.swapCompSnd α β)

end BaseChange

end CategoryTheory.Pseudofunctor.StrongTrans
