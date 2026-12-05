/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Gluing
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Full
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Faithful
import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Rigidity

/-!
# Mixed-to-positive horizontal composition as endpoint gluing

Horizontal composition of a positive-to-negative cell and a negative-to-positive cell is
endpoint gluing in reversed factor order: the top-preserving ordinal of the second factor
is glued at its greatest vertex to the least vertex of the bottom-preserving ordinal of the
first factor. The comparison is an equality of the full two-variable functors, together with
its left-whiskering and pasting formulas with explicit boundary transports.

For the base case of prepending the generating left adjoint `f`, rigidity for functors out of
`Δ_⊤` reduces the identification to injectivity on initial vertices out of `⦋1⦌` (via
adjunction transposition) and checking that `g ◁ unit` maps `0` to `0` under `f ◁ (-)`.
General mixed left whiskering then follows from right ordinal sum on top-preserving ordinals.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

This module uses Mathlib's ordinal sum on `AugmentedSimplexCategory` via endpoint gluing and its
right action.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory
open _root_.AugmentedSimplexCategory MonoidalCategory

private theorem plusOrdinal_obj_f_comp (p : minus ⟶ plus) :
    plusOrdinal.obj (f ≫ p) =
      _root_.AugmentedSimplexCategory.inclusion.obj (topOrdinal.obj p).obj := by
  rw [plusOrdinal_obj_mixed_comp, botOrdinal_obj_f, EndpointGluing.functor_obj]
  simp

private def topOrdinalIso : IsoCat (minus ⟶ plus) TopPreserving :=
  letI : topOrdinal.IsIso := { bijective_obj := topOrdinal_obj_bijective }
  topOrdinal.asIsomorphism

private theorem topOrdinalIso_inv_mk_one :
    topOrdinalIso.inverse.obj (TopPreserving.mk 1) = g ≫ (f ≫ g) := by
  apply topOrdinal_obj_bijective.injective
  have hcounit : topOrdinal.obj (topOrdinalIso.inverse.obj (TopPreserving.mk 1)) =
      TopPreserving.mk 1 :=
    Functor.congr_obj topOrdinalIso.counit_eq (TopPreserving.mk 1)
  rw [hcounit, topOrdinal_obj_g_comp, ← Quiver.Path.loopPow_one (f ≫ g),
    plusOrdinal_obj_loopPow, card_ofCard]

private abbrev precompF : TopPreserving ⥤ AugmentedSimplexCategory :=
  topOrdinalIso.inverse ⋙ precomp plus f ⋙ plusOrdinal

private theorem precompF_obj (X : TopPreserving) :
    precompF.obj X = _root_.AugmentedSimplexCategory.inclusion.obj X.obj := by
  dsimp only [precompF, Functor.comp_obj, precomp_obj]
  -- Unfold `precomp.obj` to `f ≫ _` before applying `plusOrdinal_obj_f_comp`.
  erw [plusOrdinal_obj_f_comp]
  exact congrArg (fun Y : TopPreserving ↦ _root_.AugmentedSimplexCategory.inclusion.obj Y.obj)
    (Functor.congr_obj topOrdinalIso.counit_eq X)

private theorem plusOrdinal_obj_fg :
    plusOrdinal.obj (f ≫ g) = WithInitial.of ⦋0⦌ := by
  rw [← Quiver.Path.loopPow_one (f ≫ g), plusOrdinal_obj_loopPow]
  rfl

private theorem precompF_map_zero_val {X : TopPreserving} (u : TopPreserving.mk 1 ⟶ X) :
    (toOrderHom (plusOrdinal.map (adjunction.homEquiv₁.symm
      (eqToHom topOrdinalIso_inv_mk_one.symm ≫ topOrdinalIso.inverse.map u)))
        ⟨0, by rw [plusOrdinal_obj_fg]; simp⟩).val =
      (toOrderHom (eqToHom (precompF_obj (TopPreserving.mk 1)).symm ≫
        precompF.map u ≫ eqToHom (precompF_obj X)) ⟨0, by simp⟩).val := by
  rw [Bicategory.Adjunction.homEquiv₁_symm_apply, adjunction_unit]
  simp only [Strict.leftUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, Functor.map_comp, eqToHom_map]
  rw [plusOrdinal_map_unit_whiskerRight]
  dsimp only [precompF, Functor.comp_map]
  rw [precomp_map]
  -- Normalize composite order maps and `eqToHom` transports across path/category wrappers.
  erw [toOrderHom_comp, toOrderHom_comp, toOrderHom_comp, toOrderHom_comp, toOrderHom_comp,
    toOrderHom_comp]
  simp only [OrderHom.comp_coe, Function.comp_apply]
  erw [toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_eqToHom,
    toOrderHom_eqToHom, toOrderHom_inclusion_map, toOrderHom_δ_apply]
  simp only [Fin.val_cast]
  congr 2

private theorem precompF_map_zero_inj (X : TopPreserving) :
    Function.Injective fun u : TopPreserving.mk 1 ⟶ X ↦
      toOrderHom (eqToHom (precompF_obj (TopPreserving.mk 1)).symm ≫
        precompF.map u ≫ eqToHom (precompF_obj X)) ⟨0, by simp⟩ := by
  intro u v huv
  have hval := congrArg Fin.val huv
  rw [← precompF_map_zero_val u, ← precompF_map_zero_val v] at hval
  have heq :
      plusOrdinal.map (adjunction.homEquiv₁.symm
        (eqToHom topOrdinalIso_inv_mk_one.symm ≫ topOrdinalIso.inverse.map u)) =
      plusOrdinal.map (adjunction.homEquiv₁.symm
        (eqToHom topOrdinalIso_inv_mk_one.symm ≫ topOrdinalIso.inverse.map v)) := by
    apply _root_.AugmentedSimplexCategory.hom_ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    -- `plusOrdinal.obj (f ≫ g)` has cardinality `1`, so every index equals `⟨0, _⟩`.
    have hi : i = ⟨0, by rw [plusOrdinal_obj_fg]; simp⟩ := by
      apply Fin.ext
      have hcard : (plusOrdinal.obj (f ≫ g)).card = 1 := by rw [plusOrdinal_obj_fg]; simp
      have := i.isLt
      omega
    rw [hi]
    exact hval
  have hcell := adjunction.homEquiv₁.symm.injective (plusOrdinal.map_injective heq)
  have hinv := (cancel_epi (eqToHom topOrdinalIso_inv_mk_one.symm)).1 hcell
  let : topOrdinalIso.inverse.Faithful := topOrdinalIso.toEquivalence.faithful_inverse
  exact topOrdinalIso.inverse.map_injective hinv

private theorem dualCell_whiskerLeft_unit_whiskerRight :
    dualCell ((g ◁ unit) ▷ (f ≫ g)) =
      eqToHom (by
        apply WalkingAdjunctionQuiver.length_injective
        exact (length_swapPath _).trans rfl) ≫
        ((f ◁ counit) ▷ (g ≫ (𝟙 plus ≫ f))) ≫
      eqToHom (by
        apply WalkingAdjunctionQuiver.length_injective
        exact ((length_swapPath _).trans rfl).symm) := by
  rw [dualCell_whiskerRight, dualCell_whiskerLeft, dualCell_unit]
  -- Unfold `swap` endpoints across right whiskering and `eqToHom`.
  erw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight,
    Bicategory.eqToHom_whiskerRight, Bicategory.eqToHom_whiskerRight]
  have hr : swapPath (f ≫ g) = g ≫ (𝟙 plus ≫ f) := by
    rw [swapPath_comp, swapPath_f, swapPath_g, Strict.id_comp]
    rfl
  apply eq_of_heq
  simp only [Category.assoc]
  -- Strip `eqToHom` transports around `swap` endpoints at default transparency.
  repeat
    first
    | erw [eqToHom_comp_heq_iff]
    | erw [comp_eqToHom_heq_iff]
    | erw [heq_eqToHom_comp_iff]
    | erw [heq_comp_eqToHom_iff]
    | erw [eqToHom_trans]
  -- Rewrite the right-whiskering factor `swapPath (f ≫ g)` to `g ≫ 𝟙 plus ≫ f`.
  exact congr_arg_heq (fun r : minus ⟶ minus ↦ (f ◁ counit) ▷ r) hr

private theorem adjoinBot_map_star_whiskerLeft_σ_zero :
    adjoinBot.map (.star ◁ forgetBot.map (BotPreserving.σ (0 : Fin 1))) ≍
      BotPreserving.σ (1 : Fin 2) := by
  have hm : (.star ◁ forgetBot.map (BotPreserving.σ (0 : Fin 1))) =
      _root_.AugmentedSimplexCategory.inclusion.map (_root_.SimplexCategory.σ (0 : Fin 1)) := by
    apply _root_.AugmentedSimplexCategory.hom_ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    have hc : (.star ⊗ forgetBot.obj (BotPreserving.mk 0)).card = 1 := rfl
    have ha := ((toOrderHom (.star ◁ forgetBot.map (BotPreserving.σ (0 : Fin 1)))) i).isLt
    have hb := ((toOrderHom (_root_.AugmentedSimplexCategory.inclusion.map
      (_root_.SimplexCategory.σ (0 : Fin 1)))) (Fin.cast rfl i)).isLt
    -- Normalize `toOrderHom` over `inclusion.map` and compare `Fin 1` values by `omega`.
    erw [toOrderHom_inclusion_map] at hb
    omega
  rw [hm]
  -- Unfold `inclusion.map` to `WithInitial.of.map` to match `adjoinBot_map_σ`.
  erw [adjoinBot_map_σ (0 : Fin 1)]
  rfl

private theorem botOrdinal_map_dual_unit :
    botOrdinal.map (dualCell ((g ◁ unit) ▷ (f ≫ g))) =
      eqToHom (by
        -- Normalize swapped endpoint types before `botOrdinal_obj_eq`.
        erw [botOrdinal_obj_eq]
        rfl) ≫
        BotPreserving.σ (1 : Fin 2) ≫
      eqToHom (by
        -- Normalize swapped endpoint types before `botOrdinal_obj_eq`.
        erw [botOrdinal_obj_eq]
        rfl) := by
  rw [dualCell_whiskerLeft_unit_whiskerRight]
  -- Normalize swapped endpoint types so `botOrdinal.map_comp` applies.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  erw [botOrdinal_map_whiskerRight_g_comp_comp_f (f ◁ counit) (𝟙 plus),
    botOrdinal_map_whiskerLeft_counit]
  apply eq_of_heq
  simp only [Category.assoc]
  -- Strip all outer `eqToHom` transports (including `swap` and `plusOrdinal.obj (𝟙 plus)`).
  repeat
    first
    | erw [eqToHom_comp_heq_iff]
    | erw [comp_eqToHom_heq_iff]
    | erw [heq_eqToHom_comp_iff]
  · have hp : ∀ X : AugmentedSimplexCategory, X = .star →
        adjoinBot.map (X ◁ forgetBot.map (BotPreserving.σ (0 : Fin 1))) ≍
          BotPreserving.σ (1 : Fin 2) := by
      rintro X rfl
      exact adjoinBot_map_star_whiskerLeft_σ_zero
    exact hp _ plusOrdinal_obj_id
  · rfl
  · rw [plusOrdinal_obj_id]
    -- Normalize swapped endpoints in `botOrdinal.obj` to match `BotPreserving.mk 1`.
    erw [botOrdinal_obj_eq, botOrdinal_obj_eq]
    rfl

private theorem topOrdinal_map_δ_one :
    topOrdinal.map ((g ◁ unit) ▷ (f ≫ g)) =
      eqToHom (by rw [topOrdinal_obj_eq]; rfl) ≫
        TopPreserving.δ (1 : Fin 2) ≫
      eqToHom (by rw [topOrdinal_obj_eq]; rfl) := by
  rw [topOrdinal_map, botOrdinal_map_dual_unit, botPreservingToTopPreservingOp.map_comp,
    botPreservingToTopPreservingOp.map_comp, eqToHom_map, eqToHom_map,
    unop_comp, unop_comp, eqToHom_unop, eqToHom_unop,
    botPreservingToTopPreservingOp_map_σ (1 : Fin 2)]
  apply eq_of_heq
  simp only [Category.assoc]
  -- Strip `eqToHom` transports around `swap` endpoints at default transparency.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

private theorem topOrdinalIso_inv_map_δ_one :
    topOrdinalIso.inverse.map (TopPreserving.δ (1 : Fin 2)) =
      eqToHom (topOrdinal_obj_bijective.injective (by
        have hc := Functor.congr_obj topOrdinalIso.counit_eq (TopPreserving.mk 1)
        -- Rewrite via `topOrdinalIso.counit_eq` and `topOrdinal_obj_eq`.
        erw [hc, topOrdinal_obj_eq]
        rfl)) ≫
        ((g ◁ unit) ▷ (f ≫ g)) ≫
      eqToHom (topOrdinal_obj_bijective.injective (by
        have hc := Functor.congr_obj topOrdinalIso.counit_eq (TopPreserving.mk 2)
        -- Rewrite via `topOrdinalIso.counit_eq` and `topOrdinal_obj_eq`.
        erw [hc, topOrdinal_obj_eq])) := by
  apply topOrdinal.map_injective
  have hc := Functor.congr_hom topOrdinalIso.counit_eq (TopPreserving.δ (1 : Fin 2))
  simp only [Functor.comp_map, Functor.id_map] at hc
  have hδ : topOrdinal.map (topOrdinalIso.inverse.map (TopPreserving.δ (1 : Fin 2))) ≍
      TopPreserving.δ (1 : Fin 2) :=
    (heq_of_eq hc).trans (by simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]; rfl)
  rw [topOrdinal.map_comp, topOrdinal.map_comp, eqToHom_map, eqToHom_map, topOrdinal_map_δ_one]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact hδ

private theorem precompF_map_δ_one_zero :
    toOrderHom (eqToHom (precompF_obj (TopPreserving.mk 1)).symm ≫
      precompF.map (TopPreserving.δ (1 : Fin 2)) ≫
        eqToHom (precompF_obj (TopPreserving.mk 2))) ⟨0, by simp⟩ =
      ⟨0, by simp⟩ := by
  have hf : f ◁ ((g ◁ unit) ▷ (f ≫ g)) =
      eqToHom (by simp) ≫ (((f ≫ g) ◁ unit) ▷ (f ≫ g)) ≫ eqToHom (by simp) := by
    simp only [Bicategory.whisker_assoc_symm, Bicategory.comp_whiskerLeft_symm,
      Bicategory.comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  dsimp only [precompF, Functor.comp_map]
  rw [precomp_map, topOrdinalIso_inv_map_δ_one, Bicategory.whiskerLeft_comp,
    Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_eqToHom, Bicategory.whiskerLeft_eqToHom,
    hf]
  -- Strip nested compositions and `eqToHom` transports around `plusOrdinal_map_whiskerLeft_unit`.
  erw [plusOrdinal.map_comp, plusOrdinal.map_comp, plusOrdinal.map_comp, plusOrdinal.map_comp,
    eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map,
    plusOrdinal_map_whiskerRight, plusOrdinal_map_whiskerLeft_unit]
  apply Fin.ext
  -- Normalize the `eqToHom` transports around `plusOrdinal.obj (f ≫ g) ◁ inclusion.map (δ 0)`.
  erw [toOrderHom_comp, toOrderHom_comp, toOrderHom_comp, toOrderHom_comp,
    toOrderHom_comp, toOrderHom_comp, toOrderHom_comp, toOrderHom_comp]
  simp only [OrderHom.comp_coe, Function.comp_apply]
  erw [toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_eqToHom,
    toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_eqToHom, toOrderHom_eqToHom]
  simp only [Fin.val_cast]
  have hleft (X : AugmentedSimplexCategory) (hX : X = WithInitial.of ⦋0⦌)
      (k : Fin (X ⊗ _root_.AugmentedSimplexCategory.inclusion.obj ⦋0⦌).card)
      (hk : k.val = 0) :
      (toOrderHom (X ◁ _root_.AugmentedSimplexCategory.inclusion.map
        (_root_.SimplexCategory.δ (0 : Fin 2))) k).val = 0 := by
    subst hX
    -- Expose `tensorHomOf (𝟙 ⦋0⦌) (δ 0)` behind `toOrderHom_of` across tensor dimensions.
    erw [toOrderHom_of (x := tensorObjOf ⦋0⦌ ⦋0⦌) (y := tensorObjOf ⦋0⦌ ⦋0 + 1⦌)]
    -- Unfold `WithInitial.down` of the whiskered simplex map to `tensorHomOf (𝟙 ⦋0⦌) (δ 0)`.
    change (Fin.cast (by rfl) ((tensorHomOf (𝟙 ⦋0⦌)
      (_root_.SimplexCategory.δ (0 : Fin 2))).toOrderHom (Fin.cast (by rfl) k))).val = 0
    have hzero : ∀ j : Fin (tensorObjOf ⦋0⦌ ⦋0⦌).len.succ, j.val = 0 →
        ((tensorHomOf (𝟙 ⦋0⦌) (_root_.SimplexCategory.δ (0 : Fin 2))).toOrderHom j).val = 0 := by
      intro j hj
      have hj0 : j = (((0 : Fin 1).castAdd 1).cast (Nat.succ_add 0 1)) :=
        Fin.ext (by simp [hj])
      rw [hj0, tensorHomOf_apply_castAdd]
      rfl
    rw [Fin.val_cast]
    -- Unfold `tensorObjOf` inside `Fin.cast` to match `Fin.val_cast` before applying `hk`.
    exact hzero _ (by erw [Fin.val_cast]; exact hk)
  exact hleft (plusOrdinal.obj (f ≫ g)) plusOrdinal_obj_fg _ (by simp)

private theorem precomp_f_comp_plusOrdinal_eq :
    precomp plus f ⋙ plusOrdinal =
      topOrdinal ⋙ wideSubcategoryInclusion preservesTop ⋙
        _root_.AugmentedSimplexCategory.inclusion := by
  have h := Functor.eq_wideSubcategoryInclusion_comp_inclusion_of_topPreserving precompF
    precompF_obj precompF_map_zero_inj
    (by rw [precompF_map_δ_one_zero]; exact Fin.mk_le_mk.mpr (Nat.zero_le _))
  have h' := congrArg (topOrdinal ⋙ ·) h
  dsimp only [precompF] at h'
  rw [← Functor.assoc, ← Functor.assoc] at h'
  -- Identify `topOrdinal` with `topOrdinalIso.functor` before cancelling via `unit_eq`.
  erw [← topOrdinalIso.unit_eq, Functor.id_comp] at h'
  exact h'

/-- Left whiskering fixes the bottom-preserving factor of endpoint gluing and
applies the top-preserving ordinal map to the other factor. -/
theorem plusOrdinal_map_whiskerLeft_mixed (p : plus ⟶ minus)
    {r s : minus ⟶ plus} (β : r ⟶ s) :
    plusOrdinal.map (p ◁ β) =
      eqToHom (plusOrdinal_obj_mixed_comp p r) ≫
        _root_.AugmentedSimplexCategory.inclusion.map
          (EndpointGluing.functor.map (topOrdinal.map β, 𝟙 (botOrdinal.obj p))) ≫
            eqToHom (plusOrdinal_obj_mixed_comp p s).symm := by
  obtain ⟨p', hp'⟩ := postcomp_f_obj_bijective.surjective p
  rw [postcomp_obj] at hp'
  subst hp'
  have hwhisk : (p' ≫ f) ◁ β =
      eqToHom (Strict.assoc p' f r) ≫ p' ◁ (f ◁ β) ≫ eqToHom (Strict.assoc p' f s).symm := by
    simp only [Bicategory.comp_whiskerLeft, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  have hfβ := Functor.congr_hom precomp_f_comp_plusOrdinal_eq β
  simp only [Functor.comp_map, precomp_map, wideSubcategoryInclusion.map] at hfβ
  have hgluing := Functor.congr_hom
    (wideSubcategoryInclusion_preservesTop_comp_tensorRight_eq_gluing
      (plusOrdinal.obj p')) (topOrdinal.map β)
  simp only [Functor.comp_map, wideSubcategoryInclusion.map,
    Functor.prod'_map, Functor.id_map, Functor.const_obj_map] at hgluing
  -- Unfold `(tensorRight _).map` to `_ ▷ plusOrdinal.obj p'` to rewrite the whiskered LHS.
  change _root_.AugmentedSimplexCategory.inclusion.map (topOrdinal.map β).hom ▷
    plusOrdinal.obj p' = _ at hgluing
  rw [hwhisk, plusOrdinal.map_comp, plusOrdinal.map_comp, eqToHom_map, eqToHom_map,
    plusOrdinal_map_whiskerLeft]
  -- Rewrite `plusOrdinal.map (f ◁ β)` at default transparency to match endpoint types.
  erw [hfβ]
  -- Unfold `TopPreserving` endpoints across right whiskering and `EndpointGluing`.
  erw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.eqToHom_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  -- Rewrite the `tensorRight` action at default transparency for `TopPreserving`.
  erw [hgluing]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_trans, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  have hbot : adjoinBot.obj (plusOrdinal.obj p') = botOrdinal.obj (p' ≫ f) :=
    (botOrdinal_obj_comp_f p').symm
  exact congr_arg_heq
    (fun Z : BotPreserving ↦ _root_.AugmentedSimplexCategory.inclusion.map
      (EndpointGluing.functor.map (Prod.mkHom (topOrdinal.map β) (𝟙 Z)))) hbot

/-- The ordinal interpretations intertwine precomposition by any
positive-to-negative path with endpoint gluing by its bottom ordinal. -/
theorem precomp_comp_plusOrdinal_mixed (p : plus ⟶ minus) :
    precomp plus p ⋙ plusOrdinal =
      topOrdinal ⋙
        (𝟭 TopPreserving).prod' ((Functor.const TopPreserving).obj (botOrdinal.obj p)) ⋙
          EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext (fun r ↦ plusOrdinal_obj_mixed_comp p r) ?_
  intro r s β
  exact plusOrdinal_map_whiskerLeft_mixed p β

/-- Horizontal pasting of mixed cells into positive endopaths is endpoint gluing
in reversed factor order. Both cells and all four mixed boundary paths are arbitrary. -/
theorem plusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed
    {p q : plus ⟶ minus} {r s : minus ⟶ plus} (α : p ⟶ q) (β : r ⟶ s) :
    plusOrdinal.map (α ▷ r ≫ q ◁ β) =
      eqToHom (plusOrdinal_obj_mixed_comp p r) ≫
        _root_.AugmentedSimplexCategory.inclusion.map
          (EndpointGluing.functor.map (topOrdinal.map β, botOrdinal.map α)) ≫
            eqToHom (plusOrdinal_obj_mixed_comp q s).symm := by
  rw [Functor.map_comp, plusOrdinal_map_whiskerRight_mixed, plusOrdinal_map_whiskerLeft_mixed]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp]
  simp only [prod_comp, Category.id_comp, Category.comp_id]

/-- The two-variable horizontal composition functor from the two mixed hom-categories
to positive endopaths is intertwined with endpoint gluing. The swap records
diagrammatic factor order. -/
theorem uncurry_precomposing_comp_plusOrdinal_mixed :
    Functor.uncurry.obj (precomposing plus minus plus) ⋙ plusOrdinal =
      (botOrdinal.prod topOrdinal) ⋙
        CategoryTheory.Prod.swap _ _ ⋙
          EndpointGluing.functor ⋙ _root_.AugmentedSimplexCategory.inclusion := by
  refine CategoryTheory.Functor.ext (fun X ↦ plusOrdinal_obj_mixed_comp X.1 X.2) ?_
  intro X Y α
  exact plusOrdinal_map_whiskerRight_comp_whiskerLeft_mixed α.1 α.2

end TauCeti.WalkingAdjunction
