/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal
public import TauCeti.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Faithful
import TauCeti.CategoryTheory.EqToHom

/-!
# Bottom-preserving ordinal maps from mixed walking-adjunction cells

Evaluate the finite-ordinal interpretation of a path from `plus` to `minus` at
the empty ordinal. The result lies in the category of bottom-preserving simplex
maps. The path `(fg)ⁿf` gives `[n]`, and this is a bijection on objects.

The functor `botOrdinal` supplies the cells-to-ordinals direction of the mixed
hom-category comparison. Appending `f` to a positive endopath corresponds to
adjoining a bottom vertex; appending `g` to a mixed path forgets bottom
preservation. The corresponding cell formulas describe these two whiskerings, and whiskering
the counit by a mixed path gives the counit of the bottom-vertex adjunction. Adjunction
transposition agrees with transposition of the interpreted ordinal maps.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse the finite-ordinal interpretation of the specified generating adjunction,
including Mathlib's conversion of ordinary adjunctions to `Cat` by Joël Riou.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Simplicial
open TauCeti.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Interpret a mixed path by evaluating its finite-ordinal functor at the empty
ordinal. Its object map is exposed to index the interpreted cells. -/
@[expose]
def botOrdinal : (plus ⟶ minus) ⥤ BotPreserving where
  obj p := (ordinalInterpretation.map p).toFunctor.obj .star
  map α := (ordinalInterpretation.map₂ α).toNatTrans.app .star
  map_id p := by
    rw [ordinalInterpretation.map₂_id]
    exact Cat.Hom₂.id_app _ _
  map_comp α β := by
    rw [ordinalInterpretation.map₂_comp]
    exact Cat.Hom₂.comp_app _ _ _

/-- The mixed ordinal is the interpreted path functor evaluated at the empty ordinal. -/
theorem botOrdinal_obj (p : plus ⟶ minus) :
    botOrdinal.obj p = (ordinalInterpretation.map p).toFunctor.obj .star := (rfl)

/-- The mixed ordinal map is the interpreted cell evaluated at the empty ordinal. -/
theorem botOrdinal_map {p q : plus ⟶ minus} (α : p ⟶ q) :
    botOrdinal.map α = (ordinalInterpretation.map₂ α).toNatTrans.app .star := (rfl)

/-- Appending the left adjoint freely adjoins a bottom vertex. -/
theorem botOrdinal_obj_comp_f (p : plus ⟶ plus) :
    botOrdinal.obj (p ≫ f) = adjoinBot.obj (plusOrdinal.obj p) := by
  rw [botOrdinal_obj, ordinalInterpretation.map_comp]
  refine (Cat.Hom.comp_obj (ordinalInterpretation.map p)
    (ordinalInterpretation.map f) .star).trans ?_
  rw [ordinalInterpretation_map_f, plusOrdinal_obj]
  rfl

/-- Appending the right adjoint forgets bottom preservation. -/
theorem plusOrdinal_obj_comp_g (p : plus ⟶ minus) :
    plusOrdinal.obj (p ≫ g) = forgetBot.obj (botOrdinal.obj p) := by
  rw [plusOrdinal_obj, ordinalInterpretation.map_comp]
  refine (Cat.Hom.comp_obj (ordinalInterpretation.map p)
    (ordinalInterpretation.map g) .star).trans ?_
  rw [ordinalInterpretation_map_g, botOrdinal_obj]
  rfl

/-- The path with `n` alternating pairs followed by `f` gives the ordinal `[n]`. -/
@[simp]
theorem botOrdinal_obj_loopPow_comp_f (n : ℕ) :
    botOrdinal.obj ((f ≫ g).loopPow n ≫ f) = BotPreserving.mk n := by
  rw [botOrdinal_obj_comp_f, plusOrdinal_obj_loopPow,
    _root_.AugmentedSimplexCategory.adjoinBot_obj, card_ofCard]

/-- The generating left adjoint gives the one-vertex ordinal. -/
@[simp]
theorem botOrdinal_obj_f : botOrdinal.obj f = BotPreserving.mk 0 := by
  have h0 : (f ≫ g).loopPow 0 ≫ f = f := by
    rw [Quiver.Path.loopPow_zero]
    exact Strict.id_comp f
  exact (congrArg botOrdinal.obj h0).symm.trans (botOrdinal_obj_loopPow_comp_f 0)

/-- The ordinal dimension of a mixed path is its number of alternating pairs. -/
theorem botOrdinal_obj_eq (p : plus ⟶ minus) :
    botOrdinal.obj p = BotPreserving.mk (p.length / 2) := by
  have hp : (f ≫ g).loopPow (p.length / 2) ≫ f = p := by
    apply WalkingAdjunctionQuiver.length_injective
    have hodd : p.length % 2 = 1 := p.walkingAdjunction_length_mod_two
    rw [length_comp, length_fg_loopPow, length_f]
    omega
  conv_lhs => rw [← hp]
  exact botOrdinal_obj_loopPow_comp_f _

/-- A path from plus to minus of length `2 * n + 1` represents the bottom ordinal `[n]`. -/
theorem botOrdinal_obj_eq_of_length {p : plus ⟶ minus} {n : ℕ}
    (h : p.length = 2 * n + 1) : botOrdinal.obj p = BotPreserving.mk n := by
  rw [botOrdinal_obj_eq, h]
  congr 1
  omega

/-- Interpreting the alternating path indexed by an ordinal recovers that ordinal. -/
theorem botOrdinal_obj_loopPow_comp_f_obj (X : BotPreserving) :
    botOrdinal.obj ((f ≫ g).loopPow X.obj.len ≫ f) = X := by
  rw [botOrdinal_obj_loopPow_comp_f]

/-- Mixed paths correspond bijectively to the nonempty ordinals, including `[0]`. -/
theorem botOrdinal_obj_bijective : Function.Bijective botOrdinal.obj := by
  constructor
  · intro p q h
    have hlen := congrArg (fun X : BotPreserving ↦ X.obj.len) h
    rw [botOrdinal_obj_eq, botOrdinal_obj_eq] at hlen
    apply (WalkingAdjunctionQuiver.pathEquiv _ _).injective
    exact p.walkingAdjunction_pathEquiv_apply.trans
      (hlen.trans q.walkingAdjunction_pathEquiv_apply.symm)
  · intro X
    exact ⟨_, botOrdinal_obj_loopPow_comp_f_obj X⟩

/-- The alternating path indexed by the dimension of its mixed ordinal is the original path. -/
@[simp]
theorem loopPow_comp_f_botOrdinal_obj (p : plus ⟶ minus) :
    (f ≫ g).loopPow (botOrdinal.obj p).obj.len ≫ f = p := by
  apply botOrdinal_obj_bijective.injective
  exact botOrdinal_obj_loopPow_comp_f_obj _

/-- Every path from plus to minus starts with `f` followed by negative loops. -/
theorem eq_f_comp_gf_loopPow (p : plus ⟶ minus) :
    p = f ≫ (g ≫ f).loopPow (botOrdinal.obj p).obj.len := by
  rw [f_comp_gf_loopPow, loopPow_comp_f_botOrdinal_obj]

/-- Whiskering a positive cell by `f` freely adjoins a bottom vertex to its ordinal map. -/
theorem botOrdinal_map_whiskerRight_f {p q : plus ⟶ plus} (α : p ⟶ q) :
    botOrdinal.map (α ▷ f) = eqToHom (botOrdinal_obj_comp_f p) ≫
      adjoinBot.map (plusOrdinal.map α) ≫ eqToHom (botOrdinal_obj_comp_f q).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [botOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α f adjoinBot
    (congrArg Cat.Hom.toFunctor ordinalInterpretation_map_f) .star

/-- Whiskering a mixed cell by `g` forgets bottom preservation of its ordinal map. -/
theorem plusOrdinal_map_whiskerRight_g {p q : plus ⟶ minus} (α : p ⟶ q) :
    plusOrdinal.map (α ▷ g) = eqToHom (plusOrdinal_obj_comp_g p) ≫
      forgetBot.map (botOrdinal.map α) ≫ eqToHom (plusOrdinal_obj_comp_g q).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [plusOrdinal_map]
  exact ordinalInterpretation.map₂_whiskerRight_app_heq α g forgetBot
    (congrArg Cat.Hom.toFunctor ordinalInterpretation_map_g) .star

/-- Appending the comonad `g ≫ f` forgets bottom preservation and adjoins a new bottom
vertex. -/
theorem botOrdinal_obj_comp_g_comp_f (q : plus ⟶ minus) :
    botOrdinal.obj (q ≫ g ≫ f) = adjoinBot.obj (forgetBot.obj (botOrdinal.obj q)) := by
  rw [← Category.assoc, botOrdinal_obj_comp_f, plusOrdinal_obj_comp_g]

/-- Whiskering the counit by a mixed path is the counit of the bottom-vertex adjunction at its
ordinal. -/
theorem botOrdinal_map_whiskerLeft_counit_eq_counit_app (q : plus ⟶ minus) :
    botOrdinal.map (q ◁ counit) = eqToHom (botOrdinal_obj_comp_g_comp_f q) ≫
      adjoinBotAdjunction.counit.app (botOrdinal.obj q) ≫
        eqToHom (congrArg botOrdinal.obj (Category.comp_id q)).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [botOrdinal_map, ← ordinalInterpretation_map₂_counit_app]
  exact ordinalInterpretation.map₂_whiskerLeft_app_heq q counit .star

/-- Interpreting an adjunction transpose is transposition across the adjunction
adjoining a bottom vertex. The transports identify the interpreted free and
forgetful boundaries. -/
theorem plusOrdinal_map_homEquiv₂ {p : plus ⟶ plus} {q : plus ⟶ minus}
    (α : p ≫ f ⟶ q) :
    plusOrdinal.map (adjunction.homEquiv₂ α) =
      adjoinBotAdjunction.homEquiv (plusOrdinal.obj p) (botOrdinal.obj q)
        (eqToHom (botOrdinal_obj_comp_f p).symm ≫ botOrdinal.map α) ≫
          eqToHom (plusOrdinal_obj_comp_g q).symm := by
  rw [Bicategory.Adjunction.homEquiv₂_apply, adjunction_unit,
    CategoryTheory.Adjunction.homEquiv_unit]
  simp only [Strict.rightUnitor_eqToIso, Strict.associator_eqToIso,
    eqToIso.inv, Functor.map_comp, eqToHom_map, plusOrdinal_map_whiskerRight_g]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_comp_heq_iff]
  have hunit : HEq (plusOrdinal.map (p ◁ unit))
      (adjoinBotAdjunction.unit.app (plusOrdinal.obj p)) := by
    rw [plusOrdinal_map]
    refine (ordinalInterpretation.map₂_whiskerLeft_app_heq p unit .star).trans ?_
    exact heq_of_eq (ordinalInterpretation_map₂_unit_app (plusOrdinal.obj p))
  have hα : HEq
      (eqToHom (congrArg plusOrdinal.obj (Strict.assoc p f g).symm) ≫
        eqToHom (plusOrdinal_obj_comp_g (p ≫ f)) ≫
        forgetBot.map (botOrdinal.map α) ≫ eqToHom (plusOrdinal_obj_comp_g q).symm)
      (forgetBot.map (eqToHom (botOrdinal_obj_comp_f p).symm ≫ botOrdinal.map α) ≫
        eqToHom (plusOrdinal_obj_comp_g q).symm) := by
    rw [Functor.map_comp, eqToHom_map]
    simp only [Category.assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
      heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
    rfl
  exact heq_comp (congrArg plusOrdinal.obj (Strict.comp_id p))
    ((congrArg plusOrdinal.obj (Strict.assoc p f g).symm).trans
      ((plusOrdinal_obj_comp_g (p ≫ f)).trans (congrArg forgetBot.obj (botOrdinal_obj_comp_f p))))
    (plusOrdinal_obj_comp_g q) hunit hα

/-- Appending `g` and interpreting the resulting positive cell agrees with
interpreting the mixed cell and forgetting bottom preservation, on full functors. -/
theorem postcomp_g_comp_plusOrdinal :
    postcomp plus g ⋙ plusOrdinal = botOrdinal ⋙ forgetBot := by
  refine CategoryTheory.Functor.ext plusOrdinal_obj_comp_g ?_
  intro p q α
  exact plusOrdinal_map_whiskerRight_g α

/-- The unit whiskered by `f` inserts a vertex above the bottom vertex. -/
@[simp]
theorem botOrdinal_map_unit_whiskerRight :
    botOrdinal.map (unit ▷ f) = BotPreserving.δ (0 : Fin 1) := by
  apply BotPreserving.hom_ext'
  ext i : 2
  have hlen : (botOrdinal.obj (𝟙 plus ≫ f)).obj.len = 0 := by
    rw [Strict.id_comp, botOrdinal_obj_f]
  have hi : i = (0 : Fin ((botOrdinal.obj (𝟙 plus ≫ f)).obj.len + 1)) :=
    Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlen)))
  subst hi
  exact (BotPreserving.hom_toOrderHom_zero _).trans (BotPreserving.hom_toOrderHom_zero _).symm

/-- Whiskering the counit by `f` collapses the two vertices to the bottom vertex. -/
@[simp]
theorem botOrdinal_map_whiskerLeft_counit :
    botOrdinal.map (f ◁ counit) = BotPreserving.σ (0 : Fin 1) := by
  apply BotPreserving.hom_ext'
  ext i : 2
  have hlen : (botOrdinal.obj (f ≫ 𝟙 minus)).obj.len = 0 := by
    rw [Strict.comp_id, botOrdinal_obj_f]
  have h1 := ((botOrdinal.map (f ◁ counit)).hom.toOrderHom i).isLt
  have h2 := ((BotPreserving.σ (0 : Fin 1)).hom.toOrderHom i).isLt
  exact Fin.ext ((Nat.lt_one_iff.mp (lt_of_lt_of_eq h1 (congrArg (· + 1) hlen))).trans
    (Nat.lt_one_iff.mp h2).symm)

/-- Under `botOrdinal`, `unit ▷ f` is the map `[0] ⟶ [1]` sending `0` to `0`. -/
theorem botOrdinal_map_unit_whiskerRight_apply :
    (botOrdinal.map (unit ▷ f)).hom.toOrderHom (0 : Fin 1) = (0 : Fin 2) := by
  rw [botOrdinal_map_unit_whiskerRight]
  exact BotPreserving.hom_toOrderHom_zero _

/-- Composing the interpreted `unit ▷ f` with `f ◁ counit` gives the identity on `[0]`. -/
theorem botOrdinal_map_unit_whiskerRight_comp_whiskerLeft_counit :
    botOrdinal.map (unit ▷ f) ≫ eqToHom (by rw [Strict.assoc]) ≫
        botOrdinal.map (f ◁ counit) =
      𝟙 (BotPreserving.mk 0) := by
  apply BotPreserving.hom_ext'
  ext i : 2
  have hlen : (botOrdinal.obj (f ≫ 𝟙 minus)).obj.len = 0 := by
    rw [Strict.comp_id, botOrdinal_obj_f]
  have h1 := ((botOrdinal.map (unit ▷ f) ≫ eqToHom (by rw [Strict.assoc]) ≫
    botOrdinal.map (f ◁ counit)).hom.toOrderHom i).isLt
  have h2 := ((𝟙 (BotPreserving.mk 0) : BotPreserving.mk 0 ⟶ BotPreserving.mk 0).hom.toOrderHom
    i).isLt
  exact Fin.ext ((Nat.lt_one_iff.mp (lt_of_lt_of_eq h1 (congrArg (· + 1) hlen))).trans
    (Nat.lt_one_iff.mp h2).symm)

private theorem botOrdinal_map_whiskerRight_heq
    {a : WalkingAdjunction} {p q : plus ⟶ a} (α : p ⟶ q)
    {r : a ⟶ minus} {r' : a ⟶ plus} (hr : r ≫ g = r')
    {X Y : BotPreserving} {β : X ⟶ Y}
    (hX : botOrdinal.obj (p ≫ r) = X) (hY : botOrdinal.obj (q ≫ r) = Y)
    (hplus : plusOrdinal.map (α ▷ r') ≍ forgetBot.map β) :
    botOrdinal.map (α ▷ r) ≍ β := by
  refine (conj_eqToHom_iff_heq _ _ hX hY).mp ?_
  apply forgetBot.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  have hg := heq_of_eq (plusOrdinal_map_whiskerRight_g (α ▷ r))
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff] at hg
  have hassoc : (α ▷ r) ▷ g ≍ α ▷ r' := by
    rw [Bicategory.whiskerRight_comp_symm]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact congr_arg_heq (fun s ↦ α ▷ s) hr
  have hmap := plusOrdinal.map_heq (by rw [Strict.assoc, hr]) (by rw [Strict.assoc, hr]) hassoc
  exact hg.symm.trans (hmap.trans hplus)

/-- The source boundary of a doubly whiskered unit under `botOrdinal`. -/
theorem botOrdinal_obj_unit_whiskered_src (a b : ℕ) :
    botOrdinal.obj (((f ≫ g).loopPow a ≫ 𝟙 plus) ≫ ((f ≫ g).loopPow b ≫ f)) =
      BotPreserving.mk (a + b) := by
  apply botOrdinal_obj_eq_of_length
  simp only [length_comp, length_id, length_f, length_fg_loopPow]
  omega

/-- The target boundary of a doubly whiskered unit under `botOrdinal`. -/
theorem botOrdinal_obj_unit_whiskered_tgt (a b : ℕ) :
    botOrdinal.obj (((f ≫ g).loopPow a ≫ (f ≫ g)) ≫ ((f ≫ g).loopPow b ≫ f)) =
      BotPreserving.mk (a + b + 1) := by
  apply botOrdinal_obj_eq_of_length
  simp only [length_comp, length_f, length_g, length_fg_loopPow]
  omega

/-- The source boundary of a doubly whiskered counit under `botOrdinal`. -/
theorem botOrdinal_obj_counit_whiskered_src (a b : ℕ) :
    botOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ (g ≫ f)) ≫ (g ≫ f).loopPow b) =
      BotPreserving.mk (a + b + 1) := by
  apply botOrdinal_obj_eq_of_length
  simp only [length_comp, length_f, length_g, length_fg_loopPow, length_gf_loopPow]
  omega

/-- The target boundary of a doubly whiskered counit under `botOrdinal`. -/
theorem botOrdinal_obj_counit_whiskered_tgt (a b : ℕ) :
    botOrdinal.obj ((((f ≫ g).loopPow a ≫ f) ≫ 𝟙 minus) ≫ (g ≫ f).loopPow b) =
      BotPreserving.mk (a + b) := by
  apply botOrdinal_obj_eq_of_length
  simp only [length_comp, length_id, length_f, length_fg_loopPow, length_gf_loopPow]
  omega

/-- Any doubly whiskered generating unit into `plus ⟶ minus` acts under `botOrdinal`
as the corresponding bottom-preserving coface map. -/
theorem botOrdinal_map_unit_whiskered (a b : ℕ) :
    botOrdinal.map (((f ≫ g).loopPow a ◁ unit) ▷ ((f ≫ g).loopPow b ≫ f)) ≍
      BotPreserving.δ (n := a + b) ⟨b, by omega⟩ := by
  refine botOrdinal_map_whiskerRight_heq _ (fg_loopPow_comp_f_comp_g b) ?_ ?_ ?_
  · rw [Strict.comp_id, fg_loopPow_comp_fg_loopPow_comp_f, botOrdinal_obj_loopPow_comp_f]
  · rw [loopPow_comp_self, fg_loopPow_comp_fg_loopPow_comp_f, botOrdinal_obj_loopPow_comp_f]
    congr 1; omega
  · refine (plusOrdinal_map_unit_whiskered (n := a) (m := b + 1) (k := a + b) (by omega)).trans ?_
    exact heq_of_eq (by rw [forgetBot_map_δ, Fin.succ_mk])

/-- Any doubly whiskered generating counit into `plus ⟶ minus` acts under `botOrdinal`
as the corresponding bottom-preserving codegeneracy map. -/
theorem botOrdinal_map_counit_whiskered (a b : ℕ) :
    botOrdinal.map ((((f ≫ g).loopPow a ≫ f) ◁ counit) ▷ (g ≫ f).loopPow b) ≍
      BotPreserving.σ (n := a + b) ⟨b, by omega⟩ := by
  refine botOrdinal_map_whiskerRight_heq _ (gf_loopPow_comp_g b) ?_ ?_ ?_
  · rw [fg_loopPow_comp_f_comp_gf, fg_loopPow_comp_f_comp_gf_loopPow, botOrdinal_obj_loopPow_comp_f]
    congr 1; omega
  · rw [Strict.comp_id, fg_loopPow_comp_f_comp_gf_loopPow, botOrdinal_obj_loopPow_comp_f]
  · refine (plusOrdinal_map_counit_whiskered a b).trans ?_
    exact heq_of_eq (forgetBot_map_σ ⟨b, by omega⟩).symm

end TauCeti.WalkingAdjunction
