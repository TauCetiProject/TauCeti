/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Kleisli
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Monad.Kleisli
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.BotOrdinal
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.Kleisli

/-!
# The mixed positive-to-negative hom-category as bottom-preserving simplex maps

Composing the Kleisli presentation of bottom-preserving simplex maps, the
lifted monad comparison for positive simplex realization, and the Kleisli
presentation of the mixed hom-category yields a strict isomorphism of categories
`botSimplexIso : IsoCat BotPreserving (plus ⟶ minus)`. Its forward functor
`botSimplex` sends `[n]` to `(fg)ⁿf`, and in particular `[0]` to `f`, while
its strict inverse coincides with the concrete finite-ordinal interpretation
`botOrdinal`.

Precomposing `botSimplex` with freely adjoining a bottom vertex agrees with
positive simplex realization followed by postcomposition with `f`; postcomposing
with `g` agrees with forgetting bottom preservation followed by positive simplex
realization. Evaluating on the generators `BotPreserving.δ 0` and
`BotPreserving.σ 0` recovers `unit ▷ f` and `f ◁ counit`, whose composite is
the identity cell on `f`.

This file builds on Fernando Chu's strict category isomorphism API `IsoCat` and
Wojciech Nawrocki and Bhavik Mehta's Kleisli construction in Mathlib.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Simplicial
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-- Strict isomorphism of categories between bottom-preserving simplex maps and
the positive-to-negative hom-category of the walking adjunction. -/
def botSimplexIso : IsoCat BotPreserving (plus ⟶ minus) :=
  botKleisliIso.symm.trans (plusSimplexKleisliIso.trans mixedKleisliIso)

/-- Realize bottom-preserving simplex maps as cells from `plus` to `minus` in
the walking adjunction. -/
def botSimplex : BotPreserving ⥤ (plus ⟶ minus) :=
  botSimplexIso.functor

@[simp]
theorem botSimplexIso_functor : botSimplexIso.functor = botSimplex := (rfl)

/-- Every mixed path and cell from `plus` to `minus` comes uniquely from a
bottom-preserving simplex object and map. -/
instance : botSimplex.IsIso :=
  botSimplexIso.isIso_functor

/-- Realizing a freely bottom-adjoined ordinal gives the realized positive path
followed by the generating left adjoint. -/
theorem botSimplex_obj_adjoinBot (X : AugmentedSimplexCategory) :
    botSimplex.obj (adjoinBot.obj X) = plusSimplex.obj X ≫ f := by
  dsimp only [botSimplex, botSimplexIso, IsoCat.trans_functor, IsoCat.symm_functor,
    Functor.comp_obj]
  rw [botKleisliIso_inverse_obj_adjoinBot, plusSimplexKleisliIso_functor]
  -- Reduce the Kleisli objects through the exposed realization and comparison formulas.
  erw [mixedKleisliIso_functor, Adjunction.kleisliComparison_obj, plusSimplexKleisli_obj_of]
  -- `Kleisli.of_mk` and `(adjunction.postcomp plus).L` reduce `postcomp plus f` definitionally.
  rfl

/-- The ordinal `[n]` realizes to `(fg)ⁿf`. -/
@[simp]
theorem botSimplex_obj_mk (n : ℕ) :
    botSimplex.obj (BotPreserving.mk n) = (f ≫ g).loopPow n ≫ f := by
  have h := botSimplex_obj_adjoinBot (ofCard n)
  rw [adjoinBot_obj, card_ofCard, plusSimplex_obj_ofCard] at h
  exact h

/-- The one-vertex ordinal `[0]` realizes to the generating left adjoint `f`. -/
theorem botSimplex_obj_zero : botSimplex.obj (BotPreserving.mk 0) = f := by
  rw [botSimplex_obj_mk]
  -- `loopPow 0` is the empty path `𝟙 plus`.
  erw [Quiver.Path.loopPow_zero, Strict.id_comp]

/-- The path length of a realized bottom-preserving ordinal is `2 * n + 1`. -/
@[simp]
theorem length_botSimplex_obj (X : BotPreserving) :
    (botSimplex.obj X).length = 2 * X.obj.len + 1 := by
  obtain ⟨⟨n⟩⟩ := X
  rw [botSimplex_obj_mk]
  have hfg : (f ≫ g).length = 2 := rfl
  -- Unfold the free-path composition wrapper before applying path length formulas.
  erw [Quiver.Path.length_comp, Quiver.Path.length_loopPow, hfg, length_f]
  dsimp only
  omega

/-- Realization of bottom-preserving ordinals is bijective on objects. -/
theorem botSimplex_obj_bijective : Function.Bijective botSimplex.obj :=
  botSimplexIso.isIso_functor.bijective_obj

/-- Adjoining a bottom vertex before mixed realization agrees with positive
realization followed by postcomposition with `f`, as an equality of functors. -/
theorem adjoinBot_comp_botSimplex :
    adjoinBot ⋙ botSimplex = plusSimplex ⋙ postcomp plus f := by
  calc
    adjoinBot ⋙ botSimplex
      = (Kleisli.Adjunction.toKleisli adjoinBotAdjunction.toMonad ⋙
          botKleisliIso.functor) ⋙ (botKleisliIso.inverse ⋙
          plusSimplexKleisli ⋙ mixedKleisliIso.functor) := by
          rw [botKleisliIso_functor, adjoinBotAdjunction.toKleisli_comp_kleisliComparison]
          dsimp only [botSimplex, botSimplexIso, IsoCat.trans_functor, IsoCat.symm_functor]
          rw [plusSimplexKleisliIso_functor]
    _ = Kleisli.Adjunction.toKleisli adjoinBotAdjunction.toMonad ⋙
          (botKleisliIso.functor ⋙ botKleisliIso.inverse) ⋙
          plusSimplexKleisli ⋙ mixedKleisliIso.functor := by
          simp only [Functor.assoc]
    _ = (Kleisli.Adjunction.toKleisli adjoinBotAdjunction.toMonad ⋙
          plusSimplexKleisli) ⋙ mixedKleisliIso.functor := by
          rw [← botKleisliIso.unit_eq, Functor.id_comp, Functor.assoc]
    _ = plusSimplex ⋙ (Kleisli.Adjunction.toKleisli (adjunction.postcomp plus).toMonad ⋙
          mixedKleisliIso.functor) := by
          rw [toKleisli_comp_plusSimplexKleisli, Functor.assoc]
    _ = plusSimplex ⋙ postcomp plus f := by
          rw [mixedKleisliIso_functor,
            (adjunction.postcomp plus).toKleisli_comp_kleisliComparison]

/-- Realizing an adjoined bottom map is right whiskering the realized augmented
map by `f`, with explicit boundary transports. -/
theorem botSimplex_map_adjoinBot {X Y : AugmentedSimplexCategory} (α : X ⟶ Y) :
    botSimplex.map (adjoinBot.map α) =
      eqToHom (botSimplex_obj_adjoinBot X) ≫ plusSimplex.map α ▷ f ≫
        eqToHom (botSimplex_obj_adjoinBot Y).symm := by
  apply eq_of_heq
  refine HEq.trans (heq_of_eq (Functor.congr_hom adjoinBot_comp_botSimplex α)) ?_
  simp only [Functor.comp_map, postcomp_map]
  -- Strip the boundary `eqToHom` transports across `Bicategory.postcomp_obj`.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

/-- Appending the generating right adjoint after mixed realization agrees with
forgetting bottom preservation and then realizing, as an equality of functors. -/
theorem botSimplex_comp_postcomp_g :
    botSimplex ⋙ postcomp plus g = forgetBot ⋙ plusSimplex := by
  apply botKleisliIso.functor_comp_injective
  have hl : botKleisliIso.functor ⋙ botSimplex ⋙ postcomp plus g =
      plusSimplexKleisli ⋙ (mixedKleisliIso.functor ⋙ postcomp plus g) := by
    calc
      botKleisliIso.functor ⋙ botSimplex ⋙ postcomp plus g
        = ((botKleisliIso.functor ⋙ botKleisliIso.inverse) ⋙
            plusSimplexKleisliIso.functor ⋙ mixedKleisliIso.functor) ⋙ postcomp plus g := by
            dsimp only [botSimplex, botSimplexIso, IsoCat.trans_functor, IsoCat.symm_functor]
            simp only [Functor.assoc]
      _ = plusSimplexKleisli ⋙ (mixedKleisliIso.functor ⋙ postcomp plus g) := by
            rw [plusSimplexKleisliIso_functor, ← botKleisliIso.unit_eq,
              Functor.id_comp, Functor.assoc]
  rw [hl, mixedKleisliIso_functor,
    (adjunction.postcomp plus).kleisliComparison_comp_right,
    ← Functor.assoc, botKleisliIso_functor,
    adjoinBotAdjunction.kleisliComparison_comp_right]
  exact plusSimplexKleisli_comp_fromKleisli

/-- Whiskering a realized mixed cell on the right by `g` realizes the underlying
augmented simplex map, with explicit boundary transports. -/
theorem whiskerRight_botSimplex_map_g {X Y : BotPreserving} (α : X ⟶ Y) :
    botSimplex.map α ▷ g =
      eqToHom (Functor.congr_obj botSimplex_comp_postcomp_g X) ≫
        plusSimplex.map (forgetBot.map α) ≫
          eqToHom (Functor.congr_obj botSimplex_comp_postcomp_g Y).symm := by
  apply eq_of_heq
  refine HEq.trans (heq_of_eq (Functor.congr_hom botSimplex_comp_postcomp_g α)) ?_
  simp only [Functor.comp_map]
  -- Strip the boundary `eqToHom` transports across `Bicategory.postcomp_obj`.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

/-- Realizing a map between freely bottom-adjoined ordinals computes as the
bicategorical adjunction transpose of its realized restriction. -/
theorem botSimplex_map_adjoinBot_obj {X Y : AugmentedSimplexCategory}
    (α : adjoinBot.obj X ⟶ adjoinBot.obj Y) :
    botSimplex.map α =
      eqToHom (botSimplex_obj_adjoinBot X) ≫
        (adjunction.homEquiv₂).symm
          (plusSimplex.map (adjoinBotAdjunction.homEquiv X (adjoinBot.obj Y) α) ≫
            eqToHom (plusSimplex_obj_adjoinBot Y)) ≫
        eqToHom (botSimplex_obj_adjoinBot Y).symm := by
  have hobj : (plusSimplexKleisli.map (⟨adjoinBotAdjunction.homEquiv X (adjoinBot.obj Y) α⟩ :
      Kleisli.mk adjoinBotAdjunction.toMonad X ⟶ Kleisli.mk _ Y)).of =
      plusSimplex.map (adjoinBotAdjunction.homEquiv X (adjoinBot.obj Y) α) ≫
        eqToHom (plusSimplex_obj_adjoinBot Y) :=
    plusSimplexKleisli_map_of _
  apply eq_of_heq
  dsimp only [botSimplex, botSimplexIso, IsoCat.trans_functor, IsoCat.symm_functor,
    Functor.comp_map]
  rw [botKleisliIso_inverse_map]
  simp only [Functor.map_comp, eqToHom_map]
  -- Strip the outer boundary transports before rewriting `plusSimplexKleisliIso`
  -- and `mixedKleisliIso`.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [plusSimplexKleisliIso_functor, mixedKleisliIso_functor_map, hobj]
  -- `Bicategory.Adjunction.homEquiv₂` and `eqToHom` target endpoints agree definitionally.
  exact HEq.rfl

/-- At `[0]`, the initial coface `BotPreserving.δ 0 : [0] ⟶ [1]` realizes to `unit ▷ f`. -/
theorem botSimplex_map_δ_zero_zero :
    botSimplex.map (BotPreserving.δ (0 : Fin 1)) =
      eqToHom (by rw [botSimplex_obj_zero]; exact (Strict.id_comp f).symm) ≫
        (unit ▷ f) ≫ eqToHom (by rw [botSimplex_obj_mk, Quiver.Path.loopPow_one]) := by
  have hδ : adjoinBot.map (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌)) =
      BotPreserving.δ (0 : Fin 1) := by
    apply BotPreserving.hom_ext'
    ext i : 2
    fin_cases i
    simp only [BotPreserving.δ_hom]
    decide
  have h := botSimplex_map_adjoinBot (WithInitial.starInitial.to (WithInitial.incl.obj ⦋0⦌))
  rw [hδ] at h
  apply eq_of_heq
  refine (heq_of_eq h).trans ?_
  rw [plusSimplex_map_unit]
  have hunit : (ρ_ (𝟙 plus)).inv ≫ (𝟙 plus) ◁ unit ≫ (α_ (𝟙 plus) f g).inv = unit := by
    apply eq_of_heq
    simp only [id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc]
    -- `𝟙 plus ≫ (f ≫ g)` unfolds to `f ≫ g`, stripping the `eqToHom` boundary transports.
    repeat erw [eqToHom_comp_heq_iff]
    erw [eqToHom_trans, comp_eqToHom_heq_iff]
  rw [hunit]
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  -- `unit ▷ f` has endpoints `𝟙 plus ≫ f` and `(f ≫ g) ≫ f`, matching `botSimplex_obj_zero`/`mk`.
  rfl

/-- Non-initial cofaces `BotPreserving.δ i` on `[n + 1]` realize to right
whiskering of positive simplex cofaces by `f`. -/
theorem botSimplex_map_δ {n : ℕ} (i : Fin (n + 2)) :
    botSimplex.map (BotPreserving.δ (n := n + 1) i) =
      eqToHom (botSimplex_obj_adjoinBot (.of ⦋n⦌)) ≫
        plusSimplex.map (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌) (_root_.SimplexCategory.δ i) ▷ f ≫
        eqToHom (botSimplex_obj_adjoinBot (.of ⦋n + 1⦌)).symm := by
  have h := botSimplex_map_adjoinBot (X := .of ⦋n⦌) (Y := .of ⦋n + 1⦌)
    (_root_.SimplexCategory.δ i)
  rw [adjoinBot_map_δ i] at h
  exact h

/-- Successor codegeneracies `BotPreserving.σ i.succ` on `[n + 2]` realize to
right whiskering of positive simplex codegeneracies by `f`. -/
theorem botSimplex_map_σ_succ {n : ℕ} (i : Fin (n + 1)) :
    botSimplex.map (BotPreserving.σ (n := n + 1) i.succ) =
      eqToHom (botSimplex_obj_adjoinBot (.of ⦋n + 1⦌)) ≫
        plusSimplex.map (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌) (_root_.SimplexCategory.σ i) ▷ f ≫
        eqToHom (botSimplex_obj_adjoinBot (.of ⦋n⦌)).symm := by
  have h := botSimplex_map_adjoinBot (X := .of ⦋n + 1⦌) (Y := .of ⦋n⦌)
    (_root_.SimplexCategory.σ i)
  rw [adjoinBot_map_σ i] at h
  exact h

/-- The initial codegeneracy `BotPreserving.σ 0 : [n + 1] ⟶ [n]` realizes to
the counit of postcomposition with `f ⊣ g`. -/
theorem botSimplex_map_σ_zero (n : ℕ) :
    botSimplex.map (BotPreserving.σ (0 : Fin (n + 1))) =
      eqToHom (by
        rw [botSimplex_obj_mk]
        erw [Quiver.Path.loopPow_succ]
        exact (Quiver.Path.comp_assoc ((f ≫ g).loopPow n ≫ f) g f).symm.trans
          (congrArg (· ≫ f) (Quiver.Path.comp_assoc ((f ≫ g).loopPow n) f g))) ≫
        (adjunction.postcomp plus).counit.app ((f ≫ g).loopPow n ≫ f) ≫
        eqToHom (botSimplex_obj_mk n).symm := by
  let X : AugmentedSimplexCategory := forgetBot.obj (BotPreserving.mk n)
  have hY : adjoinBot.obj (ofCard n) = BotPreserving.mk n := by rw [adjoinBot_obj, card_ofCard]
  let α : adjoinBot.obj X ⟶ adjoinBot.obj (ofCard n) :=
    adjoinBotAdjunction.counit.app (BotPreserving.mk n) ≫ eqToHom hY.symm
  have htr : adjoinBotAdjunction.homEquiv X (adjoinBot.obj (ofCard n)) α =
      eqToHom (congrArg forgetBot.obj hY.symm) := by
    dsimp only [α]; rw [adjoinBotAdjunction.homEquiv_naturality_right]
    erw [adjoinBotAdjunction.homEquiv_unit, adjoinBotAdjunction.right_triangle_components,
      Category.id_comp, eqToHom_map]
  have hpx : plusSimplex.obj X = ((f ≫ g).loopPow n ≫ f) ≫ g := by
    dsimp only [X]; rw [forgetBot_obj, plusSimplex_obj_of]
    erw [Quiver.Path.loopPow_succ]
    exact (Quiver.Path.comp_assoc ((f ≫ g).loopPow n) f g).symm
  have hpy : plusSimplex.obj (ofCard n) ≫ f = (f ≫ g).loopPow n ≫ f :=
    congrArg (· ≫ f) (plusSimplex_obj_ofCard n)
  have hcomp : eqToHom (congrArg plusSimplex.obj (congrArg forgetBot.obj hY.symm)) ≫
      eqToHom (plusSimplex_obj_adjoinBot (ofCard n)) =
      eqToHom hpx ≫ (postcomp plus g).map (eqToHom hpy.symm) := by
    -- Unfold `postcomp` on `eqToHom` and merge transports; both sides agree by proof irrelevance.
    erw [eqToHom_map, eqToHom_trans, eqToHom_trans]; rfl
  have hsymm : (adjunction.homEquiv₂).symm
      (eqToHom hpx ≫ (postcomp plus g).map (eqToHom hpy.symm)) =
      eqToHom (congrArg (· ≫ f) hpx) ≫
        (adjunction.postcomp plus).counit.app ((f ≫ g).loopPow n ≫ f) ≫
        eqToHom hpy.symm := by
    have hn := (adjunction.postcomp plus).homEquiv_naturality_left_symm
      (eqToHom hpx) ((postcomp plus g).map (eqToHom hpy.symm))
    have hr := (adjunction.postcomp plus).homEquiv_naturality_right_symm
      (𝟙 _) (eqToHom hpy.symm)
    rw [Category.id_comp, CategoryTheory.Adjunction.homEquiv_symm_id] at hr
    simp only [Bicategory.Adjunction.postcomp_homEquiv] at hn hr
    -- Unfold `Bicategory.postcomp_obj` across the boundary `eqToHom` transports.
    erw [hn, hr, eqToHom_map]; exact rfl
  have hbm : botSimplex.map (BotPreserving.σ (0 : Fin (n + 1))) =
      botSimplex.map α ≫ eqToHom (congrArg botSimplex.obj hY) := by
    dsimp only [α]; rw [adjoinBotAdjunction_counit_app_mk]
    -- Unfold `adjoinBot.obj (ofCard n)` to `BotPreserving.mk n` before cancelling `eqToHom`.
    erw [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]; exact rfl
  rw [hbm, botSimplex_map_adjoinBot_obj, htr, eqToHom_map, hcomp]
  erw [hsymm]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]

/-- At `[1]`, the initial codegeneracy `BotPreserving.σ 0 : [1] ⟶ [0]`
realizes to `f ◁ counit`. -/
theorem botSimplex_map_σ_zero_zero :
    botSimplex.map (BotPreserving.σ (0 : Fin 1)) =
      eqToHom (by
        rw [botSimplex_obj_mk]
        erw [Quiver.Path.loopPow_one, Strict.assoc]) ≫
        (f ◁ counit) ≫
        eqToHom (by rw [botSimplex_obj_zero]; exact Strict.comp_id f) := by
  rw [botSimplex_map_σ_zero 0, Bicategory.Adjunction.postcomp_counit_app,
    adjunction_counit]
  apply eq_of_heq
  erw [Strict.associator_eqToIso, Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom]
  repeat erw [Category.assoc]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  repeat erw [eqToHom_comp_heq_iff]
  repeat erw [comp_eqToHom_heq_iff]
  have h0 : (f ≫ g).loopPow 0 ≫ f = f := by
    erw [Quiver.Path.loopPow_zero, Strict.id_comp]
  exact congr_arg_heq (fun p : plus ⟶ minus ↦ p ◁ counit) h0

/-- The composite `BotPreserving.δ 0 ≫ BotPreserving.σ 0` on `[0]` realizes
to the identity cell on `f`. -/
theorem botSimplex_map_δ_zero_comp_σ_zero :
    botSimplex.map (BotPreserving.δ (0 : Fin 1) ≫ BotPreserving.σ (0 : Fin 1)) =
      𝟙 (botSimplex.obj (BotPreserving.mk 0)) := by
  have h0 : BotPreserving.δ (0 : Fin 1) ≫ BotPreserving.σ (0 : Fin 1) = 𝟙 _ := by
    apply BotPreserving.hom_ext'
    ext i : 2
    -- Both sides lie in the subsingleton type `Fin 1`.
    change (_ : Fin 1) = _
    exact Subsingleton.elim _ _
  rw [h0]
  exact CategoryTheory.Functor.map_id botSimplex _

/-- Interpreting a realized bottom-preserving simplex map recovers that map, as an
equality of functors. -/
@[simp]
theorem botSimplex_comp_botOrdinal :
    botSimplex ⋙ botOrdinal = 𝟭 BotPreserving := by
  have hfg : postcomp plus g ⋙ plusOrdinal = botOrdinal ⋙ forgetBot :=
    CategoryTheory.Functor.ext plusOrdinal_obj_comp_g
      (fun _ _ α ↦ plusOrdinal_map_whiskerRight_g α)
  have hcomp : (botSimplex ⋙ botOrdinal) ⋙ forgetBot = forgetBot := by
    calc
      (botSimplex ⋙ botOrdinal) ⋙ forgetBot
        = botSimplex ⋙ (botOrdinal ⋙ forgetBot) := Functor.assoc _ _ _
      _ = (botSimplex ⋙ postcomp plus g) ⋙ plusOrdinal := by
            rw [← hfg, ← Functor.assoc]
      _ = forgetBot ⋙ (plusSimplex ⋙ plusOrdinal) := by
            rw [botSimplex_comp_postcomp_g, Functor.assoc]
      _ = forgetBot := by
            rw [plusSimplex_comp_plusOrdinal, Functor.comp_id]
  have hobj (X : BotPreserving) : (botSimplex ⋙ botOrdinal).obj X = X := by
    obtain ⟨⟨n⟩⟩ := X
    dsimp only [Functor.comp_obj]
    rw [botSimplex_obj_mk, botOrdinal_obj_loopPow_comp_f]
  refine CategoryTheory.Functor.ext hobj ?_
  intro X Y α
  apply forgetBot.map_injective
  have h := Functor.congr_hom hcomp α
  simp only [Functor.comp_map, Functor.map_comp, eqToHom_map] at h ⊢
  exact h

/-- The strict inverse of bottom-preserving realization is the concrete ordinal
interpretation `botOrdinal`. -/
@[simp]
theorem botSimplexIso_inverse_eq_botOrdinal :
    botSimplexIso.inverse = botOrdinal := by
  apply botSimplexIso.functor_comp_injective
  rw [← botSimplexIso.unit_eq]
  exact botSimplex_comp_botOrdinal.symm

/-- Realization after concrete ordinal interpretation fixes every mixed path and
cell from `plus` to `minus`, as an equality of functors. -/
@[simp]
theorem botOrdinal_comp_botSimplex :
    botOrdinal ⋙ botSimplex = 𝟭 (plus ⟶ minus) := by
  rw [← botSimplexIso_inverse_eq_botOrdinal, ← botSimplexIso_functor]
  exact botSimplexIso.counit_eq

/-- Concrete bottom-preserving ordinal interpretation is an isomorphism of
categories, so it is full and faithful as well as bijective on mixed paths. -/
instance : botOrdinal.IsIso := by
  rw [← botSimplexIso_inverse_eq_botOrdinal]
  exact botSimplexIso.symm.isIso_functor

end TauCeti.WalkingAdjunction
