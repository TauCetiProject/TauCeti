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

/-- Realizing a freely bottom-adjoined ordinal gives the realized positive path
followed by the generating left adjoint. -/
theorem botSimplex_obj_adjoinBot (X : AugmentedSimplexCategory) :
    botSimplex.obj (adjoinBot.obj X) = plusSimplex.obj X ≫ f :=
  Functor.congr_obj adjoinBot_comp_botSimplex X

/-- The ordinal `[n]` realizes to `(fg)ⁿf`. -/
@[simp]
theorem botSimplex_obj_mk (n : ℕ) :
    botSimplex.obj (BotPreserving.mk n) = (f ≫ g).loopPow n ≫ f := by
  have h := botSimplex_obj_adjoinBot (ofCard n)
  rw [adjoinBot_obj, card_ofCard, plusSimplex_obj_ofCard] at h
  exact h

/-- The one-vertex ordinal `[0]` realizes to the generating left adjoint `f`. -/
theorem botSimplex_obj_zero : botSimplex.obj (BotPreserving.mk 0) = f := by
  rw [botSimplex_obj_mk, Quiver.Path.loopPow_zero]
  exact Quiver.Path.nil_comp f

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

/-- Realizing an adjoined bottom map is right whiskering the realized augmented
map by `f`, with explicit boundary transports. -/
theorem botSimplex_map_adjoinBot {X Y : AugmentedSimplexCategory} (α : X ⟶ Y) :
    botSimplex.map (adjoinBot.map α) =
      eqToHom (botSimplex_obj_adjoinBot X) ≫ plusSimplex.map α ▷ f ≫
        eqToHom (botSimplex_obj_adjoinBot Y).symm :=
  Functor.congr_hom adjoinBot_comp_botSimplex α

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
          eqToHom (Functor.congr_obj botSimplex_comp_postcomp_g Y).symm :=
  Functor.congr_hom botSimplex_comp_postcomp_g α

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

/-- Realizing the counit of the bottom-adjunction gives the counit of postcomposition
with `f ⊣ g`, with the source path transported by the free/forgetful comparisons. -/
theorem botSimplex_map_adjoinBotAdjunction_counit_app (Z : BotPreserving) :
    botSimplex.map (adjoinBotAdjunction.counit.app Z) =
      eqToHom ((botSimplex_obj_adjoinBot (forgetBot.obj Z)).trans
        (congrArg (· ≫ f) (Functor.congr_obj botSimplex_comp_postcomp_g Z).symm)) ≫
        (adjunction.postcomp plus).counit.app (botSimplex.obj Z) := by
  obtain ⟨Y, rfl⟩ := adjoinBot_obj_bijective.surjective Z
  have htr : adjoinBotAdjunction.homEquiv (forgetBot.obj (adjoinBot.obj Y)) (adjoinBot.obj Y)
      (adjoinBotAdjunction.counit.app (adjoinBot.obj Y)) = 𝟙 _ := by
    rw [← adjoinBotAdjunction.homEquiv_symm_id, Equiv.apply_symm_apply]
  have h1 := botSimplex_map_adjoinBot_obj (adjoinBotAdjunction.counit.app (adjoinBot.obj Y))
  rw [htr, CategoryTheory.Functor.map_id, Category.id_comp] at h1
  have hsymm : (adjunction.homEquiv₂).symm (eqToHom (plusSimplex_obj_adjoinBot Y)) ≍
      (adjunction.postcomp plus).counit.app (plusSimplex.obj Y ≫ f) := by
    have hp : plusSimplex.obj ((adjoinBot ⋙ forgetBot).obj Y) =
        (postcomp plus g).obj (plusSimplex.obj Y ≫ f) :=
      plusSimplex_obj_adjoinBot Y
    have h := (adjunction.postcomp plus).homEquiv_counit (g := eqToHom hp)
    rw [Bicategory.Adjunction.postcomp_homEquiv] at h
    refine (heq_of_eq h).trans ?_
    rw [eqToHom_map]
    exact eqToHom_comp_heq _ _
  apply eq_of_heq
  refine (heq_of_eq h1).trans ?_
  simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine hsymm.trans ?_
  exact (congr_arg_heq (adjunction.postcomp plus).counit.app
    (botSimplex_obj_adjoinBot Y).symm).trans (eqToHom_comp_heq _ _).symm

/-- At `[0]`, the initial coface `BotPreserving.δ 0 : [0] ⟶ [1]` realizes to `unit ▷ f`. -/
theorem botSimplex_map_δ_zero_zero :
    botSimplex.map (BotPreserving.δ (0 : Fin 1)) =
      eqToHom (by rw [botSimplex_obj_zero]; exact (Strict.id_comp f).symm) ≫
        (unit ▷ f) ≫ eqToHom (by rw [botSimplex_obj_mk, Quiver.Path.loopPow_one]) :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 <|
    (heq_of_eq (congrArg botSimplex.map botOrdinal_map_unit_whiskerRight).symm).trans
      (Functor.hcongr_hom botOrdinal_comp_botSimplex (unit ▷ f))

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
        rw [botSimplex_obj_mk, Quiver.Path.loopPow_succ]
        exact (Quiver.Path.comp_assoc ((f ≫ g).loopPow n ≫ f) g f).symm.trans
          (congrArg (· ≫ f) (Quiver.Path.comp_assoc ((f ≫ g).loopPow n) f g))) ≫
        (adjunction.postcomp plus).counit.app ((f ≫ g).loopPow n ≫ f) ≫
        eqToHom (botSimplex_obj_mk n).symm := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  have hc := botSimplex_map_adjoinBotAdjunction_counit_app (BotPreserving.mk n)
  rw [adjoinBotAdjunction_counit_app_mk] at hc
  refine (heq_of_eq hc).trans ?_
  exact (eqToHom_comp_heq _ _).trans
    (congr_arg_heq (adjunction.postcomp plus).counit.app (botSimplex_obj_mk n))

/-- At `[1]`, the initial codegeneracy `BotPreserving.σ 0 : [1] ⟶ [0]`
realizes to `f ◁ counit`. -/
theorem botSimplex_map_σ_zero_zero :
    botSimplex.map (BotPreserving.σ (0 : Fin 1)) =
      eqToHom (by
        rw [botSimplex_obj_mk, Quiver.Path.loopPow_one]
        exact Strict.assoc f g f) ≫
        (f ◁ counit) ≫
        eqToHom (by rw [botSimplex_obj_zero]; exact Strict.comp_id f) :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 <|
    (heq_of_eq (congrArg botSimplex.map botOrdinal_map_whiskerLeft_counit).symm).trans
      (Functor.hcongr_hom botOrdinal_comp_botSimplex (f ◁ counit))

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

end TauCeti.WalkingAdjunction
