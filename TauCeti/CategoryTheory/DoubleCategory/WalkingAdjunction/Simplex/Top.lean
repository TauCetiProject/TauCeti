/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Bot
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.TopOrdinal
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex
public import TauCeti.CategoryTheory.IsoCat
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality

/-!
# The mixed negative-to-positive hom-category as top-preserving simplex maps

Composing the finite-order top/bottom simplex duality `Δ_⊤ᵒᵖ ≅ Δ_⊥` via
`IsoCat.rightOp`, the opposite of bottom-preserving mixed realization
`Δ_⊥ᵒᵖ ≅ (plus ⟶ minus)ᵒᵖ`, and cell reversal `(plus ⟶ minus)ᵒᵖ ≅ (minus ⟶ plus)`
gives a strict isomorphism of categories `topSimplexIso : IsoCat TopPreserving (minus ⟶ plus)`.
Both reversals are contravariant, so their composite `topSimplex` is covariant.
It sends `[n]` to `(gf)ⁿg`, and in particular `[0]` to `g`, while its strict
inverse coincides with the concrete finite-ordinal interpretation `topOrdinal`.

Precomposing `topSimplex` with opposite bottom-adjunction agrees with negative
simplex realization followed by postcomposition with `g`, and postcomposing with
`f` agrees with forgetting bottom preservation after adjoint duality followed by
negative simplex realization. On generating morphisms, `TopPreserving.δ 0`
realizes to `g ◁ unit`, `TopPreserving.σ 0` realizes to `counit ▷ g`, and their
composite is the identity cell on `g`.

This file builds on Fernando Chu's strict category isomorphism API `IsoCat` in Mathlib.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Opposite Simplicial
open TauCeti.SimplexCategory TauCeti.AugmentedSimplexCategory

/-- Strict isomorphism of categories between top-preserving simplex maps and
the negative-to-positive hom-category of the walking adjunction. -/
def topSimplexIso : IsoCat TopPreserving (minus ⟶ plus) :=
  (topBotIsoCat.rightOp.trans botSimplexIso.op).trans (homDuality minus plus).symm

/-- Realize top-preserving simplex maps as cells from `minus` to `plus` in the
walking adjunction via finite-order adjoint duality and cell reversal. -/
def topSimplex : TopPreserving ⥤ (minus ⟶ plus) :=
  topSimplexIso.functor

@[simp]
theorem topSimplexIso_functor : topSimplexIso.functor = topSimplex := (rfl)

/-- Every mixed path and cell from `minus` to `plus` comes uniquely from a
top-preserving simplex object and map. -/
instance : topSimplex.IsIso :=
  topSimplexIso.isIso_functor

private theorem topSimplex_eq :
    topSimplex = (topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op) ⋙
      dualHomInverse minus plus := by
  dsimp only [topSimplex, topSimplexIso]
  -- Unfold `IsoCat` combinators across `swap minus = plus` and `swap plus = minus`.
  erw [IsoCat.trans_functor, IsoCat.trans_functor, IsoCat.symm_functor,
    IsoCat.rightOp_functor, IsoCat.op_functor, topBotIsoCat_functor,
    botSimplexIso_functor, homDuality_inverse]

/-- Realizing a top-preserving ordinal swaps the arrows of the corresponding
bottom-preserving realization. -/
theorem topSimplex_obj (X : TopPreserving) :
    topSimplex.obj X = swapPath (botSimplex.obj ⟨X.obj⟩) := by
  rw [topSimplex_eq]
  -- Normalize the composite functor object across `swap minus = plus` and `swap plus = minus`.
  change (dualHomInverse minus plus).obj (op (botSimplex.obj ⟨X.obj⟩)) = _
  rw [dualHomInverse_obj]
  exact Quiver.Path.cast_rfl_rfl (swapPath (botSimplex.obj ⟨X.obj⟩))

/-- The ordinal `[n]` realizes to `(gf)ⁿg`. -/
@[simp]
theorem topSimplex_obj_mk (n : ℕ) :
    topSimplex.obj (TopPreserving.mk n) = (g ≫ f).loopPow n ≫ g := by
  rw [topSimplex_obj]
  -- Normalize `⟨(TopPreserving.mk n).obj⟩` to `BotPreserving.mk n`.
  change swapPath (botSimplex.obj (BotPreserving.mk n)) = _
  rw [botSimplex_obj_mk, swapPath_comp, swapPath_loopPow, swapPath_comp,
    swapPath_f, swapPath_g]
  -- `swap_plus` identifies the exchanged endpoint with `minus`.
  rfl

/-- The one-vertex ordinal `[0]` realizes to the generating right adjoint `g`. -/
theorem topSimplex_obj_zero : topSimplex.obj (TopPreserving.mk 0) = g := by
  rw [topSimplex_obj_mk]
  -- `loopPow 0` is the empty path `𝟙 minus`.
  erw [Quiver.Path.loopPow_zero, Strict.id_comp]

/-- The path length of a realized top-preserving ordinal is `2 * n + 1`. -/
@[simp]
theorem length_topSimplex_obj (X : TopPreserving) :
    (topSimplex.obj X).length = 2 * X.obj.len + 1 := by
  rw [topSimplex_obj]
  -- `length_swapPath` applies across the `swap_plus = minus` endpoint.
  erw [length_swapPath]
  exact length_botSimplex_obj ⟨X.obj⟩

/-- Realization of top-preserving ordinals is bijective on objects. -/
theorem topSimplex_obj_bijective : Function.Bijective topSimplex.obj :=
  topSimplexIso.isIso_functor.bijective_obj

/-- Realizing a top-preserving map reverses the bottom-preserving realization of
its left adjoint, with explicit path boundary transports. -/
theorem topSimplex_map {X Y : TopPreserving} (α : X ⟶ Y) :
    topSimplex.map α =
      eqToHom (topSimplex_obj X) ≫
        dualCell (botSimplex.map (topPreservingOpToBotPreserving.map α.op)) ≫
        eqToHom (topSimplex_obj Y).symm := by
  apply eq_of_heq
  refine (Functor.hcongr_hom topSimplex_eq α).trans ?_
  -- Normalize the composite functor map across `swap minus = plus` and `swap plus = minus`.
  change (dualHomInverse minus plus).map
    (botSimplex.map (topPreservingOpToBotPreserving.map α.op)).op ≍ _
  -- Unfold `dualHomInverse_map` and strip boundary transports and the `cast` from `swap_swap`.
  erw [dualHomInverse_map, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact cast_heq _ _

/-- Cell reversal intertwines `topSimplex` with the opposite of `botSimplex`
after finite-order adjoint duality. -/
theorem topSimplex_comp_dualHom :
    topSimplex ⋙ dualHom minus plus =
      topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op := by
  rw [topSimplex_eq]
  -- Reassociate across `swap minus = plus` and `swap plus = minus` to cancel `homDuality`.
  erw [Functor.assoc, ← homDuality_inverse, ← homDuality_functor,
    (homDuality minus plus).counit_eq, Functor.comp_id]

/-- Adjoining a bottom vertex before dualizing to top-preserving maps and realizing
agrees with negative realization followed by postcomposition with `g`, as an equality
of functors. -/
theorem adjoinBot_op_comp_topSimplex :
    (adjoinBot.op ⋙ botPreservingToTopPreservingOp.leftOp) ⋙ topSimplex =
      minusSimplex ⋙ postcomp minus g := by
  apply (homDuality minus plus).comp_functor_injective
  rw [homDuality_functor, Functor.assoc, topSimplex_comp_dualHom,
    Functor.assoc, postcomp_comp_dualHom, ← Functor.assoc,
    minusSimplex_comp_dualHom]
  have hc : (adjoinBot.op ⋙ botPreservingToTopPreservingOp.leftOp) ⋙
      topPreservingOpToBotPreserving.rightOp = adjoinBot.op := by
    rw [Functor.assoc, ← topBotIsoCat_inverse, ← IsoCat.rightOp_inverse,
      ← topBotIsoCat_functor, ← IsoCat.rightOp_functor,
      topBotIsoCat.rightOp.counit_eq, Functor.comp_id]
  -- Reassociate across `swap minus = plus` and `swapPath g = f`.
  change ((adjoinBot.op ⋙ botPreservingToTopPreservingOp.leftOp) ⋙
      topPreservingOpToBotPreserving.rightOp) ⋙ botSimplex.op =
    plusSimplex.op ⋙ (postcomp plus f).op
  rw [hc]
  exact congrArg Functor.op adjoinBot_comp_botSimplex

/-- Realizing the dual of a freely bottom-adjoined ordinal gives the realized
negative path followed by the generating right adjoint. -/
theorem topSimplex_obj_adjoinBot_op (X : AugmentedSimplexCategoryᵒᵖ) :
    topSimplex.obj (botPreservingToTopPreservingOp.leftOp.obj (adjoinBot.op.obj X)) =
      minusSimplex.obj X ≫ g :=
  Functor.congr_obj adjoinBot_op_comp_topSimplex X

/-- Realizing the dual of an adjoined bottom map is right whiskering the realized
opposite augmented map by `g`, with explicit boundary transports. -/
theorem topSimplex_map_adjoinBot_op {X Y : AugmentedSimplexCategoryᵒᵖ} (α : X ⟶ Y) :
    topSimplex.map (botPreservingToTopPreservingOp.leftOp.map (adjoinBot.op.map α)) =
      eqToHom (topSimplex_obj_adjoinBot_op X) ≫
        minusSimplex.map α ▷ g ≫
        eqToHom (topSimplex_obj_adjoinBot_op Y).symm := by
  apply eq_of_heq
  refine HEq.trans (heq_of_eq (Functor.congr_hom adjoinBot_op_comp_topSimplex α)) ?_
  simp only [Functor.comp_map]
  -- Unfold `postcomp` to right whiskering and strip boundary transports.
  erw [postcomp_map, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

/-- Appending the generating left adjoint after top-preserving realization agrees
with taking left adjoints, forgetting bottom preservation, and realizing negatively,
as an equality of functors. -/
theorem topSimplex_comp_postcomp_f :
    topSimplex ⋙ postcomp minus f =
      (topPreservingOpToBotPreserving.rightOp ⋙ forgetBot.op) ⋙ minusSimplex := by
  apply (homDuality minus minus).comp_functor_injective
  rw [homDuality_functor, Functor.assoc, postcomp_comp_dualHom,
    ← Functor.assoc, topSimplex_comp_dualHom, Functor.assoc,
    minusSimplex_comp_dualHom]
  -- `swap minus = plus` and `swapPath f = g` match the opposite of `botSimplex_comp_postcomp_g`.
  change topPreservingOpToBotPreserving.rightOp ⋙ (botSimplex ⋙ postcomp plus g).op =
    topPreservingOpToBotPreserving.rightOp ⋙ (forgetBot ⋙ plusSimplex).op
  exact congrArg (topPreservingOpToBotPreserving.rightOp ⋙ ·)
    (congrArg Functor.op botSimplex_comp_postcomp_g)

/-- Whiskering a realized top-preserving cell on the right by `f` realizes the
dualized underlying augmented simplex map, with explicit boundary transports. -/
theorem whiskerRight_topSimplex_map_f {X Y : TopPreserving} (α : X ⟶ Y) :
    topSimplex.map α ▷ f =
      eqToHom (Functor.congr_obj topSimplex_comp_postcomp_f X) ≫
        minusSimplex.map (forgetBot.map (topPreservingOpToBotPreserving.map α.op)).op ≫
        eqToHom (Functor.congr_obj topSimplex_comp_postcomp_f Y).symm := by
  apply eq_of_heq
  refine HEq.trans (heq_of_eq (Functor.congr_hom topSimplex_comp_postcomp_f α)) ?_
  simp only [Functor.comp_map]
  -- Strip the boundary `eqToHom` transports across `Functor.rightOp`/`op` wrappers.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

/-- Restricted cofaces `TopPreserving.δ i` realize to the cell-reversals of
bottom-preserving codegeneracies. -/
theorem topSimplex_map_δ {n : ℕ} (i : Fin (n + 1)) :
    topSimplex.map (TopPreserving.δ i) =
      eqToHom (topSimplex_obj (TopPreserving.mk n)) ≫
        dualCell (botSimplex.map (BotPreserving.σ i)) ≫
        eqToHom (topSimplex_obj (TopPreserving.mk (n + 1))).symm := by
  rw [topSimplex_map, topPreservingOpToBotPreserving_map_δ]
  -- `topPreservingOpToBotPreserving.obj` on `TopPreserving.mk` matches `BotPreserving.mk`.
  rfl

/-- Restricted codegeneracies `TopPreserving.σ i` realize to the cell-reversals
of bottom-preserving cofaces. -/
theorem topSimplex_map_σ {n : ℕ} (i : Fin (n + 1)) :
    topSimplex.map (TopPreserving.σ i) =
      eqToHom (topSimplex_obj (TopPreserving.mk (n + 1))) ≫
        dualCell (botSimplex.map (BotPreserving.δ i)) ≫
        eqToHom (topSimplex_obj (TopPreserving.mk n)).symm := by
  rw [topSimplex_map, topPreservingOpToBotPreserving_map_σ]
  -- `topPreservingOpToBotPreserving.obj` on `TopPreserving.mk` matches `BotPreserving.mk`.
  rfl

/-- At `[0]`, the restricted coface `TopPreserving.δ 0 : [0] ⟶ [1]` realizes
to `g ◁ unit`. -/
theorem topSimplex_map_δ_zero_zero :
    topSimplex.map (TopPreserving.δ (0 : Fin 1)) =
      eqToHom (by rw [topSimplex_obj_zero]; exact (Strict.comp_id g).symm) ≫
        (g ◁ unit) ≫
        eqToHom (by
          rw [topSimplex_obj_mk]
          erw [Quiver.Path.loopPow_one, Strict.assoc]) := by
  rw [topSimplex_map_δ, botSimplex_map_σ_zero_zero, dualCell_comp, dualCell_comp,
    dualCell_whiskerLeft, dualCell_counit, dualCell_eqToHom, dualCell_eqToHom]
  apply eq_of_heq
  -- Merge and strip all boundary `eqToHom` transports across `swap_plus = minus`.
  repeat erw [Category.assoc]
  repeat erw [eqToHom_trans]
  repeat erw [eqToHom_trans_assoc]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact congr_arg_heq (fun p : minus ⟶ plus ↦ p ◁ unit) swapPath_f

/-- At `[1]`, the restricted codegeneracy `TopPreserving.σ 0 : [1] ⟶ [0]`
realizes to `counit ▷ g`. -/
theorem topSimplex_map_σ_zero_zero :
    topSimplex.map (TopPreserving.σ (0 : Fin 1)) =
      eqToHom (by rw [topSimplex_obj_mk]; erw [Quiver.Path.loopPow_one]) ≫
        (counit ▷ g) ≫
        eqToHom (by rw [topSimplex_obj_zero]; exact Strict.id_comp g) := by
  rw [topSimplex_map_σ, botSimplex_map_δ_zero_zero, dualCell_comp, dualCell_comp,
    dualCell_whiskerRight, dualCell_unit, dualCell_eqToHom, dualCell_eqToHom]
  apply eq_of_heq
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq _ _).trans ?_)
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
  refine HEq.trans ?_ (comp_eqToHom_heq _ _).symm
  exact congr_arg_heq (fun p : minus ⟶ plus ↦ counit ▷ p) swapPath_f

/-- The composite `TopPreserving.δ 0 ≫ TopPreserving.σ 0` on `[0]` realizes
to the identity cell on `g`. -/
theorem topSimplex_map_δ_zero_comp_σ_zero :
    topSimplex.map (TopPreserving.δ (0 : Fin 1) ≫ TopPreserving.σ (0 : Fin 1)) =
      𝟙 (topSimplex.obj (TopPreserving.mk 0)) := by
  have h0 : TopPreserving.δ (0 : Fin 1) ≫ TopPreserving.σ (0 : Fin 1) = 𝟙 _ := by
    apply TopPreserving.hom_ext'
    ext i : 2
    -- Both sides lie in the subsingleton type `Fin 1`.
    change (_ : Fin 1) = _
    exact Subsingleton.elim _ _
  rw [h0]
  exact CategoryTheory.Functor.map_id topSimplex _

/-- The strict inverse of top-preserving realization is the concrete ordinal
interpretation `topOrdinal`. -/
@[simp]
theorem topSimplexIso_inverse_eq_topOrdinal :
    topSimplexIso.inverse = topOrdinal := by
  dsimp only [topSimplexIso]
  -- Unfold `IsoCat.inverse` combinators across `swap minus = plus` and `swap plus = minus`.
  erw [IsoCat.trans_inverse, IsoCat.trans_inverse, IsoCat.symm_inverse,
    IsoCat.rightOp_inverse, IsoCat.op_inverse, homDuality_functor,
    topBotIsoCat_inverse, botSimplexIso_inverse_eq_botOrdinal]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro p q α
  apply eq_of_heq
  rw [topOrdinal_map]
  -- Strip the `eqToHom` boundary transports from `Functor.ext`; `dualHom`, `op`, and `leftOp`
  -- agree definitionally with `topOrdinal.map` across `swap minus = plus`.
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

/-- Interpreting a realized top-preserving simplex map recovers that map, as an
equality of functors. -/
@[simp]
theorem topSimplex_comp_topOrdinal :
    topSimplex ⋙ topOrdinal = 𝟭 TopPreserving := by
  rw [← topSimplexIso_inverse_eq_topOrdinal, ← topSimplexIso_functor]
  exact topSimplexIso.unit_eq.symm

/-- Realization after concrete ordinal interpretation fixes every mixed path and
cell from `minus` to `plus`, as an equality of functors. -/
@[simp]
theorem topOrdinal_comp_topSimplex :
    topOrdinal ⋙ topSimplex = 𝟭 (minus ⟶ plus) := by
  rw [← topSimplexIso_inverse_eq_topOrdinal, ← topSimplexIso_functor]
  exact topSimplexIso.counit_eq

/-- Concrete top-preserving ordinal interpretation is an isomorphism of
categories, so it is full and faithful as well as bijective on mixed paths. -/
instance : topOrdinal.IsIso := by
  rw [← topSimplexIso_inverse_eq_topOrdinal]
  exact topSimplexIso.symm.isIso_functor

end TauCeti.WalkingAdjunction
