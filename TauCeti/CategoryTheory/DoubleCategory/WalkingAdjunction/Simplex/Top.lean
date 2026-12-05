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
  have h1 : (homDuality minus plus).symm.functor = dualHomInverse minus plus :=
    (IsoCat.symm_functor (homDuality minus plus)).trans (homDuality_inverse minus plus)
  have h2 : (topBotIsoCat.rightOp.trans botSimplexIso.op).functor =
      topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op := by
    rw [IsoCat.trans_functor, IsoCat.rightOp_functor, IsoCat.op_functor,
      topBotIsoCat_functor, botSimplexIso_functor]
  exact (IsoCat.trans_functor _ (homDuality minus plus).symm).trans
    (congrArg₂ Functor.comp h2 h1)

/-- Realizing a top-preserving ordinal swaps the arrows of the corresponding
bottom-preserving realization. -/
theorem topSimplex_obj (X : TopPreserving) :
    topSimplex.obj X = swapPath (botSimplex.obj ⟨X.obj⟩) :=
  (Functor.congr_obj topSimplex_eq X).trans
    ((dualHomInverse_obj minus plus (op (botSimplex.obj ⟨X.obj⟩))).trans
      (Quiver.Path.cast_rfl_rfl (swapPath (botSimplex.obj ⟨X.obj⟩))))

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
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  have hm := dualHomInverse_map (a := minus) (b := plus)
    (op (botSimplex.map (topPreservingOpToBotPreserving.map α.op)))
  refine (Functor.hcongr_hom topSimplex_eq α).trans ((heq_of_eq hm).trans ?_)
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (cast_heq _ _))

/-- Cell reversal intertwines `topSimplex` with the opposite of `botSimplex`
after finite-order adjoint duality. -/
theorem topSimplex_comp_dualHom :
    topSimplex ⋙ dualHom minus plus =
      topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op := by
  rw [topSimplex_eq]
  have hdual := (homDuality minus plus).counit_eq
  simp only [homDuality_functor, homDuality_inverse] at hdual
  exact (Functor.assoc (topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op)
    (dualHomInverse minus plus) (dualHom minus plus)).trans
    ((congrArg ((topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op) ⋙ ·) hdual).trans
      (Functor.comp_id (topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op)))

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
  exact (Functor.assoc _ _ _).symm.trans
    ((congrArg (· ⋙ botSimplex.op) hc).trans
      (congrArg Functor.op adjoinBot_comp_botSimplex))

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
        eqToHom (topSimplex_obj_adjoinBot_op Y).symm :=
  (conj_eqToHom_iff_heq _ _ (topSimplex_obj_adjoinBot_op X)
    (topSimplex_obj_adjoinBot_op Y)).2
      (Functor.hcongr_hom adjoinBot_op_comp_topSimplex α)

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
  exact (Functor.assoc _ _ _).trans
    ((congrArg (topPreservingOpToBotPreserving.rightOp ⋙ ·)
      (congrArg Functor.op botSimplex_comp_postcomp_g)).trans
      (Functor.assoc topPreservingOpToBotPreserving.rightOp forgetBot.op plusSimplex.op).symm)

/-- Whiskering a realized top-preserving cell on the right by `f` realizes the
dualized underlying augmented simplex map, with explicit boundary transports. -/
theorem whiskerRight_topSimplex_map_f {X Y : TopPreserving} (α : X ⟶ Y) :
    topSimplex.map α ▷ f =
      eqToHom (Functor.congr_obj topSimplex_comp_postcomp_f X) ≫
        minusSimplex.map (forgetBot.map (topPreservingOpToBotPreserving.map α.op)).op ≫
        eqToHom (Functor.congr_obj topSimplex_comp_postcomp_f Y).symm :=
  (conj_eqToHom_iff_heq _ _ (Functor.congr_obj topSimplex_comp_postcomp_f X)
    (Functor.congr_obj topSimplex_comp_postcomp_f Y)).2
      (Functor.hcongr_hom topSimplex_comp_postcomp_f α)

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
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  refine ((conj_eqToHom_iff_heq' _ _ _ _).1 (topSimplex_map_δ (0 : Fin 1))).trans ?_
  rw [botSimplex_map_σ_zero_zero, dualCell_comp, dualCell_comp,
    dualCell_whiskerLeft, dualCell_counit, dualCell_eqToHom, dualCell_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  exact congr_arg_heq (fun p : minus ⟶ plus ↦ p ◁ unit) swapPath_f

/-- At `[1]`, the restricted codegeneracy `TopPreserving.σ 0 : [1] ⟶ [0]`
realizes to `counit ▷ g`. -/
theorem topSimplex_map_σ_zero_zero :
    topSimplex.map (TopPreserving.σ (0 : Fin 1)) =
      eqToHom (by rw [topSimplex_obj_mk]; erw [Quiver.Path.loopPow_one]) ≫
        (counit ▷ g) ≫
        eqToHom (by rw [topSimplex_obj_zero]; exact Strict.id_comp g) := by
  apply (conj_eqToHom_iff_heq' _ _ _ _).2
  refine ((conj_eqToHom_iff_heq' _ _ _ _).1 (topSimplex_map_σ (0 : Fin 1))).trans ?_
  rw [botSimplex_map_δ_zero_zero, dualCell_comp, dualCell_comp,
    dualCell_whiskerRight, dualCell_unit, dualCell_eqToHom, dualCell_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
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

/-- Interpreting a realized top-preserving simplex map recovers that map, as an
equality of functors. -/
@[simp]
theorem topSimplex_comp_topOrdinal :
    topSimplex ⋙ topOrdinal = 𝟭 TopPreserving := by
  have hdual : topOrdinal ⋙ topPreservingOpToBotPreserving.rightOp =
      dualHom minus plus ⋙ botOrdinal.op := by
    refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun p q α ↦ ?_)
    · dsimp only [Functor.comp_obj, Functor.rightOp_obj, Functor.op_obj,
        topPreservingOpToBotPreserving_obj, dualHom_obj, unop_op, topOrdinal_obj]
      rfl
    · apply Quiver.Hom.unop_inj
      apply eq_of_heq
      simp only [Functor.comp_map, Functor.rightOp_map,
        topPreservingOpToBotPreserving_map_topOrdinal_map, unop_comp, eqToHom_unop,
        heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      refine (heq_of_eq ?_).symm
      dsimp only [Functor.comp_map, Functor.op_map, dualHom]
      exact (Quiver.Hom.unop_op _).symm
  apply topBotIsoCat.rightOp.comp_functor_injective
  rw [IsoCat.rightOp_functor, topBotIsoCat_functor, Functor.id_comp]
  exact (Functor.assoc _ _ _).trans
    ((congrArg (topSimplex ⋙ ·) hdual).trans
      ((Functor.assoc _ _ _).symm.trans
        ((congrArg (· ⋙ botOrdinal.op) topSimplex_comp_dualHom).trans
          ((Functor.assoc _ _ _).trans
            ((congrArg (topPreservingOpToBotPreserving.rightOp ⋙ ·)
              (congrArg Functor.op botSimplex_comp_botOrdinal)).trans
              (Functor.comp_id _))))))

/-- The strict inverse of top-preserving realization is the concrete ordinal
interpretation `topOrdinal`. -/
@[simp]
theorem topSimplexIso_inverse_eq_topOrdinal :
    topSimplexIso.inverse = topOrdinal := by
  apply topSimplexIso.functor_comp_injective
  rw [← topSimplexIso.unit_eq]
  exact topSimplex_comp_topOrdinal.symm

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
