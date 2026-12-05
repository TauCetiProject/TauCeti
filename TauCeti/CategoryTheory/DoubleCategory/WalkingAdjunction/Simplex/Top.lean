/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Bot
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality

/-!
# The mixed negative-to-positive hom-category as top-preserving simplex maps

Composing the finite-order top/bottom simplex duality `Δ_⊤ᵒᵖ ≅ Δ_⊥`, the
bottom-preserving mixed realization `Δ_⊥ ≅ (plus ⟶ minus)`, and cell reversal
`(plus ⟶ minus)ᵒᵖ ≅ (minus ⟶ plus)` gives a strict isomorphism of categories
`topSimplexIso : IsoCat TopPreserving (minus ⟶ plus)`. Both reversals are
contravariant, so their composite `topSimplex` is covariant. It sends `[n]` to
`(gf)ⁿg`, and in particular `[0]` to `g`.

On generating morphisms, `TopPreserving.δ 0` realizes to `g ◁ unit`,
`TopPreserving.σ 0` realizes to `counit ▷ g`, and their composite is the
identity cell on `g`.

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
open TauCeti.SimplexCategory

/-- Realize top-preserving simplex maps as cells from `minus` to `plus` in the
walking adjunction via finite-order adjoint duality and cell reversal. -/
def topSimplex : TopPreserving ⥤ (minus ⟶ plus) :=
  (topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op) ⋙ dualHomInverse minus plus

/-- Strict isomorphism of categories between top-preserving simplex maps and
the negative-to-positive hom-category of the walking adjunction. -/
def topSimplexIso : IsoCat TopPreserving (minus ⟶ plus) where
  functor := topSimplex
  inverse := (dualHom minus plus ⋙ botSimplexIso.inverse.op) ⋙
    botPreservingToTopPreservingOp.leftOp
  unit_eq := by
    have hdual : topPreservingOpToBotPreserving.rightOp ⋙
        botPreservingToTopPreservingOp.leftOp = 𝟭 TopPreserving := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro X Y α
      have h := CategoryTheory.Functor.congr_hom
        topPreservingOpToBotPreserving_comp_botPreservingToTopPreservingOp α.op
      exact Quiver.Hom.op_inj h
    have hbot : botSimplex.op ⋙ botSimplexIso.inverse.op = 𝟭 BotPreservingᵒᵖ := by
      rw [← botSimplexIso_functor]
      exact congrArg Functor.op botSimplexIso.unit_eq.symm
    have hd : dualHomInverse minus plus ⋙ dualHom minus plus =
        𝟭 (plus ⟶ minus)ᵒᵖ := by
      rw [← homDuality_functor, ← homDuality_inverse]
      exact (homDuality minus plus).counit_eq
    calc
      𝟭 TopPreserving
        = topPreservingOpToBotPreserving.rightOp ⋙
            botPreservingToTopPreservingOp.leftOp := hdual.symm
      _ = topPreservingOpToBotPreserving.rightOp ⋙
            (botSimplex.op ⋙ botSimplexIso.inverse.op) ⋙
            botPreservingToTopPreservingOp.leftOp := by
            rw [hbot, Functor.id_comp]
      _ = topPreservingOpToBotPreserving.rightOp ⋙
            (botSimplex.op ⋙ (dualHomInverse minus plus ⋙ dualHom minus plus) ⋙
              botSimplexIso.inverse.op) ⋙
            botPreservingToTopPreservingOp.leftOp := by
            erw [hd, CategoryTheory.Functor.id_comp]
      _ = topSimplex ⋙ (dualHom minus plus ⋙ botSimplexIso.inverse.op) ⋙
            botPreservingToTopPreservingOp.leftOp := by
            dsimp only [topSimplex]
            repeat erw [Functor.assoc]
  counit_eq := by
    have hdual : botPreservingToTopPreservingOp.leftOp ⋙
        topPreservingOpToBotPreserving.rightOp = 𝟭 BotPreservingᵒᵖ := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro X Y α
      have h := CategoryTheory.Functor.congr_hom
        botPreservingToTopPreservingOp_comp_topPreservingOpToBotPreserving α.unop
      exact Quiver.Hom.unop_inj h
    have hbot : botSimplexIso.inverse.op ⋙ botSimplex.op = 𝟭 (plus ⟶ minus)ᵒᵖ := by
      rw [← botSimplexIso_functor]
      exact congrArg Functor.op botSimplexIso.counit_eq
    have hd : dualHom minus plus ⋙ dualHomInverse minus plus = 𝟭 (minus ⟶ plus) := by
      rw [← homDuality_functor, ← homDuality_inverse]
      exact (homDuality minus plus).unit_eq.symm
    calc
      ((dualHom minus plus ⋙ botSimplexIso.inverse.op) ⋙
          botPreservingToTopPreservingOp.leftOp) ⋙ topSimplex
        = dualHom minus plus ⋙ botSimplexIso.inverse.op ⋙
            (botPreservingToTopPreservingOp.leftOp ⋙
              topPreservingOpToBotPreserving.rightOp) ⋙
            botSimplex.op ⋙ dualHomInverse minus plus := by
            dsimp only [topSimplex]
            repeat erw [Functor.assoc]
      _ = dualHom minus plus ⋙ (botSimplexIso.inverse.op ⋙ botSimplex.op) ⋙
            dualHomInverse minus plus := by
            rw [hdual, Functor.id_comp]
            rfl
      _ = dualHom minus plus ⋙ dualHomInverse minus plus := by
            erw [hbot, Functor.id_comp]
      _ = 𝟭 (minus ⟶ plus) := hd

@[simp]
theorem topSimplexIso_functor : topSimplexIso.functor = topSimplex := (rfl)

/-- Every mixed path and cell from `minus` to `plus` comes uniquely from a
top-preserving simplex object and map. -/
instance : topSimplex.IsIso :=
  topSimplexIso.isIso_functor

/-- Realizing a top-preserving ordinal swaps the arrows of the corresponding
bottom-preserving realization. -/
theorem topSimplex_obj (X : TopPreserving) :
    topSimplex.obj X = swapPath (botSimplex.obj ⟨X.obj⟩) := by
  dsimp only [topSimplex, Functor.comp_obj, Functor.rightOp_obj, Functor.op_obj,
    topPreservingOpToBotPreserving_obj]
  erw [dualHomInverse_obj]
  rfl

/-- The ordinal `[n]` realizes to `(gf)ⁿg`. -/
@[simp]
theorem topSimplex_obj_mk (n : ℕ) :
    topSimplex.obj (TopPreserving.mk n) = (g ≫ f).loopPow n ≫ g := by
  rw [topSimplex_obj]
  -- Normalize `⟨(TopPreserving.mk n).obj⟩` to `BotPreserving.mk n`.
  change swapPath (botSimplex.obj (BotPreserving.mk n)) = _
  rw [botSimplex_obj_mk, swapPath_comp, swapPath_loopPow, swapPath_comp,
    swapPath_f, swapPath_g]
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
  dsimp only [topSimplex, Functor.comp_map, Functor.rightOp_map, Functor.op_map]
  erw [dualHomInverse_map]
  apply eq_of_heq
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

/-- Cell reversal intertwines `topSimplex` with the opposite of `botSimplex`
after finite-order adjoint duality. -/
theorem topSimplex_comp_dualHom :
    topSimplex ⋙ dualHom minus plus =
      topPreservingOpToBotPreserving.rightOp ⋙ botSimplex.op := by
  dsimp only [topSimplex]
  have hd : dualHomInverse minus plus ⋙ dualHom minus plus =
      𝟭 (plus ⟶ minus)ᵒᵖ := by
    rw [← homDuality_functor, ← homDuality_inverse]
    exact (homDuality minus plus).counit_eq
  erw [Functor.assoc, hd, Functor.comp_id]

/-- Restricted cofaces `TopPreserving.δ i` realize to the cell-reversals of
bottom-preserving codegeneracies. -/
theorem topSimplex_map_δ {n : ℕ} (i : Fin (n + 1)) :
    topSimplex.map (TopPreserving.δ i) =
      eqToHom (topSimplex_obj (TopPreserving.mk n)) ≫
        dualCell (botSimplex.map (BotPreserving.σ i)) ≫
        eqToHom (topSimplex_obj (TopPreserving.mk (n + 1))).symm := by
  rw [topSimplex_map, topPreservingOpToBotPreserving_map_δ]
  rfl

/-- Restricted codegeneracies `TopPreserving.σ i` realize to the cell-reversals
of bottom-preserving cofaces. -/
theorem topSimplex_map_σ {n : ℕ} (i : Fin (n + 1)) :
    topSimplex.map (TopPreserving.σ i) =
      eqToHom (topSimplex_obj (TopPreserving.mk (n + 1))) ≫
        dualCell (botSimplex.map (BotPreserving.δ i)) ≫
        eqToHom (topSimplex_obj (TopPreserving.mk n)).symm := by
  rw [topSimplex_map, topPreservingOpToBotPreserving_map_σ]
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
  have hde : ∀ {p q : plus ⟶ minus} (h : p = q),
      dualCell (eqToHom h) = eqToHom (congrArg swapPath h.symm) := by
    intro p q h
    subst h
    exact dualCell_id p
  rw [topSimplex_map_δ, botSimplex_map_σ_zero_zero, dualCell_comp, dualCell_comp,
    dualCell_whiskerLeft, dualCell_counit, hde, hde]
  apply eq_of_heq
  repeat erw [Category.assoc]
  repeat erw [eqToHom_trans]
  repeat erw [eqToHom_trans_assoc]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [swapPath_f]
  rfl

/-- At `[1]`, the restricted codegeneracy `TopPreserving.σ 0 : [1] ⟶ [0]`
realizes to `counit ▷ g`. -/
theorem topSimplex_map_σ_zero_zero :
    topSimplex.map (TopPreserving.σ (0 : Fin 1)) =
      eqToHom (by rw [topSimplex_obj_mk]; erw [Quiver.Path.loopPow_one]) ≫
        (counit ▷ g) ≫
        eqToHom (by rw [topSimplex_obj_zero]; exact Strict.id_comp g) := by
  have hde : ∀ {p q : plus ⟶ minus} (h : p = q),
      dualCell (eqToHom h) = eqToHom (congrArg swapPath h.symm) := by
    intro p q h
    subst h
    exact dualCell_id p
  rw [topSimplex_map_σ, botSimplex_map_δ_zero, dualCell_comp, dualCell_comp,
    dualCell_whiskerRight, dualCell_unit, hde, hde]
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

/-- The inverse sends a mixed path from `minus` to `plus` of length `2 * n + 1`
to `[n]`. -/
theorem topSimplexIso_inverse_obj (p : minus ⟶ plus) :
    topSimplexIso.inverse.obj p = TopPreserving.mk (p.length / 2) := by
  obtain ⟨X, rfl⟩ := topSimplex_obj_bijective.surjective p
  rw [length_topSimplex_obj]
  have hdiv : (2 * X.obj.len + 1) / 2 = X.obj.len := by omega
  rw [hdiv]
  exact topSimplexIso.objEquiv.left_inv X

/-- The inverse sends `(gf)ⁿg` to `[n]`. -/
@[simp]
theorem topSimplexIso_inverse_obj_loopPow_comp_g (n : ℕ) :
    topSimplexIso.inverse.obj ((g ≫ f).loopPow n ≫ g) = TopPreserving.mk n := by
  rw [← topSimplex_obj_mk n]
  exact topSimplexIso.objEquiv.left_inv (TopPreserving.mk n)

/-- The inverse sends the generating right adjoint `g` to `[0]`. -/
@[simp]
theorem topSimplexIso_inverse_obj_g :
    topSimplexIso.inverse.obj g = TopPreserving.mk 0 := by
  rw [← topSimplex_obj_zero]
  exact topSimplexIso.objEquiv.left_inv (TopPreserving.mk 0)

/-- The inverse realization sends `g ◁ unit` to `TopPreserving.δ 0`. -/
theorem topSimplexIso_inverse_map_whiskerLeft_unit :
    topSimplexIso.inverse.map (g ◁ unit) =
      eqToHom (by rw [Strict.comp_id, topSimplexIso_inverse_obj_g]) ≫
        TopPreserving.δ (0 : Fin 1) ≫
        eqToHom (by
          have h1 : g ≫ (f ≫ g) = (g ≫ f).loopPow 1 ≫ g := by
            erw [Quiver.Path.loopPow_one, Strict.assoc]
          rw [h1, topSimplexIso_inverse_obj_loopPow_comp_g]) := by
  apply topSimplex.map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  have hc := Functor.congr_hom topSimplexIso.counit_eq (g ◁ unit)
  simp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map] at hc
  -- Identify `topSimplexIso.functor` with `topSimplex` in the counit naturality equation.
  change topSimplex.map (topSimplexIso.inverse.map (g ◁ unit)) = _ at hc
  rw [hc, topSimplex_map_δ_zero_zero]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

/-- The inverse realization sends `counit ▷ g` to `TopPreserving.σ 0`. -/
theorem topSimplexIso_inverse_map_counit_whiskerRight :
    topSimplexIso.inverse.map (counit ▷ g) =
      eqToHom (by
        erw [← Quiver.Path.loopPow_one (g ≫ f)]
        exact topSimplexIso_inverse_obj_loopPow_comp_g 1) ≫
        TopPreserving.σ (0 : Fin 1) ≫
        eqToHom (by rw [Strict.id_comp, topSimplexIso_inverse_obj_g]) := by
  apply topSimplex.map_injective
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  have hc := Functor.congr_hom topSimplexIso.counit_eq (counit ▷ g)
  simp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map] at hc
  -- Identify `topSimplexIso.functor` with `topSimplex` in the counit naturality equation.
  change topSimplex.map (topSimplexIso.inverse.map (counit ▷ g)) = _ at hc
  rw [hc, topSimplex_map_σ_zero_zero]
  apply eq_of_heq
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]

end TauCeti.WalkingAdjunction
