/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal

/-!
# Bottom-preserving ordinal maps from mixed walking-adjunction cells

Evaluate the finite-ordinal interpretation of a path from `plus` to `minus` at
the empty ordinal. The result lies in the category of bottom-preserving simplex
maps. The path `(fg)ⁿf` gives `[n]`, and this is a bijection on objects.

The functor `botOrdinal` supplies the cells-to-ordinals direction of the mixed
hom-category comparison. Appending `f` to a positive endopath corresponds to
adjoining a bottom vertex; appending `g` to a mixed path forgets bottom
preservation. The corresponding cell formulas describe these two whiskerings.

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
    rfl
  map_comp α β := by
    rw [ordinalInterpretation.map₂_comp]
    rfl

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
  -- Cat's object formulas need the concrete categories behind the named endpoints.
  erw [Cat.Hom.comp_obj, ordinalInterpretation_map_f, plusOrdinal_obj]

/-- Appending the right adjoint forgets bottom preservation. -/
theorem plusOrdinal_obj_comp_g (p : plus ⟶ minus) :
    plusOrdinal.obj (p ≫ g) = forgetBot.obj (botOrdinal.obj p) := by
  rw [plusOrdinal_obj, ordinalInterpretation.map_comp]
  -- Cat's object formulas need the concrete categories behind the named endpoints.
  erw [Cat.Hom.comp_obj, ordinalInterpretation_map_g, botOrdinal_obj]

/-- The path with `n` alternating pairs followed by `f` gives the ordinal `[n]`. -/
@[simp]
theorem botOrdinal_obj_loopPow_comp_f (n : ℕ) :
    botOrdinal.obj ((f ≫ g).loopPow n ≫ f) = BotPreserving.mk n := by
  rw [botOrdinal_obj_comp_f, plusOrdinal_obj_loopPow]
  cases n <;> rfl

/-- The generating left adjoint gives the one-vertex ordinal. -/
@[simp]
theorem botOrdinal_obj_f : botOrdinal.obj f = BotPreserving.mk 0 := by
  have h := botOrdinal_obj_loopPow_comp_f 0
  -- The category identity is the empty free path, so its left unit law applies.
  erw [Quiver.Path.loopPow_zero, Category.id_comp] at h
  exact h

/-- The ordinal dimension of a mixed path is its number of alternating pairs. -/
theorem botOrdinal_obj_eq (p : plus ⟶ minus) :
    botOrdinal.obj p = BotPreserving.mk (p.length / 2) := by
  have hp : (f ≫ g).loopPow (p.length / 2) ≫ f = p := by
    apply WalkingAdjunctionQuiver.length_injective
    have h := p.walkingAdjunction_length_mod_two
    -- Normalize the named bicategory objects and the free-path composition.
    change p.length % 2 = 1 at h
    erw [Quiver.Path.length_comp, Quiver.Path.length_loopPow, Quiver.Path.length_comp,
      length_f]
    omega
  conv_lhs => rw [← hp]
  exact botOrdinal_obj_loopPow_comp_f _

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
    apply WalkingAdjunctionQuiver.length_injective
    have hp := p.walkingAdjunction_length_mod_two
    have hq := q.walkingAdjunction_length_mod_two
    -- Both named endpoints reduce to the distinct generating-quiver objects.
    change p.length % 2 = 1 at hp
    change q.length % 2 = 1 at hq
    -- Projection from the wide subcategory and simplex object computes to the index.
    change p.length / 2 = q.length / 2 at hlen
    omega
  · intro X
    exact ⟨_, botOrdinal_obj_loopPow_comp_f_obj X⟩

/-- The alternating path indexed by the dimension of its mixed ordinal is the original path. -/
@[simp]
theorem loopPow_comp_f_botOrdinal_obj (p : plus ⟶ minus) :
    (f ≫ g).loopPow (botOrdinal.obj p).obj.len ≫ f = p := by
  apply botOrdinal_obj_bijective.injective
  exact botOrdinal_obj_loopPow_comp_f_obj _

/-- Whiskering a positive cell by `f` freely adjoins a bottom vertex to its ordinal map. -/
theorem botOrdinal_map_whiskerRight_f {p q : plus ⟶ plus} (α : p ⟶ q) :
    botOrdinal.map (α ▷ f) = eqToHom (botOrdinal_obj_comp_f p) ≫
      adjoinBot.map (plusOrdinal.map α) ≫ eqToHom (botOrdinal_obj_comp_f q).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [botOrdinal_map]
  simp only [Pseudofunctor.map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv]
  -- Evaluation in Cat needs the concrete categories hidden by the endpoint names.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Cat.eqToHom_app, Cat.whiskerRight_app]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  erw [ordinalInterpretation_map_f]
  rfl

/-- Whiskering a mixed cell by `g` forgets bottom preservation of its ordinal map. -/
theorem plusOrdinal_map_whiskerRight_g {p q : plus ⟶ minus} (α : p ⟶ q) :
    plusOrdinal.map (α ▷ g) = eqToHom (plusOrdinal_obj_comp_g p) ≫
      forgetBot.map (botOrdinal.map α) ≫ eqToHom (plusOrdinal_obj_comp_g q).symm := by
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rw [plusOrdinal_map]
  simp only [Pseudofunctor.map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso,
    eqToIso.hom, eqToIso.inv]
  -- Evaluation in Cat needs the concrete categories hidden by the endpoint names.
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Cat.eqToHom_app, Cat.whiskerRight_app]
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  erw [ordinalInterpretation_map_g]
  rfl

/-- The unit whiskered by `f` inserts a vertex above the bottom vertex. -/
@[simp]
theorem botOrdinal_map_unit_whiskerRight :
    botOrdinal.map (unit ▷ f) = BotPreserving.δ (0 : Fin 1) := by
  apply BotPreserving.hom_ext'
  ext i : 2
  -- The source path evaluates to the one-vertex ordinal.
  change Fin 1 at i
  obtain rfl := Fin.eq_zero i
  exact (BotPreserving.hom_toOrderHom_zero _).trans
    (BotPreserving.hom_toOrderHom_zero _).symm

/-- Whiskering the counit by `f` collapses the two vertices to the bottom vertex. -/
@[simp]
theorem botOrdinal_map_whiskerLeft_counit :
    botOrdinal.map (f ◁ counit) = BotPreserving.σ (0 : Fin 1) := by
  apply BotPreserving.hom_ext'
  ext i : 2
  -- The target path evaluates to the one-vertex ordinal.
  change (_ : Fin 1) = _
  exact Subsingleton.elim _ _

end TauCeti.WalkingAdjunction
