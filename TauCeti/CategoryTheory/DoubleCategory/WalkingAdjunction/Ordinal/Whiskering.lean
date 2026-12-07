/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction.OrdinalSum

/-!
# Ordinal interpretation of right whiskering

The functor interpreting an alternating positive endopath with `n` pairs is left
ordinal sum with the ordinal of cardinality `n`. This is an equality of functors,
including their action on maps from the empty ordinal. Consequently right
whiskering a cell by that path adds a fixed block of `n` bottom vertices to its
ordinal interpretation. All cell formulas use equality transports on their
boundaries.

The fixed block comes first even though the whiskering path comes last:
composition of paths is in diagrammatic order, and each new pair adjoins a
bottom vertex.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum tensor product and its associator in Mathlib.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory
open TauCeti.AugmentedSimplexCategory _root_.AugmentedSimplexCategory

/-- The interpretation of `n` positive alternating pairs is left ordinal sum
with the ordinal having `n` elements, on all objects and maps. -/
theorem ordinalInterpretation_map_loopPow_eq_tensorLeft (n : ℕ) :
    (ordinalInterpretation.map ((f ≫ g).loopPow n)).toFunctor = tensorLeft (ofCard n) := by
  induction n with
  | zero =>
    erw [Quiver.Path.loopPow_zero, ordinalInterpretation.map_id]
    -- Tensoring with the empty ordinal preserves objects, and both unitor components
    -- are identities by definition in the empty and nonempty cases.
    exact (Functor.ext_of_iso (leftUnitorNatIso AugmentedSimplexCategory)
      (fun X ↦ by cases X <;> rfl) (fun X ↦ by cases X <;> rfl)).symm
  | succ n ih =>
    have hc : (ordinalInterpretation.map ((f ≫ g).loopPow (n + 1))).toFunctor =
        (ordinalInterpretation.map ((f ≫ g).loopPow n)).toFunctor ⋙
          (adjoinBot ⋙ forgetBot) := by
      erw [Quiver.Path.loopPow_succ, ordinalInterpretation.map_comp,
        ordinalInterpretation.map_comp f g, ordinalInterpretation_map_f,
        ordinalInterpretation_map_g]
      -- Cat composition composes the underlying functors in diagrammatic order.
      rfl
    have hcard : ofCard 1 ⊗ ofCard n = ofCard (n + 1) := by
      rw [← ofCard_card (ofCard 1 ⊗ ofCard n), card_tensorObj,
        card_ofCard, card_ofCard, Nat.add_comm 1 n]
    have h₁ := congrArg (fun H : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory ↦
      H ⋙ (adjoinBot ⋙ forgetBot)) ih
    have h₂ := congrArg (fun H ↦ tensorLeft (ofCard n) ⋙ H)
      adjoinBot_forgetBot_eq_tensorLeft
    exact hc.trans (h₁.trans (h₂.trans ((tensorLeft_tensor _ _).symm.trans
      (congrArg tensorLeft hcard))))

/-- Every positive endopath acts by adding its interpreted ordinal on the left.
The equality controls the functor on arbitrary ordinal maps. -/
theorem ordinalInterpretation_map_eq_tensorLeft (p : plus ⟶ plus) :
    (ordinalInterpretation.map p).toFunctor = tensorLeft (plusOrdinal.obj p) := by
  obtain ⟨X, rfl⟩ := plusSimplex_obj_bijective.surjective p
  rw [← ofCard_card X, plusSimplex_obj_ofCard, plusOrdinal_obj_loopPow]
  exact ordinalInterpretation_map_loopPow_eq_tensorLeft X.card

/-- Interpreting concatenation reverses the two factors of ordinal sum. -/
@[simp]
theorem plusOrdinal_obj_comp (p q : plus ⟶ plus) :
    plusOrdinal.obj (p ≫ q) = plusOrdinal.obj q ⊗ plusOrdinal.obj p := by
  rw [plusOrdinal_obj]
  erw [ordinalInterpretation.map_comp, Cat.Hom.comp_obj]
  rw [ordinalInterpretation_map_eq_tensorLeft]
  -- Evaluation at the empty ordinal gives plusOrdinal; tensorLeft.obj is tensorObj.
  rfl

/-- Right whiskering fixes a first block and applies the original interpreted
cell on the second block. The statement includes empty paths on every boundary. -/
-- Apply explicitly: bicategory simp rules also expand whiskering into coherence maps.
theorem plusOrdinal_map_whiskerRight {p q : plus ⟶ plus}
    (α : p ⟶ q) (r : plus ⟶ plus) :
    plusOrdinal.map (α ▷ r) =
      eqToHom (plusOrdinal_obj_comp p r) ≫
        (plusOrdinal.obj r ◁ plusOrdinal.map α) ≫
          eqToHom (plusOrdinal_obj_comp q r).symm := by
  rw [plusOrdinal_map]
  simp only [Pseudofunctor.map₂_whisker_right,
    StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app,
    Cat.eqToHom_app, Cat.whiskerRight_app]
  apply eq_of_heq
  -- The Cat object wrappers must be reduced to match these boundary transports.
  erw [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact Functor.hcongr_hom (ordinalInterpretation_map_eq_tensorLeft r)
    (plusOrdinal.map α)

end TauCeti.WalkingAdjunction
