/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Horizontal

/-!
# Realization of ordinal right whiskering

Realizing ordinal sum reverses its factors. Consequently, right whiskering an
augmented simplex map realizes to left whiskering its walking-adjunction cell.
The formulas include empty ordinals and keep the path boundary transports explicit.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.

Reuse Robin Carlier's ordinal-sum tensor product in Mathlib and the concrete
inverse of the positive simplex realization.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial

/-- Realization turns ordinal sum into path composition with reversed factors. -/
@[simp]
theorem plusSimplex_obj_tensor (X Y : AugmentedSimplexCategory) :
    plusSimplex.obj (X ⊗ Y) = plusSimplex.obj Y ≫ plusSimplex.obj X := by
  apply plusOrdinal.bijective_obj.injective
  rw [plusOrdinal_obj_plusSimplex_obj]
  rw [plusOrdinal_obj_comp, plusOrdinal_obj_plusSimplex_obj,
    plusOrdinal_obj_plusSimplex_obj]

/-- Right whiskering an ordinal map realizes to left whiskering its cell.
Both the ordinal map and the fixed ordinal may have empty boundaries. -/
theorem plusSimplex_map_whiskerRight {X Y : AugmentedSimplexCategory}
    (α : X ⟶ Y) (R : AugmentedSimplexCategory) :
    plusSimplex.map (α ▷ R) = eqToHom (plusSimplex_obj_tensor X R) ≫
      plusSimplex.obj R ◁ plusSimplex.map α ≫
        eqToHom (plusSimplex_obj_tensor Y R).symm := by
  apply plusOrdinal.map_injective
  simp only [Functor.map_comp, eqToHom_map, plusOrdinal_map_whiskerLeft]
  have hα := Functor.congr_hom plusSimplex_comp_plusOrdinal α
  have hαR := Functor.congr_hom plusSimplex_comp_plusOrdinal (α ▷ R)
  simp only [Functor.comp_map, Functor.id_map] at hα hαR
  rw [hαR, hα]
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.eqToHom_whiskerRight,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (congr_arg_heq (fun Z : AugmentedSimplexCategory ↦ α ▷ Z)
    (plusOrdinal_obj_plusSimplex_obj R)).symm

end TauCeti.WalkingAdjunction
