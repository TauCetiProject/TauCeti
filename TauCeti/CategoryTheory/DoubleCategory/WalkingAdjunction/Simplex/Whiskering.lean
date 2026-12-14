/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Simplex.Horizontal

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

/-- Right whiskering an ordinal map realizes to left whiskering its cell.
Both the ordinal map and the fixed ordinal may have empty boundaries. -/
@[simp]
theorem plusSimplex_map_whiskerRight {X Y : AugmentedSimplexCategory}
    (α : X ⟶ Y) (R : AugmentedSimplexCategory) :
    plusSimplex.map (α ▷ R) = eqToHom (plusSimplex_obj_tensor X R) ≫
      plusSimplex.obj R ◁ plusSimplex.map α ≫
        eqToHom (plusSimplex_obj_tensor Y R).symm := by
  simpa only [tensorHom_id, plusSimplex.map_id, Bicategory.id_whiskerRight,
    Category.id_comp, Category.assoc] using plusSimplex_map_tensorHom α (𝟙 R)

end TauCeti.WalkingAdjunction
