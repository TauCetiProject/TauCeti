/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.MinusSimplex
public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Ordinal.Negative

/-!
# The concrete inverse of negative simplex realization

The inverse of `minusSimplexIso` is `minusOrdinal`, the interpretation obtained
by reversing cells and evaluating positive paths at the empty ordinal.
Thus the negative hom-category's simplex isomorphism retains the concrete
finite-ordinal interpretation on every cell, as well as on objects.
Both composites are equal to identity functors, including at empty paths and
empty ordinals. In particular, the concrete interpretation is full and faithful.

The comparison reuses the positive realization's inverse laws and the strict
cell-reversal isomorphism `homDuality`; it requires no second normal-form proof.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public noncomputable section

namespace TauCeti.WalkingAdjunction

open CategoryTheory

/-- Concrete negative interpretation recovers every realized opposite simplex
map, including maps with empty ordinal boundaries, as an equality of functors. -/
@[simp]
theorem minusSimplex_comp_minusOrdinal :
    minusSimplex ⋙ minusOrdinal = 𝟭 AugmentedSimplexCategoryᵒᵖ := by
  have hcopy : minusSimplex =
      plusSimplex.op ⋙ (dualHom plus plus).leftOp := by
    symm
    exact Functor.ext_of_iso minusSimplexCopyIso
      (fun X ↦ (minusSimplex_obj X).symm) (by simp)
  have hdual := (homDuality minus minus).counit_eq
  simp only [homDuality_functor, homDuality_inverse, dualHomInverse_minus_minus] at hdual
  rw [hcopy, minusOrdinal]
  -- Normalize exchanged endpoints before reassociating the hom-category functors.
  erw [Functor.assoc,
    ← Functor.assoc (dualHom plus plus).leftOp, hdual, Functor.id_comp]
  exact congrArg Functor.op plusSimplex_comp_plusOrdinal

/-- The strict inverse of negative realization is the concrete ordinal
interpretation on arbitrary presented cells, not only on alternating paths. -/
@[simp]
theorem minusSimplexIso_inverse_eq_minusOrdinal :
    minusSimplexIso.inverse = minusOrdinal := by
  apply minusSimplexIso.functor_comp_injective
  rw [← minusSimplexIso.unit_eq]
  simpa only [minusSimplexIso_functor] using minusSimplex_comp_minusOrdinal.symm

/-- Realization after negative ordinal interpretation fixes every negative
endopath and cell, as an equality of functors. -/
@[simp]
theorem minusOrdinal_comp_minusSimplex :
    minusOrdinal ⋙ minusSimplex = 𝟭 (minus ⟶ minus) := by
  rw [← minusSimplexIso_inverse_eq_minusOrdinal, ← minusSimplexIso_functor]
  exact minusSimplexIso.counit_eq

/-- Concrete negative ordinal interpretation is an isomorphism of categories,
so it is full, faithful and bijective on negative endopaths. -/
instance : minusOrdinal.IsIso := by
  rw [← minusSimplexIso_inverse_eq_minusOrdinal]
  exact minusSimplexIso.symm.isIso_functor

end TauCeti.WalkingAdjunction
