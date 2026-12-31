/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SolvableClosure
public import TauCeti.NumberTheory.NumberField.Anabelian.FullDecomposition
import TauCeti.Examples.FieldTheory.SolvableClosure
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Decomposition groups in the maximal solvable extension of `ℚ`

Let `ℚ^sol` be the maximal solvable extension of `ℚ` in `ℚ^alg`. Its Galois group over `ℚ` is a
proper quotient of the absolute Galois group of `ℚ`, because the roots of `X⁵ - X - 1` are not in
`ℚ^sol`. Nevertheless the decomposition group of each finite place of `ℚ^sol` is the full absolute
Galois group of the completion of `ℚ`.
-/

public section

open AbsoluteValue MulAction NumberField

namespace TauCeti

/-- The absolute Galois group of `ℚ` has a nontrivial element that acts trivially on the maximal
solvable extension of `ℚ`. -/
theorem not_injective_restrictNormalHom_solvableClosure_rat :
    ¬ Function.Injective (AlgEquiv.restrictNormalHom (solvableClosure ℚ (AlgebraicClosure ℚ)) :
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* _) := fun h ↦ by
  rw [← MonoidHom.ker_eq_bot_iff, IntermediateField.restrictNormalHom_ker] at h
  exact solvableClosure_rat_ne_top (IntermediateField.fixingSubgroup_eq_bot_iff.mp h)

/-- The decomposition group of a finite place `w` of the maximal solvable extension of `ℚ` is the
absolute Galois group of the completion of `ℚ` at the place below `w`. -/
example (w : Place (solvableClosure ℚ (AlgebraicClosure ℚ)))
    (hw : IsNonarchimedean (w.under ℚ).val) :
    Nonempty (Field.absoluteGaloisGroup
        ((Place.finitePlaceEquiv ℚ ⟨w.under ℚ, hw⟩).maximalIdeal.adicCompletion ℚ) ≃ₜ*
      stabilizer (Gal(solvableClosure ℚ (AlgebraicClosure ℚ)/ℚ)) w) :=
  let ⟨_, φ, _⟩ := Place.exists_absoluteGaloisGroup_continuousMulEquiv_stabilizer (w := w)
    (v := (Place.finitePlaceEquiv ℚ ⟨w.under ℚ, hw⟩).maximalIdeal)
    (by rw [FinitePlace.mk_maximalIdeal, Place.toPlace_finitePlaceEquiv])
  ⟨φ⟩

end TauCeti
