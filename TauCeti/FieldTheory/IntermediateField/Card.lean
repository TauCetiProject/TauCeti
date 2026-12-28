/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.Galois.SubfieldDictionary
import TauCeti.GroupTheory.Index.Bounded

/-!
# Counting intermediate fields

A finite separable extension of degree `n` has at most `2 ^ n` intermediate fields.
The interval version counts subfields of an embedded extension without requiring the
ambient field to be algebraic. This bounds the number of fields that can yield the same
extension after adjoining a prescribed element.

The statement and coset argument follow Luke Sernau's *abc-lean* (with Claude, proofs
credited to Levent Alpöge et al. with Claude), commit
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, `src/Lib/NumberField/Ideal/Kummer.lean`,
`IntermediateField.cardLE_Iic`. The proof here uses the subfield dictionary in the normal
closure to remove the Galois hypothesis on the ambient extension.
-/

public section

namespace IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

variable (F L) in
/-- A finite separable extension of degree `n` has at most `2 ^ n` intermediate fields. -/
theorem card_le_two_pow_finrank [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    ENat.card (IntermediateField F L) ≤ ↑(2 ^ Module.finrank F L : ℕ) := by
  let φ := (normalClosure.algHomEquiv F L (AlgebraicClosure F)).symm IsAlgClosed.lift
  let e := φ.intermediateFieldEquivSubgroup.toEquiv.trans OrderDual.ofDual
  have hdeg : φ.fieldRange.fixingSubgroup.index = Module.finrank F L := by
    rw [← finrank_eq_fixingSubgroup_index, φ.equivFieldRange.toLinearEquiv.finrank_eq]
  rw [ENat.card_congr e, ENat.card_coe_set_eq, ← hdeg]
  exact φ.fieldRange.fixingSubgroup.encard_Ici_le_two_pow_index

/-- All intermediate fields contained in a finite separable subextension of degree `n`
form a finite set of size at most `2 ^ n`, even in an infinite ambient extension. -/
theorem encard_Iic_le_two_pow_finrank (E : IntermediateField F L)
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    (Set.Iic E).encard ≤ ↑(2 ^ Module.finrank F E : ℕ) := by
  rw [← ENat.card_coe_set_eq, ← ENat.card_congr E.liftOrderIso.toEquiv]
  exact card_le_two_pow_finrank F E

end IntermediateField
