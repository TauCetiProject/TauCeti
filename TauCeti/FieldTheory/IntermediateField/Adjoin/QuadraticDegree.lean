/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Relrank
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Relative degree of adjoining a square root

Adjoining an element whose square is in an intermediate field gives an extension of
relative degree dividing two, without a finiteness assumption on the intermediate field
itself. This form is useful for iterating quadratic adjunctions in a common ambient field.
-/

public section

namespace IntermediateField

/-- Adjoining `x` to `F` has relative degree dividing two if `x²` is already in `F`.
This includes inseparable quadratic extensions. -/
theorem relfinrank_sup_adjoin_simple_dvd_two {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) {x : L} (hx : x ^ 2 ∈ F) :
    F.relfinrank (F ⊔ K⟮x⟯) ∣ 2 := by
  have hE : extendScalars (le_sup_left : F ≤ F ⊔ K⟮x⟯) = F⟮x⟯ := by
    apply restrictScalars_injective K
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]
  rw [relfinrank_eq_finrank_of_le le_sup_left, hE]
  let a : F := ⟨x ^ 2, hx⟩
  let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C a
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C a (by decide)
  have hroot : Polynomial.aeval x p = 0 := by simp [p, a, algebraMap_apply]
  have hle := TauCeti.IntermediateField.finrank_adjoin_simple_le_natDegree hp.ne_zero hroot
  have hd : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C a
  have : FiniteDimensional F F⟮x⟯ :=
    adjoin.finiteDimensional (IsAlgebraic.isIntegral ⟨p, hp.ne_zero, hroot⟩)
  have hpos : 0 < Module.finrank F F⟮x⟯ := Module.finrank_pos
  rw [hd] at hle
  interval_cases Module.finrank F F⟮x⟯ <;> decide

end IntermediateField
