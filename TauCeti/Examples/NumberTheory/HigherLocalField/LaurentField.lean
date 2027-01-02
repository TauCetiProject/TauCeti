/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.HigherLocalField.LaurentField
import Mathlib.RingTheory.Valuation.ValuativeRel.Trivial

/-!
# Examples of higher local fields

The fields `𝔽_q((t₁))((t₂))` and `ℚ_[p]((X))` are two-dimensional local fields. They are of
different types: the residue field `𝔽_q((t₁))` of the first has positive characteristic, and the
residue field `ℚ_[p]` of the second has characteristic zero. On the other hand `ℚ_[p]` with its
trivial valuation is not a one-dimensional local field, because the definition requires a nontrivial
valuation.
-/

public section

open ValuativeRel
open scoped WithZero

namespace TauCeti

/-- For a finite field `k`, the field `k((t₁))((t₂))` is a two-dimensional local field. -/
example (k : Type*) [Field k] [Finite k] :
    IsHigherLocalField 2 (LaurentField (LaurentField k)) :=
  isHigherLocalField_laurentField (isHigherLocalField_one_laurentField_iff.2 ‹_›)

/-- A field with its trivial valuation, for instance `ℚ_[p]`, is not a local field of positive
dimension. -/
example {K : Type*} [Field K] [DecidableEq K] (n : ℕ) :
    ¬ @IsHigherLocalField (n + 1) K _ trivialRel := by
  let _ : ValuativeRel K := trivialRel
  have : (1 : Valuation K ℤᵐ⁰).Compatible := by
    convert! Valuation.Compatible.ofValuation (1 : Valuation K ℤᵐ⁰)
    exact trivialRel_eq_ofValuation_one
  exact fun h ↦ not_isNontrivial_of_trivialRel (Γ := ℤᵐ⁰) (h.isNontrivial_iff.2 n.succ_ne_zero)

variable (p : ℕ) [Fact p.Prime]

/-- The field `ℚ_[p]` is a one-dimensional local field. -/
example : IsHigherLocalField 1 ℚ_[p] := isHigherLocalField_one_iff.2 inferInstance

/-- The field `ℚ_[p]((X))` is a two-dimensional local field. -/
example : IsHigherLocalField 2 (LaurentField ℚ_[p]) :=
  isHigherLocalField_laurentField (isHigherLocalField_one_iff.2 inferInstance)

/-- The residue field of `ℚ_[p]((X))` has characteristic zero. -/
example : CharZero 𝓀[LaurentField ℚ_[p]] :=
  charZero_of_injective_ringHom (f := ((LaurentField.residueFieldEquiv ℚ_[p]).symm : ℚ_[p] →+* _))
    (LaurentField.residueFieldEquiv ℚ_[p]).symm.injective

end TauCeti
