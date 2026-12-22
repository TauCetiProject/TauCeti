/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.FieldTheory.Place.GlobalField

import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.InfinitePlace
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The product formula family of a number field

The places of a number field `K`, with the exponent `mult w` (`1` at a real place, `2` at a
complex place) at an infinite place `w` and the exponent `1` at a finite place, form a product
formula family (`TauCeti.isProductFormulaFamily_numberField`). The product formula is Mathlib's
`NumberField.prod_abs_eq_one`; the members are pairwise inequivalent because equivalent infinite
places, and equivalent finite places, are equal, and an infinite place is archimedean while a
finite place is not.

This is the product formula family with which a number field satisfies the axioms of Artin and
Whaples, and since its infinite places are archimedean, a number field is a global field
(`TauCeti.isGlobalField_of_numberField`). With the exponent `1` at a complex place the product
formula fails: for `x = 3 / (1 + i)` in `ℚ(i)` the product is `(3 / √2) · 2 · (1 / 9) ≠ 1`.

## References

* E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula for
  valuations*, Bull. Amer. Math. Soc. 51 (1945), 469–492.
-/

public section

open NumberField

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K]

/-- **The product formula family of a number field**: its infinite places, with exponent
`mult w`, together with its finite places, with exponent `1`. -/
theorem isProductFormulaFamily_numberField :
    IsProductFormulaFamily
      (Sum.elim (fun w : InfinitePlace K ↦ w.val) fun w : FinitePlace K ↦ w.val)
      (Sum.elim (fun w ↦ (w.mult : ℝ)) fun _ ↦ 1) where
  isNontrivial
    | .inl w => w.isNontrivial
    | .inr w => w.isNontrivial
  not_isEquiv
    | .inl w, .inl u, hne, h => hne (congrArg Sum.inl (InfinitePlace.eq_iff_isEquiv.2 h))
    | .inl w, .inr u, _, h => w.not_isEquiv_finitePlace u h
    | .inr w, .inl u, _, h => w.not_isEquiv_infinitePlace u h
    | .inr w, .inr u, hne, h => hne (congrArg Sum.inr (FinitePlace.eq_iff_isEquiv.2 h))
  exponent_pos
    | .inl _ => Nat.cast_pos.2 InfinitePlace.mult_pos
    | .inr _ => one_pos
  hasFiniteMulSupport hx := hasFiniteMulSupport_sum_type (Set.toFinite _)
    (FinitePlace.hasFiniteMulSupport hx)
  finprod_rpow_eq_one {x} hx := by
    have hfin : Function.HasFiniteMulSupport fun w : FinitePlace K ↦ w.val x ^ (1 : ℝ) := by
      simpa only [Real.rpow_one, ← FinitePlace.coe_apply] using FinitePlace.hasFiniteMulSupport hx
    rw [finprod_sum_type _ (Set.toFinite _) hfin, finprod_eq_prod_of_fintype]
    simpa only [Sum.elim_inl, Sum.elim_inr, Real.rpow_natCast, Real.rpow_one,
      ← InfinitePlace.coe_apply, ← FinitePlace.coe_apply] using prod_abs_eq_one hx

/-- **A number field is a global field**: its product formula family
(`TauCeti.isProductFormulaFamily_numberField`) has archimedean members, the infinite places, and
an archimedean absolute value satisfies Axiom 2. -/
instance isGlobalField_of_numberField : IsGlobalField K :=
  IsGlobalField.of_isProductFormulaFamily (isProductFormulaFamily_numberField K)
    (i := .inl (Classical.arbitrary (InfinitePlace K)))
    (AbsoluteValue.satisfiesAxiomTwo_of_not_isNonarchimedean (InfinitePlace.not_isNonarchimedean _))

end TauCeti
