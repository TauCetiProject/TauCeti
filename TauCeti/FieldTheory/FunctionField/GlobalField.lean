/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.FunctionField
public import TauCeti.FieldTheory.FunctionField.Place.AbsoluteValue
public import TauCeti.FieldTheory.Place.GlobalField

import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Function fields over a finite field are global fields

Let `F` be an algebraic function field of one variable over a field `k`
(`TauCeti.IsFunctionField k F`). The absolute values `|f|_P = exp (- deg P * ord_P f)` of its
places (`TauCeti.Place.absVal`), each with exponent `1`, form a product formula family in the
sense of Artin and Whaples (`TauCeti.Place.isProductFormulaFamily_absVal`): they are nontrivial and
pairwise inequivalent, and their product formula says that a principal divisor has degree zero.

When `k` is finite, every member of this family satisfies Axiom 2 of Artin and Whaples
(`TauCeti.Place.satisfiesAxiomTwo_absVal`): it is nonarchimedean, discrete, and its residue field,
the residue field of the place, is finite over `k` and hence finite. Since a function field has a
place, `F` is a global field (`TauCeti.isGlobalField_of_isFunctionField`), and likewise for
Mathlib's `FunctionField k F` (`TauCeti.isGlobalField_of_functionField`). No separability of `F`
over a rational subfield is assumed.

These are theorems and not instances: the field `k` is not determined by `F`.

With exponent `log |k|` in place of `1`, the members become the normalized absolute values
`|k| ^ (- deg P * ord_P f)`; rescaling all exponents at once by a positive constant preserves the
product formula (`TauCeti.IsProductFormulaFamily.smul`).

## Main results

* `TauCeti.Place.isProductFormulaFamily_absVal`: the product formula family of a function field.
* `TauCeti.isGlobalField_of_isFunctionField`: a function field over a finite field is a global
  field.
* `TauCeti.isGlobalField_of_functionField`: the same for Mathlib's `FunctionField`.

## References

* E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula for
  valuations*, Bull. Amer. Math. Soc. 51 (1945), 469–492.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Springer, 2009, Theorem 1.4.11.
-/

public section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F]

namespace Place

variable [Algebra k F] (hF : IsFunctionField k F)
include hF

/-- **The product formula family of a function field**: the absolute values
`|f|_P = exp (- deg P * ord_P f)` of the places of `F / k`, each with exponent `1`. -/
theorem isProductFormulaFamily_absVal :
    IsProductFormulaFamily (fun P : Place k F ↦ P.absVal) fun _ ↦ 1 where
  isNontrivial P := P.isNontrivial_absVal hF
  not_isEquiv _ _ hPQ h := hPQ ((absVal_isEquiv_absVal_iff hF).1 h)
  exponent_pos _ := one_pos
  hasFiniteMulSupport hf := hasFiniteMulSupport_absVal hF hf
  finprod_rpow_eq_one hf := by
    simpa only [Real.rpow_one] using finprod_absVal_eq_one hF hf

/-- Over a finite field `k`, the absolute value of a place satisfies Axiom 2 of Artin and Whaples:
it is nonarchimedean, discrete and has finite residue field. -/
theorem satisfiesAxiomTwo_absVal [Finite k] (P : Place k F) : P.absVal.SatisfiesAxiomTwo :=
  (AbsoluteValue.satisfiesAxiomTwo_iff_of_isNonarchimedean (isNonarchimedean_absVal P)).2
    ⟨P.isDiscrete_absVal hF, P.hasFiniteResidueField_absVal hF⟩

end Place

/-- **A function field over a finite field is a global field.** Its places, with the absolute
values `exp (- deg P * ord_P f)`, form a product formula family
(`TauCeti.Place.isProductFormulaFamily_absVal`) every member of which satisfies Axiom 2. -/
theorem isGlobalField_of_isFunctionField (k : Type*) [Field k] [Finite k] [Algebra k F]
    (hF : IsFunctionField k F) : IsGlobalField F :=
  IsGlobalField.of_isProductFormulaFamily (Place.isProductFormulaFamily_absVal hF)
    (Place.satisfiesAxiomTwo_absVal hF (Place.nonempty hF).some)

/-- **A function field over a finite field is a global field**, for Mathlib's `FunctionField k F`,
finite over a chosen copy of `RatFunc k`. -/
theorem isGlobalField_of_functionField (k : Type*) [Field k] [Finite k] [Algebra (RatFunc k) F]
    [FunctionField k F] : IsGlobalField F :=
  -- Make `F` a `k`-algebra through `RatFunc k`; the tower then commutes by construction.
  letI : Algebra k F := ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k))).toAlgebra
  haveI : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq' rfl
  isGlobalField_of_isFunctionField k (isFunctionField_iff_functionField.2 ‹_›)

end TauCeti
