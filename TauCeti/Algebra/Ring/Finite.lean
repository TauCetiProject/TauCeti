/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.LittleWedderburn

/-!
# Promoting finite associative non-associative rings to fields

A finite nontrivial `NonAssocRing` with `NoZeroDivisors` whose multiplication is associative is a
`Field` by Wedderburn's little theorem (`Finite.isDomain_to_isField`). This file packages that
promotion as `TauCeti.fieldOfFiniteOfAssoc`, together with `rfl` agreement lemmas for `(+)`, `(-)`,
subtraction, `(*)`, `1`, and `0` so callers do not rely on definitional unfolding.

## Main definitions

* `TauCeti.fieldOfFiniteOfAssoc`: promotes a finite nontrivial associative `NonAssocRing` with no
  zero divisors to a `Field`.

## Main results

* `TauCeti.fieldOfFiniteOfAssoc_add`, `TauCeti.fieldOfFiniteOfAssoc_neg`,
  `TauCeti.fieldOfFiniteOfAssoc_sub`, `TauCeti.fieldOfFiniteOfAssoc_mul`,
  `TauCeti.fieldOfFiniteOfAssoc_one`, `TauCeti.fieldOfFiniteOfAssoc_zero`: `rfl` agreement lemmas
  between the promoted `Field` operations and the existing `NonAssocRing` operations.
-/

public section

namespace TauCeti

/-- Promote a finite associative `NonAssocRing` with no zero divisors to a `Field`.
The accompanying `rfl` lemmas `fieldOfFiniteOfAssoc_add`, `fieldOfFiniteOfAssoc_neg`,
`fieldOfFiniteOfAssoc_sub`, `fieldOfFiniteOfAssoc_mul`, `fieldOfFiniteOfAssoc_one`, and
`fieldOfFiniteOfAssoc_zero` witness that its `(+)`, `(-)`, subtraction, `(*)`, `1`, and `0`
agree with the existing `NonAssocRing A` operations. -/
@[instance_reducible]
noncomputable def fieldOfFiniteOfAssoc {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z)) :
    Field A :=
  let : Ring A := { (inferInstance : NonAssocRing A) with mul_assoc := hassoc }
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  (Finite.isDomain_to_isField A).toField

/-- Multiplication in `fieldOfFiniteOfAssoc` agrees with the existing `NonAssocRing`
multiplication. -/
theorem fieldOfFiniteOfAssoc_mul {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x y : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; x * y) = x * y :=
  (rfl)

/-- `1` in `fieldOfFiniteOfAssoc` agrees with the existing `NonAssocRing` identity. -/
theorem fieldOfFiniteOfAssoc_one {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z)) :
    (letI := fieldOfFiniteOfAssoc hassoc; (1 : A)) = (1 : A) :=
  (rfl)

/-- `0` in `fieldOfFiniteOfAssoc` agrees with the existing `NonAssocRing` zero. -/
theorem fieldOfFiniteOfAssoc_zero {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z)) :
    (letI := fieldOfFiniteOfAssoc hassoc; (0 : A)) = (0 : A) :=
  (rfl)

/-- Addition in `fieldOfFiniteOfAssoc` agrees with the existing `NonAssocRing` addition. -/
theorem fieldOfFiniteOfAssoc_add {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x y : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; x + y) = x + y :=
  (rfl)

/-- Negation in `fieldOfFiniteOfAssoc` agrees with the existing `NonAssocRing` negation. -/
theorem fieldOfFiniteOfAssoc_neg {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; -x) = -x :=
  (rfl)

/-- Subtraction in `fieldOfFiniteOfAssoc` agrees with the existing `NonAssocRing`
subtraction. -/
theorem fieldOfFiniteOfAssoc_sub {A : Type*} [NonAssocRing A] [Finite A]
    [Nontrivial A] [NoZeroDivisors A] (hassoc : ∀ x y z : A, x * y * z = x * (y * z))
    (x y : A) :
    (letI := fieldOfFiniteOfAssoc hassoc; x - y) = x - y :=
  (rfl)

end TauCeti
