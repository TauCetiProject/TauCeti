/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Basic.Complex.Basic

/-!
# The complex numbers are uncountable

Mathlib computes `#ℂ = 𝔠` (`Cardinal.mk_complex`) and registers `Uncountable ℝ`, but provides no
`Uncountable ℂ` instance. Results stated over an uncountable algebraically closed field, such as
Schur's lemma for irreducible smooth representations of countable dimension, need it to apply to
complex representations.
-/

public section

/-- The complex numbers are uncountable, since the reals embed in them. -/
instance Complex.instUncountable : Uncountable ℂ :=
  Complex.ofReal_injective.uncountable
