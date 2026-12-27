/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.IsSupported
public import Mathlib.CategoryTheory.Retract

/-!
# Strict support of homological complexes

Let `e : c.Embedding c'` be an embedding of complex shapes. A homological complex `K` of shape `c'`
is strictly supported on `e` (`HomologicalComplex.IsStrictlySupported`) when its terms vanish
outside the image of `e`. This file shows that strict support passes to retracts. The strict
bounds `CochainComplex.IsStrictlyGE` and `CochainComplex.IsStrictlyLE` of cochain complexes
indexed by `ℤ` are special cases.

## Main results

* `CategoryTheory.Retract.isStrictlySupported`: a retract of a complex strictly supported on `e`
  is strictly supported on `e`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Retract

variable {A : Type*} [Category* A] [HasZeroMorphisms A] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} {K L : HomologicalComplex A c'}

/-- A retract of a complex strictly supported on an embedding `e` of complex shapes is strictly
supported on `e`: in each degree it is a retract, hence a quotient, of a zero object. For cochain
complexes indexed by `ℤ` this says that a retract keeps the strict bounds
`CochainComplex.IsStrictlyGE` and `CochainComplex.IsStrictlyLE`. -/
theorem isStrictlySupported (h : Retract K L) (e : c.Embedding c') [L.IsStrictlySupported e] :
    K.IsStrictlySupported e where
  isZero i' hi' :=
    (L.isZero_X_of_isStrictlySupported e i' hi').of_epi (h.map (HomologicalComplex.eval _ _ i')).r

end CategoryTheory.Retract
