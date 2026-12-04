/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.MixedComplex.Basic

/-!
# Examples of mixed complexes

Examples of mixed complexes (`TauCeti.MixedComplex`):

* `k` in degree `0` with `b = B = 0` is a mixed complex;
* `k` in degree `-1` with zero operators is a mixed complex with `H_{-1} = k`; a mixed complex
  graded by `ℕ`, extended by zero, cannot model it.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 5.
-/

public section

open CategoryTheory

namespace TauCeti.Examples.MixedComplex

variable (k : Type) [CommRing k]

/-- `k` in degree `0`, with `b = B = 0`, as a mixed complex. -/
noncomputable def unitMixedComplex : TauCeti.MixedComplex (ModuleCat.{0} k) :=
  (TauCeti.MixedComplex.ofComplex _).obj
    ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (ModuleCat.of k k))

example : (unitMixedComplex k).complex.X 0 = ModuleCat.of k k :=
  HomologicalComplex.single_obj_X_self _ _ _

example (i j : ℤ) : (unitMixedComplex k).B i j = 0 := rfl

/-- `k` in degree `-1`, with zero operators, as a mixed complex. -/
noncomputable def negOneMixedComplex : TauCeti.MixedComplex (ModuleCat.{0} k) :=
  (TauCeti.MixedComplex.ofComplex _).obj
    ((HomologicalComplex.single _ (ComplexShape.down ℤ) (-1)).obj (ModuleCat.of k k))

/-- Its `b`-homology in degree `-1` is `k`. -/
noncomputable example : (negOneMixedComplex k).complex.homology (-1) ≅ ModuleCat.of k k :=
  HomologicalComplex.singleObjHomologySelfIso _ _ _

end TauCeti.Examples.MixedComplex
