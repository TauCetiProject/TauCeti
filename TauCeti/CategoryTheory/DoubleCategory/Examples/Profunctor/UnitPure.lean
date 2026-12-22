/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Profunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.UnitPure

/-!
# The double category of profunctors is not unit-pure

In `TauCeti.ProfDbl` the cells between loose identities with frames `F` and `G` are the natural
transformations `G ⟶ F` (`TauCeti.ProfDbl.unitBoundaryCellEquiv`). A unit-pure double category
has at most one cell between loose identities with given frames, but the identity profunctor on
the one-object category of `Multiplicative ℕ` has several globular endomorphisms
(`TauCeti.ProfDbl.not_subsingleton_globular_id_singleObj_multiplicative_nat`). Hence `ProfDbl` is
not unit-pure: its loose-unit functor is not full (`TauCeti.ProfDbl.not_full_unit`).

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Example 4.3.10.
-/

public section

universe u

namespace TauCeti.ProfDbl

/-- The double category of profunctors is not unit-pure: its loose-unit functor is not full. -/
theorem not_full_unit : ¬ (PseudoDoubleCategory.unit ProfDbl.{u}).Full := fun _ =>
  not_subsingleton_globular_id_singleObj_multiplicative_nat inferInstance

end TauCeti.ProfDbl
