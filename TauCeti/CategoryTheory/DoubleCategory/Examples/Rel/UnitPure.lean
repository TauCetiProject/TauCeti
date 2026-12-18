/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.UnitPure

/-!
# The double category of relations is unit-pure

A cell of `TauCeti.RelDbl` from the equality relation on `X` to the equality relation on `Y` with
frames `f` and `g` says that `f x = g x` for every `x`, so its frames agree; since `RelDbl` is
flat, the cell is then the unit cell of `f`. Hence `RelDbl` is unit-pure
(`TauCeti.RelDbl.instIsUnitPure`).

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Example 4.3.9.
-/

public section

universe u

namespace TauCeti.RelDbl

/-- The double category of relations is unit-pure. -/
instance instIsUnitPure : IsUnitPure RelDbl.{u} :=
  isUnitPure_iff_full_unit.mpr inferInstance

end TauCeti.RelDbl
