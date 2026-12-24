/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Generators
public import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# Integer spans of bases

A `ℤ`-basis of an abelian group generates it as an additive group.

For a ring `R` and a finite index type `ι`, the `ℤ`-span of the standard basis
`Pi.basisFun R ι` of `ι → R` is the set of vectors with integer coordinates: the range of the
coordinatewise cast `(Int.castAddHom R).compLeft ι : (ι → ℤ) →+ (ι → R)`. For `R = ℝ` this is
the standard lattice `ℤ^ι` in `ℝ^ι`.

## Main definitions

* `Module.Basis.addGenerators`: a `ℤ`-basis as a generating family of the additive group.

## Main statements

* `Module.Basis.addSubgroupClosure_range_eq_top`: a `ℤ`-basis generates the additive group.
* `Pi.coe_span_int_basisFun`: the `ℤ`-span of `Pi.basisFun R ι` is the range of the
  coordinatewise cast from `ι → ℤ`.
-/

public section

namespace Module.Basis

variable {ι M : Type*} [AddCommGroup M] (b : Basis ι ℤ M)

/-- A `ℤ`-basis of an abelian group generates it as an additive group. -/
theorem addSubgroupClosure_range_eq_top : AddSubgroup.closure (Set.range b) = ⊤ := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq, Submodule.top_toAddSubgroup]

/-- A `ℤ`-basis of an abelian group, as a generating family. -/
noncomputable def addGenerators : AddGroup.Generators M ι where
  val := b
  closure_eq_top := b.addSubgroupClosure_range_eq_top

@[simp]
theorem addGenerators_val : b.addGenerators.val = b :=
  (rfl)

end Module.Basis

namespace Pi

variable (R ι : Type*) [Ring R] [Finite ι]

/-- The `ℤ`-span of the standard basis of `ι → R` consists of the vectors with integer
coordinates: it is the range of the coordinatewise cast `ι → ℤ` to `ι → R`. -/
theorem coe_span_int_basisFun :
    (Submodule.span ℤ (Set.range (Pi.basisFun R ι)) : Set (ι → R)) =
      Set.range ((Int.castAddHom R).compLeft ι) := by
  ext x
  simp [(Pi.basisFun R ι).mem_span_range_iff_forall_repr_mem, Classical.skolem, funext_iff]

end Pi
