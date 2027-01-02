/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
import Mathlib.Algebra.Algebra.Rat
import TauCeti.Algebra.Group.AddSubgroup.RationalSpan
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# The integer span of the standard basis

For a ring `R` and a finite index type `ι`, the `ℤ`-span of the standard basis
`Pi.basisFun R ι` of `ι → R` is the set of vectors with integer coordinates: the range of the
coordinatewise cast `(Int.castAddHom R).compLeft ι : (ι → ℤ) →+ (ι → R)`. For `R = ℝ` this is
the standard lattice `ℤ^ι` in `ℝ^ι`.

## Main statements

* `Pi.coe_span_int_basisFun`: the `ℤ`-span of `Pi.basisFun R ι` is the range of the
  coordinatewise cast from `ι → ℤ`.
* `TauCeti.range_intCast_compLeft_eq_span_int_basisFun`: the same as an equality of additive
  subgroups.
* `TauCeti.mem_nsmulSaturation_mrange_intCast_compLeft_iff`: over a division ring of characteristic
  zero, the vectors with a positive multiple in this range are the vectors with rational
  coordinates.
-/

public section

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

namespace TauCeti

/-- The range of the coordinatewise cast from `ι → ℤ` to `ι → R` is the `ℤ`-span of the standard
basis, as additive subgroups. -/
theorem range_intCast_compLeft_eq_span_int_basisFun {R ι : Type*} [Ring R] [Finite ι] :
    ((Int.castAddHom R).compLeft ι).range =
      (Submodule.span ℤ (Set.range (Pi.basisFun R ι))).toAddSubgroup :=
  SetLike.coe_injective (by
    rw [AddMonoidHom.coe_range, Submodule.coe_toAddSubgroup, Pi.coe_span_int_basisFun])

/-- Over a division ring `K` of characteristic zero, a vector of `ι → K` has a positive multiple
with integer coordinates exactly when its coordinates are rational. -/
theorem mem_nsmulSaturation_mrange_intCast_compLeft_iff {K ι : Type*} [DivisionRing K] [CharZero K]
    [Finite ι] {x : ι → K} :
    x ∈ (AddMonoidHom.mrange ((Int.castAddHom K).compLeft ι)).nsmulSaturation ↔
      ∃ q : ι → ℚ, (fun j => (q j : K)) = x := by
  simp only [AddSubmonoid.mem_nsmulSaturation, AddMonoidHom.mem_mrange, ← AddMonoidHom.mem_range]
  rw [← AddSubgroup.mem_rat_span_iff_exists_nsmul_mem, range_intCast_compLeft_eq_span_int_basisFun,
    Submodule.coe_toAddSubgroup, Submodule.span_span_of_tower]
  simp [(Pi.basisFun K ι).mem_span_range_iff_forall_repr_mem, Classical.skolem, funext_iff]

end TauCeti
