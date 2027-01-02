/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Int
import Mathlib.Algebra.Algebra.Rat
import TauCeti.Algebra.Group.AddSubgroup.RationalSpan
import TauCeti.Data.Rat.NumDenDvd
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
* `Rat.den_range_intCast`: over a division ring of characteristic zero, the denominator of a
  rational number with respect to the integers is its denominator in lowest terms.
* `TauCeti.den_range_intCast_compLeft`: over a division ring of characteristic zero, the denominator
  of a vector with rational coordinates with respect to this range is the least common multiple of
  the denominators of its coordinates.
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

/-- Over a division ring `K` of characteristic zero, the denominator of a rational number with
respect to the integers is its denominator in lowest terms. -/
-- `simp↓`, because `simp` would otherwise first rewrite the range of `toIntLinearMap` inside `den`.
@[simp↓]
theorem _root_.Rat.den_range_intCast {K : Type*} [DivisionRing K] [CharZero K] (q : ℚ) :
    (LinearMap.range (Int.castAddHom K).toIntLinearMap).den (q : K) = q.den := by
  refine eq_of_forall_dvd fun n => ?_
  rw [Submodule.den_dvd_iff, ← Int.natCast_dvd_natCast, q.den_dvd_iff_exists_mul_intCast_eq]
  simp only [LinearMap.mem_range, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
    nsmul_eq_mul']
  exact exists_congr fun z => by rw [eq_comm]; norm_cast

/-- Over a division ring `K` of characteristic zero, the denominator of a vector with rational
coordinates with respect to the vectors with integer coordinates is the least common multiple of the
denominators of its coordinates. -/
-- `simp↓`, because `simp` would otherwise first rewrite the range of `toIntLinearMap` inside `den`.
@[simp↓]
theorem den_range_intCast_compLeft {K ι : Type*} [DivisionRing K] [CharZero K] [Fintype ι]
    (q : ι → ℚ) :
    (LinearMap.range ((Int.castAddHom K).compLeft ι).toIntLinearMap).den (fun j => (q j : K)) =
      Finset.univ.lcm fun j => (q j).den := by
  have h : ((Int.castAddHom K).compLeft ι).toIntLinearMap =
      (Int.castAddHom K).toIntLinearMap.compLeft ι := by
    ext
    simp
  simp only [h, LinearMap.range_compLeft, ← Finset.coe_univ, Submodule.den_pi,
    Rat.den_range_intCast]

end TauCeti
