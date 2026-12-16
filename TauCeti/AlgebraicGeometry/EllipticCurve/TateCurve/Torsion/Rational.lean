/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import TauCeti.RingTheory.LaurentSeries.PeriodQuotient
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Rational and cyclotomic cubic Tate parameters

Over the rationals, if the order of the period is coprime to three, the identity is the only
class killed by three. Over the third cyclotomic field, if the period has nonzero order, the
class of a primitive cube root has exact order three.
-/

public section

open scoped LaurentSeries

namespace Units

/-- For a rational Laurent period of order coprime to three, only the identity class
is killed by three. -/
theorem periodQuotient_rat_cube_eq_one_iff (q : ℚ⸨X⸩ˣ)
    (hq : IsCoprime 3 (q : ℚ⸨X⸩).order) (x : ℚ⸨X⸩ˣ ⧸ Subgroup.zpowers q) :
    x ^ 3 = 1 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨ζ, hζ, -⟩ :=
    (pow_eq_one_iff_existsUnique_rootsOfUnity_periodQuotientConstants_eq q 3 hq x).mp hx
  have hc : ((ζ : ℚˣ) : ℚ) ^ 3 = 1 := (mem_rootsOfUnity' _ _).mp ζ.property
  have hodd : Odd (3 : ℕ) := by decide
  have h : (ζ : ℚˣ) = 1 := Units.ext (hodd.pow_injective (hc.trans (one_pow _).symm))
  simpa [h] using hζ.symm

/-- Over the third cyclotomic field, the class of a primitive cube root has exact order
three modulo powers of any Laurent period of nonzero order. -/
theorem exists_isPrimitiveRoot_periodQuotientConstants_three (q : (CyclotomicField 3 ℚ)⸨X⸩ˣ)
    (hq : (q : (CyclotomicField 3 ℚ)⸨X⸩).order ≠ 0) :
    ∃ ζ : (CyclotomicField 3 ℚ)ˣ, (ζ : CyclotomicField 3 ℚ) ^ 2 + ζ + 1 = 0 ∧
      IsPrimitiveRoot (periodQuotientConstants q ζ) 3 := by
  -- The cyclotomic extension instance uses the splitting-field algebra on ℚ, while
  -- typeclass search can select the rational scalar structure DivisionRing.toRatAlgebra.
  let := CyclotomicField.algebra 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  refine ⟨(hζ.isUnit (by decide)).unit, ?_,
    (hζ.isUnit_unit (by decide)).map_of_injective (periodQuotientConstants_injective q hq)⟩
  simp only [IsUnit.unit_spec]
  linear_combination hζ.one_add_add_sq

end Units
