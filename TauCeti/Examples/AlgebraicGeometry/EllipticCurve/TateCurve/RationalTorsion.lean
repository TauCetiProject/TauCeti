/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import TauCeti.RingTheory.LaurentSeries.PeriodQuotient

/-!
# Rational and cyclotomic cubic Tate parameters

In the multiplicative Tate parameter quotient at a uniformizer over the rationals, the identity
is the only class killed by three. Over the third cyclotomic field the class of a primitive cube
root has exact order three. These computations distinguish the rational points of the multiplicative
level structure from its geometric generators.
-/

open scoped LaurentSeries
open TauCeti.LaurentSeries

example (q : ℚ⸨X⸩ˣ) (hq : IsCoprime 3 (q : ℚ⸨X⸩).order) (x : ℚ⸨X⸩ˣ ⧸ Subgroup.zpowers q) :
    x ^ 3 = 1 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨ζ, hζ, -⟩ :=
    (pow_eq_one_iff_existsUnique_periodQuotientConstants q 3 hq x).mp hx
  have hc : ((ζ : ℚˣ) : ℚ) ^ 3 = 1 := (mem_rootsOfUnity' _ _).mp ζ.property
  have h : (ζ : ℚˣ) = 1 :=
    Units.ext ((show Odd 3 by decide).pow_injective (hc.trans (one_pow _).symm))
  simpa [h] using hζ.symm

example (q : (CyclotomicField 3 ℚ)⸨X⸩ˣ)
    (hq : (q : (CyclotomicField 3 ℚ)⸨X⸩).order ≠ 0) :
    ∃ ζ : (CyclotomicField 3 ℚ)ˣ, (ζ : CyclotomicField 3 ℚ) ^ 2 + ζ + 1 = 0 ∧
      IsPrimitiveRoot (periodQuotientConstants q ζ) 3 := by
  let := CyclotomicField.algebra 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  refine ⟨(hζ.isUnit (by decide)).unit, ?_,
    (hζ.isUnit_unit (by decide)).map_of_injective (periodQuotientConstants_injective q hq)⟩
  simpa [Polynomial.cyclotomic_three, Polynomial.IsRoot.def] using
    ((Polynomial.isRoot_cyclotomic_iff_charZero (by decide : 0 < 3)).mpr hζ)
