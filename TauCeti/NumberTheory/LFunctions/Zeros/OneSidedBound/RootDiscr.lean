/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Root-discriminant bounds at the prime-sum scale

A number field containing a primitive root of order `q₁(s)` contains the dyadic
cyclotomic field of order `2 ^ (s + 1)`, whose root discriminant `2 ^ s` gives the
lower bound `x^11` at the ranks used in the prime sums.

For a quadratic base of absolute discriminant `d`, the root discriminant of the cyclotomic
host of level `q₁ s` is at most `x^12` at the separated scales. The factor from the base
field is bounded by `d`, and the margin between `x^11` and `x^12` absorbs it together
with the initial modulus and the logarithmic factor in the tower level.

The target scale is that of `New.Data.rootDiscr_mem_Icc` in
`grh/src/New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean (`72fead1`). Neither bound
needs estimates at individual infinite places: the lower bound uses the dyadic subfield and
the upper bound uses the compositum formula.
-/

public section

open NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- At prime-sum scale `x`, the dyadic subfield alone forces the root discriminant
of the host to be at least `x ^ 11`. -/
theorem pow_le_rootDiscr (P : Parameters) {E : Type*} [Field E] [NumberField E]
    {s x m : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (P.q₁ s))
    (hm : x ≤ m ^ 2) (hs : m ^ 22 ≤ 2 ^ s) :
    (x : ℝ) ^ 11 ≤ rootDiscr E := by
  obtain ⟨a, ha⟩ := P.two_pow_succ_dvd_q₁ s
  have hζ' : IsPrimitiveRoot (ζ ^ a) (2 ^ (s + 1)) :=
    hζ.pow (P.q₁_pos s) (ha.trans (Nat.mul_comm _ _))
  have hdisc : (2 : ℝ) ^ s ≤ rootDiscr E := by
    have hexp : (s : ℝ) + 1 - ((2 : ℝ) - 1)⁻¹ = s := by norm_num
    simpa only [Nat.cast_ofNat, hexp, Real.rpow_natCast] using hζ'.rpow_le_rootDiscr Nat.prime_two
  have hx : x ^ 11 ≤ 2 ^ s := calc
    x ^ 11 ≤ (m ^ 2) ^ 11 := Nat.pow_le_pow_left hm _
    _ ≤ 2 ^ s := by rwa [← pow_mul]
  exact (by exact_mod_cast hx : (x : ℝ) ^ 11 ≤ 2 ^ s).trans hdisc

/-- At the prime-sum scale `x`, the cyclotomic host has root discriminant at most `x^12`.
A polynomial lower bound on `x` in the base parameters suffices. -/
theorem rootDiscr_le_pow_twelve (P : Parameters) (K E : Type*) [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E]
    {s : ℕ} [IsCyclotomicExtension {P.q₁ s} K E] (hK : (discr K).natAbs = P.d) {x : ℝ}
    (hscale : (max (10 ^ 12) (max (P.q₀ : ℝ) P.d)) ^ 4 ≤ x)
    (hdyadic : (2 : ℝ) ^ s ≤ 2 ^ 22 * x ^ 11) : rootDiscr E ≤ x ^ 12 := by
  have hq : (discr K).natAbs.Coprime (P.q₁ s) := hK ▸ (P.coprime_q₁_d s).symm
  have hbase : rootDiscr K ≤ P.d := hK ▸ TauCeti.NumberField.rootDiscr_le_natAbs_discr K
  rw [IsCyclotomicExtension.rootDiscr_eq_mul_of_coprime_level K E (P.q₁ s) hq]
  have : NeZero (P.q₁ s : ℚ) := ⟨Nat.cast_ne_zero.mpr (P.q₁_pos s).ne'⟩
  have : IsCyclotomicExtension {P.q₁ s} ℚ (CyclotomicField (P.q₁ s) ℚ) :=
    CyclotomicField.isCyclotomicExtension (P.q₁ s) ℚ
  have hc := IsCyclotomicExtension.Rat.rootDiscr_le (P.q₁ s) (CyclotomicField (P.q₁ s) ℚ)
  exact (mul_le_mul hbase hc (by rw [rootDiscr_def]; positivity) (Nat.cast_nonneg _)).trans
    (P.d_mul_q₁_le_pow_twelve hscale hdyadic)

end TauCeti.OneSidedBound.Parameters
