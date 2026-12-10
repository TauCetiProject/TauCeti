/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CyclotomicClassNumber
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SearchModulus
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscr
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant

/-!
# Sizes of the cyclotomic host at admissible cutoffs

The dyadic subfield gives a lower bound for the root discriminant, while the order of the
containing rational cyclotomic field bounds the root discriminant and logarithmic class
number from above. The latter enters the cost of clearing denominators of the lifts.
The totient `f = φ(q₁)` of the cyclotomic level lies between `x ^ 11` and `x ^ 12`, and the
progression modulus satisfies `q₂ ≤ x ^ (33 q₀ d)`.

The sizes follow `New.Data.log_classNumber_le`, `New.Data.f_mem_Icc` and `New.Data.q₂_le` in
[`New/Reduction/Data/Sizes.lean` of lsernau/grh-lean][short-proof] and the root-discriminant
estimate in `New/Derivatives/Field/ChosenPlaces.lean` of the same formalization.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Sizes.lean
-/

public section

open NumberField Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The host's root discriminant is between `x^11` and `x^12`. The dyadic cyclotomic
subfield supplies the lower bound. -/
theorem rootDiscr_hostField_mem_Icc :
    rootDiscr (P.hostField (22 * D.e)) ∈ Set.Icc ((x : ℝ) ^ 11) ((x : ℝ) ^ 12) := by
  refine ⟨P.pow_le_rootDiscr (P.isPrimitiveRoot_hostRoot _) D.chainLength_sq_mem.1 ?_, ?_⟩
  · rw [← pow_mul']
  · exact (P.rootDiscr_mem_Icc (22 * D.e) (P.hostField (22 * D.e)) P.discr_baseField).2.trans
      (by simpa only [mul_comm] using D.d_mul_q₁_le_pow_twelve)

/-- The logarithmic class number of the cyclotomic host of an admissible datum is at most `x^30`. -/
theorem log_classNumber_hostField_le :
    log (classNumber (P.hostField (22 * D.e))) ≤ (x : ℝ) ^ 30 := by
  apply P.log_classNumber_hostField_le
  exact_mod_cast (by simpa only [mul_comm] using D.d_mul_q₁_le_pow_twelve :
    (P.q₁ (22 * D.e) : ℝ) * P.d ≤ (x : ℝ) ^ 12)

/-- The totient `f = φ(q₁) = φ(q₀) * towerDeg s` of the cyclotomic level lies between `x ^ 11`
and `x ^ 12`. -/
theorem totient_q₁_mem_Icc : (P.q₁ (22 * D.e)).totient ∈ Set.Icc (x ^ 11) (x ^ 12) :=
  ⟨D.pow_eleven_le_towerDeg.trans (P.towerDeg_le_totient_q₁ _),
    (Nat.totient_le _).trans D.q₁_le_pow_twelve⟩

/-- The progression modulus is at most `x ^ (33 * (q₀ * d))`. -/
theorem q₂_le : P.q₂ (22 * D.e) ≤ x ^ (33 * (P.q₀ * P.d)) :=
  P.q₂_le (by have := D.three_pow_eight_le_cutoff; omega) D.exponent_le

end TauCeti.OneSidedBound.AdmissibleData
