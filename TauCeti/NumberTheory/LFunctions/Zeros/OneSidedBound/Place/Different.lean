/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TowerDegreeBounds
import TauCeti.NumberTheory.NumberField.Cyclotomic.DifferentSize

/-!
# Placewise sizes of the cyclotomic different expression

At each infinite place of the quadratic cyclotomic host, the size of the cyclotomic derivative
multiplied by the quadratic generator lies between `x^10` and `x^12` at the separated cutoffs.
A root of unity used to normalize this expression has no effect on the estimate. The threshold
is expressed by the cutoff inequalities, rather than by an unspecified eventual bound in `x`.

The interval follows `New.Data.hasLogBound_deltaE` in
`grh/src/New/Derivatives/Field/ChosenPlaces.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Polynomial Real Set
open scoped NNReal

namespace TauCeti.OneSidedBound.Parameters

/-- At the separated cutoffs, the cyclotomic derivative times the quadratic generator has size
between `x^10` and `x^12` at every infinite place of the host. The same interval holds after
multiplication by any root of unity. This estimate uses the expression itself and does not
require it to be a generator of the different ideal. -/
theorem apply_different_generator_mem_Icc (P : Parameters) (vacuumBound : ℝ≥0)
    {s b : ℕ} {x : ℝ} (hb : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ)))
    (hx : log (b : ℝ) ^ 100 ≤ x) (hscale : log x ^ 6 ≤ log (b : ℝ))
    (hlo : x ^ 11 ≤ (2 : ℝ) ^ s) (hhi : (2 : ℝ) ^ s ≤ (4 * x) ^ 11)
    (v : NumberField.InfinitePlace (P.hostField s)) {u : P.hostField s} (hu : IsOfFinOrder u) :
    v (u * (cyclotomic (P.q₁ s) (P.hostField s)).derivative.eval (P.hostRoot s) *
        algebraMap P.baseField (P.hostField s) P.baseRoot) ∈ Icc (x ^ 10) (x ^ 12) := by
  have hC : 64 ≤ P.constantBound vacuumBound := (le_max_left _ _).trans
    (P.max_le_constantBound vacuumBound)
  have hlog : 10 ^ (7 : ℕ) ≤ log (log (b : ℝ)) := by linarith only [hC, hb]
  have hroot := (P.isPrimitiveRoot_hostRoot s).map_of_injective v.embedding.injective
  rw [P.q₁_def s] at hroot
  have hbase : (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 =
      ((-(P.d : ℤ) : ℤ) : P.hostField s) := by
    rw [← map_pow, P.baseRoot_sq]
    simp
  obtain ⟨A, hA, hsize, hAlog⟩ := v.embedding.exists_pos_norm_apply_cyclotomic_different_eq
    P.q₀_ne_zero (P.primeFactors_towerDeg_subset s) hu hroot hbase
  have h := P.mul_sqrt_mem_Icc vacuumBound hb hx
    (hlo.trans (by exact_mod_cast two_pow_le_towerDeg s))
    (towerDeg_le_pow_mul_log_rpow hhi hscale hlog) hA
    (hAlog.trans (P.sum_abs_log_norm_eval_cyclotomic_derivative_le_constantBound vacuumBound))
  rw [← NumberField.InfinitePlace.norm_embedding_eq, P.q₁_def s, hsize]
  simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P.d)] using h

end TauCeti.OneSidedBound.Parameters
