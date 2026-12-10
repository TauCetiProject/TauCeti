/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import Mathlib.NumberTheory.NumberField.CMField
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.DifferentSize
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The scale constant controls the placewise size of a different generator

The fixed scale constant `Parameters.constantBound` bounds the error in the placewise
logarithmic size of a cyclotomic different generator, uniformly through the cyclotomic tower.

The normalization is that of `New.Parameters.constantBound` in
`grh/src/New/Reduction/Data/AdmissibleData.lean` of lsernau/grh-lean (revision `72fead1`). The
placewise bound uses
`NumberField.InfinitePlace.exists_pos_apply_cyclotomic_different_generator_of_apply_eq`, which
needs only the sizes of the correction `u` and of `b` at the place.
-/

public section

open NumberField NumberField.IsCMField Polynomial Real
open scoped NNReal

namespace TauCeti.OneSidedBound.Parameters

/-- At an infinite place `v` with `v u = 1` and `v b = √d`, the logarithmic size of the
cyclotomic different expression `u * Φ′(ζ) * b` differs from `log (T * √d)` by at most the scale
constant, uniformly in the tower exponent. -/
theorem abs_log_apply_different_sub_le_constantBound_of_apply_eq (P : Parameters) (s : ℕ)
    {E : Type*} [Field E] (v : InfinitePlace E) {ζ u b : E} (hζ : IsPrimitiveRoot ζ (P.q₁ s))
    (hu : v u = 1) (hb : v b = √(P.d : ℝ)) (vacuumBound : ℝ≥0) :
    |log (v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b)) -
      log ((towerDeg s : ℝ) * √(P.d : ℝ))| ≤ P.constantBound vacuumBound := by
  rw [P.q₁_def s] at hζ ⊢
  obtain ⟨A, hA, hv, hlog⟩ := v.exists_pos_apply_cyclotomic_different_generator_of_apply_eq
    P.q₀_ne_zero (P.primeFactors_towerDeg_subset s) hζ hu hb
  have hscale : 0 < (towerDeg s : ℝ) * √(P.d : ℝ) :=
    mul_pos (by exact_mod_cast towerDeg_pos s) (sqrt_pos.2 (by exact_mod_cast P.prime_d.pos))
  rw [hv, mul_assoc, log_mul hA.ne' hscale.ne', add_sub_cancel_right]
  exact hlog.trans (P.sum_abs_log_norm_eval_cyclotomic_derivative_le_constantBound vacuumBound)

/-- At each infinite place the logarithmic size of the cyclotomic different expression
`u * Φ′(ζ) * b`, where `u` has norm one and `b² = -d`, differs from `log (T * √d)` by at most
the scale constant, uniformly in the tower exponent. -/
theorem abs_log_apply_different_sub_le_constantBound (P : Parameters) (s : ℕ)
    {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E]
    (v : InfinitePlace E) {ζ u b : E} (hζ : IsPrimitiveRoot ζ (P.q₁ s))
    (hu : u * complexConj E u = 1) (hb : b ^ 2 = -(P.d : E)) (vacuumBound : ℝ≥0) :
    |log (v (u * (cyclotomic (P.q₁ s) E).derivative.eval ζ * b)) -
      log ((towerDeg s : ℝ) * √(P.d : ℝ))| ≤ P.constantBound vacuumBound :=
  P.abs_log_apply_different_sub_le_constantBound_of_apply_eq s v hζ
    (v.apply_eq_one_of_mul_complexConj_eq_one hu) (v.apply_eq_sqrt_of_sq_eq_neg_natCast hb)
    vacuumBound

end TauCeti.OneSidedBound.Parameters
