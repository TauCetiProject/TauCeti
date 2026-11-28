/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscr.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RootDiscr
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Root discriminant of the cyclotomic host at separated cutoffs

The dyadic subfield gives a lower bound, while the larger rational cyclotomic field containing
both the quadratic base and the roots of unity gives an upper bound. At the separated cutoffs
these give a single interval for the root discriminant of the actual host, without choosing a
generator of its different. The interval controls the scale of archimedean theta derivatives.

The target interval is that of `New.Data.rootDisc_mem_Icc` in
`grh/src/New/Derivatives/Field/ChosenPlaces.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

open IntermediateField Real

namespace TauCeti.OneSidedBound.Parameters

/-- At the separated cutoffs, the root discriminant of `ℚ(√-d)(ζ_{q₁(s)})` is between
`x ^ 11` and `x ^ 12`. The lower bound uses the chain length `m` and the dyadic part of
the tower; the cutoff hypotheses absorb the fixed quadratic and cyclotomic factors in the
upper bound. -/
theorem rootDiscr_hostField_mem_Icc (P : Parameters) (vacuumBound : NNReal) {s b x m : ℕ}
    (hb : 10 ^ 12 * P.constantBound vacuumBound ≤ log (log (b : ℝ)))
    (hx : log (b : ℝ) ^ 100 ≤ (x : ℝ)) (hm : x ≤ m ^ 2) (hms : m ^ 22 ≤ 2 ^ s)
    (hs : (2 : ℝ) ^ s ≤ 2 ^ 22 * (x : ℝ) ^ 11) :
    _root_.NumberField.rootDiscr (P.hostField s) ∈ Set.Icc ((x : ℝ) ^ 11) (x ^ 12) := by
  have hC := P.max_le_constantBound vacuumBound
  have h64 := (le_max_left _ _).trans hC
  have hlogb : 0 < log (b : ℝ) := by
    by_contra! h
    have he := le_antisymm h (log_natCast_nonneg b)
    rw [he, log_zero] at hb
    linarith
  have hlog : 10 ^ 14 * max (P.q₀ : ℝ) P.d ≤ log x := by
    have h := log_le_log (pow_pos hlogb 100) hx
    rw [log_pow] at h
    have hmax : max (P.q₀ : ℝ) P.d ≤ P.constantBound vacuumBound :=
      (max_comm (P.q₀ : ℝ) P.d).le.trans ((le_max_right _ _).trans hC)
    calc
      _ = 100 * (10 ^ 12 * max (P.q₀ : ℝ) P.d) := by ring
      _ ≤ 100 * log (log (b : ℝ)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans hb) (by norm_num)
      _ ≤ log x := by exact_mod_cast h
  constructor
  · exact P.pow_le_rootDiscr (P.isPrimitiveRoot_hostRoot s) hm hms
  · let n := P.q₁ s * P.d
    have hn : 0 < n := Nat.mul_pos (P.q₁_pos s) P.prime_d.pos
    let : NeZero n := ⟨hn.ne'⟩
    let ξ := Complex.exp (2 * π * Complex.I / (n : ℂ))
    have hξ : IsPrimitiveRoot ξ n := Complex.isPrimitiveRoot_exp n hn.ne'
    let : IsCyclotomicExtension {n} ℚ ℚ⟮ξ⟯ := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
    let : _root_.NumberField ℚ⟮ξ⟯ := IsCyclotomicExtension.numberField {n} ℚ _
    let : Algebra (P.hostField s) ℚ⟮ξ⟯ :=
      (inclusion (P.hostField_le_cyclotomic s hξ)).toRingHom.toAlgebra
    calc
      _ ≤ _root_.NumberField.rootDiscr ℚ⟮ξ⟯ :=
        TauCeti.NumberField.rootDiscr_le_of_extension _ _
      _ ≤ (n : ℝ) := IsCyclotomicExtension.Rat.rootDiscr_le n _
      _ ≤ x ^ 12 := by
        simpa only [n, Nat.cast_mul, mul_comm] using P.d_mul_q₁_le_pow_twelve hlog hs

end TauCeti.OneSidedBound.Parameters
