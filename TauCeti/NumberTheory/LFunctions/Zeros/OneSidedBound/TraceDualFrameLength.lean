/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
public import Mathlib.RingTheory.Coprime.Basic
import TauCeti.Algebra.QuadraticAlgebra.TracePower
import TauCeti.Data.Nat.Factorization.DvdPow

/-!
# Arithmetic of the trace-dual frame length

For the cyclotomic order `q₁` and the quadratic half-generator `β` of norm
`(d+1)/4`, the power with exponent `j = ⌈log₂ q₁⌉` has two uses in the
trace-dual frame construction. Its norm clears the denominator `q₁`, while
its trace is one modulo every prime dividing `q₁`. Adding that trace to the
uncorrected length, a multiple of `q₁`, therefore makes the length coprime to `q₁`.

The length and its correction are those of `New.Parameters.dualResolutionFactor` in
`New/Derivatives/Vacuum/ShortVectors.lean` of lsernau/grh-lean, revision `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- The norm of the indicated power of the quadratic half-generator clears the
cyclotomic order, not just its prime divisors. -/
theorem q₁_dvd_halfGeneratorNorm_pow (P : Parameters) {s j : ℕ} (hj : P.q₁ s ≤ 2 ^ j) :
    P.q₁ s ∣ ((P.d + 1) / 4) ^ j := by
  exact (P.q₁ s).dvd_pow_of_le_two_pow_of_forall_prime_dvd (P.q₁_pos s).ne' hj
    fun _ hp hq ↦ P.dvd_d_add_one_div_four hp hq

/-- Adding the trace correction to a multiple of `q₁` gives an integer coprime to `q₁`.
The pair `β, β'` represents the two roots of the quadratic polynomial of the half-generator;
the formula also applies after embedding them in the field of the frame coefficients. -/
theorem exists_isCoprime_trace_dual_frame_length (P : Parameters) (s : ℕ)
    {R : Type*} [CommRing R] {β β' : R} (hadd : β + β' = 1)
    (hmul : β * β' = (((P.d + 1) / 4 : ℕ) : R)) {j : ℕ} (hj : 0 < j) (t : ℤ) :
    ∃ h : ℤ, IsCoprime (P.q₁ s : ℤ) h ∧
      (h : R) = (P.q₁ s : R) * (t : R) + β ^ j + β' ^ j := by
  obtain ⟨c, hc, hcast⟩ := exists_isCoprime_pow_add_pow (n := P.q₁ s)
    (N := (((P.d + 1) / 4 : ℕ) : ℤ))
    (fun _ hp hq ↦ Int.natCast_dvd_natCast.mpr (P.dvd_d_add_one_div_four hp hq))
    hadd (by simpa only [Int.cast_natCast] using hmul) hj
  exact ⟨(P.q₁ s : ℤ) * t + c, hc.mul_add_left_right t,
    by simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hcast, add_assoc]⟩

end TauCeti.OneSidedBound.Parameters
