/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.ZeroFree
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.WeightedRemainder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegerEstimate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Nonvanishing
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Rate
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RealCutoffs

/-!
# From the covolume inequality to one-sided prime-sum bounds

An upper bound on the weighted remainder of admissible data yields a power bound for the
signed prime remainder at integer cutoffs: inverse-logarithmic decay controls the errors
at the larger cutoff. The variation of the signed remainder extends this to real cutoffs,
which gives zero-freeness right of the critical line by the one-sided criterion.

The two-cutoff argument is that of `New.eventually_primeRemainder_natCast_le` and
`New.eventually_primeRemainder_le_rpow` in `New/Reduction/OneSidedBound.lean` of
[lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open Filter Real

namespace TauCeti.OneSidedBound

namespace Parameters

/-- A bound on the weighted remainder for admissible data at every sufficiently large cutoff
implies the integer-cutoff estimate with constant `64 * φ(q₀) + 3` and exponent `-1/2 + 6ε`. -/
theorem eventually_primeRemainder_natCast_le_of_weightedRemainder_le (P : Parameters)
    {vacuumBound : NNReal}
    (hMain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x,
      D.weightedRemainder ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℝ) *
        log (D.b : ℝ) ^ 5)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (64 * P.q₀.totient + 3 : ℝ) * (x : ℝ) ^ (-(1 / 2) + 6 * ε) := by
  let δ : ℝ := min ε (1 / 200)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_ge (24 / δ)
  have hB' : 24 ≤ δ * (B : ℝ) := by
    simpa only [mul_comm δ] using (div_le_iff₀ hδ).mp hB
  have hd : P.d ≠ 2 := by have := P.sixty_four_lt_d; omega
  have hq := (P.coprime_q₁_d 0).coprime_dvd_left (P.q₀_dvd_q₁ 0)
  have hR := eventually_abs_primeRemainder_le_log_rpow P.d P.q₀ hd hq B
  have hS := eventually_abs_primeRemainder_le_log_rpow P.d 1 hd (Nat.coprime_one_left _) B
  have h := eventually_le_rpow_natCast_of_two_cutoffs (Nat.cast_nonneg P.q₀.totient) hB' hR hS
  have hδ' : δ < 1 / 100 := (min_le_right ε _).trans_lt (by norm_num)
  specialize h (by
    filter_upwards [P.eventually_exists_admissible_data vacuumBound hδ hδ', hMain] with x hx hxMain
    obtain ⟨D, _, _, _, _, hx₁, _, hb⟩ := hx
    exact ⟨D.x₁, Nat.cast_pos.mpr D.x₁_pos, log D.b, log_nonneg (by exact_mod_cast D.b_pos),
      (2 : ℝ) ^ D.e, hx₁, hb, D.length_mem.1,
      D.primeRemainder_le_of_weightedRemainder_le (hxMain D)⟩)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with x hx hx₁
  exact hx.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by exact_mod_cast hx₁)
    (by linarith only [min_le_left ε (1 / 200 : ℝ)])) (by positivity))

/-- A bound on the weighted remainder for admissible data implies `R(y) ≤ y^(-1/2+ε)` at
all sufficiently large real cutoffs, for every `ε > 0`. -/
theorem eventually_primeRemainder_le_rpow_of_weightedRemainder_le (P : Parameters)
    {vacuumBound : NNReal}
    (hMain : ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x,
      D.weightedRemainder ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℝ) *
        log (D.b : ℝ) ^ 5) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤ y ^ (-(1 / 2) + ε) := by
  apply eventually_primeRemainder_le_rpow_iff_natCast.mpr
  intro ε hε
  refine ⟨64 * P.q₀.totient + 3, ?_⟩
  have hε₆ : 0 < ε / 6 := by positivity
  have hexponent : -(1 / 2 : ℝ) + 6 * (ε / 6) = -(1 / 2) + ε := by ring
  simpa only [hexponent] using
    P.eventually_primeRemainder_natCast_le_of_weightedRemainder_le hMain hε₆

end Parameters

/-- A weighted remainder bound at every sufficiently large cutoff for each parameter pair
(for some fixed vacuum bound at that pair) excludes zeros of all Dirichlet L-functions to
the right of the critical line, in the sense of `ZeroFreeRightOf`. -/
theorem forall_zeroFreeRightOf_LFunction_of_weightedRemainder_le
    (hMain : ∀ P : Parameters, ∃ vacuumBound : NNReal,
      ∀ᶠ x : ℕ in atTop, ∀ D : AdmissibleData P vacuumBound x,
        D.weightedRemainder ≤ Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℝ) *
          log (D.b : ℝ) ^ 5) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), ZeroFreeRightOf (1 / 2) χ.LFunction := by
  apply forall_zeroFreeRightOf_LFunction_of_primeRemainder_le
  intro P
  obtain ⟨_, h⟩ := hMain P
  exact P.eventually_primeRemainder_le_rpow_of_weightedRemainder_le h

end TauCeti.OneSidedBound
