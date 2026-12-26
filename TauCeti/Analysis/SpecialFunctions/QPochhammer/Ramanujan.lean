/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Ramanujan
public import TauCeti.Analysis.SpecialFunctions.QPochhammer.Binomial

/-!
# Convergence of Ramanujan's bilateral series

For `‖q‖ < 1`, the bilateral `₁ψ₁` series converges absolutely on the annulus
`‖b/a‖ < ‖z‖ < 1`, with `a ≠ 0`. The positive and negative half-lines have limiting recurrence
multipliers `z` and `b/a/z`, respectively. The estimates use these multipliers without dividing
by a series term, so they also cover terminating tails and `b = 0`.

These summability estimates hold even for the totalized coefficients at denominator zeros.
Identities interpreting the series as a quotient of products require the actual denominator
exclusions separately. At `b = q^N`, `N > 0`, the negative tail is finite, so only `‖z‖ < 1`
is needed for convergence. At `b = q` the bilateral sum is precisely the q-binomial sum.
More generally `hasSum_ramanujanOnePsiOneTerm_pow` evaluates every `b = q^(N+1)` specialization
by shifting its finite negative tail and applying the q-binomial theorem. Only the first `N`
reciprocal factors must be nonzero.

## References

* George Gasper, *Lecture notes for an introductory minicourse on q-series* (1995),
  equations (2.1.8)–(2.1.9).
-/

public section

namespace TauCeti

open Filter Topology

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The positive half of Ramanujan's series is absolutely summable in the unit disc.
Numerator termination is allowed. -/
theorem summable_norm_ramanujanOnePsiOneTerm_natCast (a b : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖ramanujanOnePsiOneTerm a b q z n‖ := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hm : Tendsto (fun n : ℕ ↦ (1 - a * q ^ n) / (1 - b * q ^ n) * z) atTop (𝓝 z) := by
    simpa using (((hp.const_mul a).const_sub 1).div
      ((hp.const_mul b).const_sub 1) (by simp)).mul_const z
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  apply summable_of_ratio_norm_eventually_le hr
  filter_upwards [hm.norm.eventually_le_const hzr] with n hn
  simp only [norm_norm]
  rw [ramanujanOnePsiOneTerm_natCast_succ, norm_mul]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- The negative half of Ramanujan's series is absolutely summable when `‖b/a‖ < ‖z‖`.
This includes `b = 0` and negative tails that terminate. -/
theorem summable_norm_ramanujanOnePsiOneTerm_neg_natCast {a q z : 𝕜} (b : 𝕜)
    (ha : a ≠ 0) (hq : ‖q‖ < 1) (hz : ‖b / a‖ < ‖z‖) :
    Summable fun n : ℕ ↦ ‖ramanujanOnePsiOneTerm a b q z (-n)‖ := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hp : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) := by
    simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const q
  have hm : Tendsto (fun n : ℕ ↦ (b - q ^ (n + 1)) / (a - q ^ (n + 1)) / z)
      atTop (𝓝 (b / a / z)) := by
    simpa using ((hp.const_sub b).div (hp.const_sub a) (by simpa using ha)).div_const z
  have hlt : ‖b / a / z‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hz0)]
    exact hz
  obtain ⟨r, hzr, hr⟩ := exists_between hlt
  apply summable_of_ratio_norm_eventually_le hr
  filter_upwards [hm.norm.eventually_le_const hzr] with n hn
  simp only [norm_norm]
  rw [ramanujanOnePsiOneTerm_neg_natCast_succ a b q z, norm_mul]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- Absolute convergence of Ramanujan's bilateral `₁ψ₁` series on its open annulus.
The estimates themselves do not need pole exclusions or `q ≠ 0`. -/
theorem summable_norm_ramanujanOnePsiOneTerm {a b q z : 𝕜} (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hlo : ‖b / a‖ < ‖z‖) (hhi : ‖z‖ < 1) :
    Summable fun j : ℤ ↦ ‖ramanujanOnePsiOneTerm a b q z j‖ :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨summable_norm_ramanujanOnePsiOneTerm_natCast a b hq hhi,
      summable_norm_ramanujanOnePsiOneTerm_neg_natCast b ha hq hlo⟩

/-- A positive-power denominator parameter makes the negative half-line finite, so the
bilateral series converges absolutely throughout the punctured unit disc, and also at `z = 0`
for the totalized coefficients. No lower annulus bound on `z` is needed. -/
theorem summable_norm_ramanujanOnePsiOneTerm_pow (a : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) {N : ℕ} (hN : 0 < N) :
    Summable fun j : ℤ ↦ ‖ramanujanOnePsiOneTerm a (q ^ N) q z j‖ := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  refine ⟨summable_norm_ramanujanOnePsiOneTerm_natCast a (q ^ N) hq hz, ?_⟩
  apply (summable_nat_add_iff N).mp
  simpa only [ramanujanOnePsiOneTerm_neg_natCast_eq_zero a q z hN (Nat.le_add_left N _), norm_zero]
    using (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))

variable [CompleteSpace 𝕜]

/-- At `b = q` every negative term vanishes, and the bilateral sum is the small-base
q-binomial product. -/
theorem hasSum_ramanujanOnePsiOneTerm_self (a : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (ramanujanOnePsiOneTerm a q q z)
      ((∏' n : ℕ, (1 - (a * z) * q ^ n)) / ∏' n : ℕ, (1 - z * q ^ n)) := by
  have hpos : HasSum (fun n : ℕ ↦ ramanujanOnePsiOneTerm a q q z n)
      ((∏' n : ℕ, (1 - (a * z) * q ^ n)) / ∏' n : ℕ, (1 - z * q ^ n)) := by
    simpa only [ramanujanOnePsiOneTerm_natCast] using
      hasSum_qPochhammer_mul_pow_div_qPochhammer a hq hz
  have hneg : HasSum (fun n : ℕ ↦ ramanujanOnePsiOneTerm a q q z (-(n + 1))) 0 := by
    convert (hasSum_zero (β := ℕ) (α := 𝕜)) using 1
    funext n
    simpa only [pow_one, Nat.cast_add, Nat.cast_one] using
      ramanujanOnePsiOneTerm_neg_natCast_eq_zero a q z (N := 1) (n := n + 1) (by omega) (by omega)
  simpa only [add_zero] using hpos.of_nat_of_neg_add_one hneg

/-- For a positive-power denominator parameter, shifting the finite negative tail gives a
q-binomial product. The finite factor is the term at index `-N`; no division by `b` occurs.
This is the specialization `b = q^(N+1)` of Ramanujan's bilateral summation. -/
theorem hasSum_ramanujanOnePsiOneTerm_pow (a : 𝕜) {q z : 𝕜} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hz0 : z ≠ 0) (hz : ‖z‖ < 1)
    (N : ℕ) (ha : ∀ n < N, a - q ^ (n + 1) ≠ 0) :
    HasSum (ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z)
      (ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (-N) *
        ((∏' n : ℕ, (1 - (a * (q ^ N)⁻¹ * z) * q ^ n)) /
          ∏' n : ℕ, (1 - z * q ^ n))) := by
  have hterms (j : ℤ) :
      ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (j - N) =
        ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (-N) *
          ramanujanOnePsiOneTerm (a * (q ^ N)⁻¹) q q z j := by
    cases j with
    | ofNat k =>
      exact ramanujanOnePsiOneTerm_natCast_sub a hq0 hz0
        (fun n ↦ one_sub_pow_ne_zero hq (Nat.succ_ne_zero n)) N ha k
    | negSucc n =>
      have hleft : Int.negSucc n - (N : ℤ) = -((n + N + 1 : ℕ) : ℤ) := by omega
      have hright : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
      rw [hleft, hright,
        ramanujanOnePsiOneTerm_neg_natCast_eq_zero a q z (N := N + 1) (by omega) (by omega)]
      have hzero := ramanujanOnePsiOneTerm_neg_natCast_eq_zero (a * (q ^ N)⁻¹) q z
        (N := 1) (n := n + 1) (by omega) (by omega)
      rw [pow_one] at hzero
      rw [hzero, mul_zero]
  apply (Equiv.subRight (N : ℤ)).hasSum_iff.mp
  exact ((hasSum_ramanujanOnePsiOneTerm_self (a * (q ^ N)⁻¹) hq hz).mul_left
    (ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (-N))).congr_fun hterms

end TauCeti
