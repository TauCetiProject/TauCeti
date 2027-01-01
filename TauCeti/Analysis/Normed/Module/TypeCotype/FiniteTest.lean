/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteTest
import TauCeti.Analysis.Normed.Module.TypeCotype.Block
import TauCeti.Analysis.Normed.Module.TypeCotype.Moment
import TauCeti.Analysis.Normed.Module.TypeCotype.Realification
import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Data.ENNReal.Mul
import TauCeti.Probability.RandomSums.CoefficientLaw.Unit

/-!
# Finite cotype from a strict gain at one length

For a unit probability law, that is, for real signs or independent phases, the optimal cotype-two
constant at length `n`, taken at moment two, is at most `√n`. A strict improvement on this bound at
a single length already forces finite cotype
(`TauCeti.TypeCotype.exists_cot_lt_top_of_cotypeAt_lt_sqrt`). For signs this restates
`TauCeti.exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le` for the constants
`TauCeti.TypeCotype.cotypeAt` and `TauCeti.TypeCotype.cot`.

Passing from phases to signs costs a factor `π / 2`, which may destroy the improvement at
length `n`. The phase constants are submultiplicative in the length, so the relative
improvement at length `n ^ k` is geometric in `k` and absorbs this factor for large `k`.

A unit probability law over any `RCLike` field is the sign or the phase law up to an isomorphism of
the field, so the two cases give the test for every such law.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, Theorem 7.3.20, pp. 102–103.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E]

/-- **Finite test for the optimal cotype constants.** If at one length `n` the optimal
cotype-two constant for real signs is strictly below `√n`, the space has finite Rademacher
cotype. The hypothesis excludes `n = 0`. -/
private theorem exists_cot_rademacherMeasure_lt_top_of_cotypeAt_lt_sqrt [NormedSpace ℝ E] {n : ℕ}
    (h : cotypeAt E rademacherMeasure 2 2 n < ENNReal.ofReal √n) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  lift cotypeAt E rademacherMeasure 2 2 n to ℝ≥0 using h.ne_top with A hA
  have htest (x : Fin n → E) : ‖WithLp.toLp 2 x‖ ≤ A * rademacherSecondMoment x := by
    have hx := ((isUnitLaw_rademacherMeasure.memLp_id 2).cotypeAt_le_iff
      ENNReal.coe_ne_top).mp hA.ge x
    rwa [lawNorm_rademacherMeasure_two,
      ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherSecondMoment_nonneg x)] at hx
  obtain ⟨q, hq, C, hC⟩ := exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le.mpr
    ⟨n, hn, A, (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp h, htest⟩
  refine ⟨.ofReal q, by simpa using ENNReal.ofReal_le_ofReal hq, ENNReal.ofReal_lt_top,
    (cot_rademacherMeasure_lt_top_iff (by linarith : 0 < q) zero_lt_two).mpr ?_⟩
  rw [ENNReal.ofReal_ofNat]
  exact (cot_rademacherMeasure_two_le_iff_hasCotype.mpr hC).trans_lt ENNReal.coe_lt_top

/-- **Finite test for phases.** If at one length `n` the optimal cotype-two constant for
independent phases is strictly below `√n`, the complex space has finite phase cotype. The
hypothesis excludes `n = 0`. -/
private theorem exists_cot_phaseLaw_lt_top_of_cotypeAt_lt_sqrt [NormedSpace ℂ E] {n : ℕ}
    (h : cotypeAt E phaseLaw 2 2 n < ENNReal.ofReal √n) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E phaseLaw q q < ∞ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hn : ENNReal.ofReal √n ≠ 0 := h.ne_bot
  have hpow (k : ℕ) :
      cotypeAt E phaseLaw 2 2 (n ^ (k + 1)) ≤ cotypeAt E phaseLaw 2 2 n ^ (k + 1) := by
    simpa using Finset.le_prod_nonempty_of_submultiplicative (cotypeAt E phaseLaw 2 2)
      (cotypeAt_mul_le isUnitLaw_phaseLaw le_rfl) (Finset.nonempty_range_add_one (n := k))
      (fun _ ↦ n)
  let r := cotypeAt E phaseLaw 2 2 n / ENNReal.ofReal √n
  have hr : r < 1 := (ENNReal.div_lt_iff (.inl hn) (.inl ENNReal.ofReal_ne_top)).mpr (by simpa)
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (π / 2) * r ^ (k + 1)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr).comp (tendsto_add_atTop_nat 1))
      (.inr ENNReal.ofReal_ne_top)
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const one_pos).exists
  have hsign : cotypeAt E rademacherMeasure 2 2 (n ^ (k + 1)) <
      ENNReal.ofReal √(n ^ (k + 1) : ℕ) := calc
    _ ≤ ENNReal.ofReal (π / 2) * cotypeAt E phaseLaw 2 2 n ^ (k + 1) :=
      (cotypeAt_rademacherMeasure_le_pi_div_two_mul_phaseLaw one_le_two).trans
        (mul_le_mul' le_rfl (hpow k))
    _ = ENNReal.ofReal (π / 2) * r ^ (k + 1) * ENNReal.ofReal √n ^ (k + 1) := by
      rw [mul_assoc, ← mul_pow, ENNReal.div_mul_cancel hn ENNReal.ofReal_ne_top]
    _ < 1 * ENNReal.ofReal √n ^ (k + 1) :=
      ENNReal.mul_lt_mul_left (pow_ne_zero _ hn) (by finiteness) hk
    _ = _ := by
      rw [one_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Nat.cast_pow,
        Real.sqrt_pow (Nat.cast_nonneg n)]
  obtain ⟨q, hq, hq', hC⟩ := exists_cot_rademacherMeasure_lt_top_of_cotypeAt_lt_sqrt hsign
  exact ⟨q, hq, hq', cot_phaseLaw_le_rademacherMeasure.trans_lt hC⟩

/-- **Finite test for unit laws.** Let `u` be a unit probability law over an `RCLike` field, that
is, the law of uniform signs or phases. If at one length `n` the optimal cotype-two constant for
`u` is strictly below `√n`, the space has finite cotype for `u`. The hypothesis excludes
`n = 0`. -/
theorem exists_cot_lt_top_of_cotypeAt_lt_sqrt {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [NormedSpace 𝕜 E] {u : Measure 𝕜} [IsProbabilityMeasure u]
    (hu : IsUnitLaw u) {n : ℕ} (h : cotypeAt E u 2 2 n < ENNReal.ofReal √n) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E u q q < ∞ := by
  rcases IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw.{0} hu E with
    ⟨_, hE⟩ | ⟨_, hE⟩
  · have hat (q : ℝ≥0∞) (m : ℕ) : cotypeAt E u q q m = cotypeAt E rademacherMeasure q q m := by
      simp only [cotypeAt_def, hE]
    simpa only [cot_def, hat] using
      exists_cot_rademacherMeasure_lt_top_of_cotypeAt_lt_sqrt (hat 2 n ▸ h)
  · have hat (q : ℝ≥0∞) (m : ℕ) : cotypeAt E u q q m = cotypeAt E phaseLaw q q m := by
      simp only [cotypeAt_def, hE]
    simpa only [cot_def, hat] using exists_cot_phaseLaw_lt_top_of_cotypeAt_lt_sqrt (hat 2 n ▸ h)

end TauCeti.TypeCotype
