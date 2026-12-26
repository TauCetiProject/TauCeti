/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.Process.SkorokhodSpace.AsymptoticEquicontinuity
import TauCeti.Probability.Process.SkorokhodSpace.Donsker

/-!
# The modulus of continuity of a random walk

Let `S k = ξ 0 + ⋯ + ξ (k - 1)` be a random walk with independent identically distributed
square-integrable real steps of mean `m`. At scale `√n`, the centred walk `S k - k m` moves little
over short time intervals, uniformly up to a time of order `n`: for all `A`, `ε > 0` and `δ > 0`
there is `η > 0` such that, for all `n ≥ 1`, the walk moves by at least `ε √n` within `η n` steps
after some time `i ≤ A n` with probability at most `δ`
(`ProbabilityTheory.iIndepFun.exists_measure_exists_le_abs_partialSum_sub_le`).

This is the uniform tightness of the increments in Donsker's theorem, stated for the walk itself. It
is deduced from Donsker's theorem in the Skorokhod space, whose limit has continuous paths.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 7.3,
  for the modulus of continuity of random continuous paths, and Theorem 14.1, p. 146, for Donsker's
  theorem in the Skorokhod space.
-/

public section

open Filter MeasureTheory
open Finset (range)
open TauCeti.Cadlag (stepPath stepPath_apply)
open TauCeti.Probability (partialSum partialSum_apply)
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

/-- At the times `(i + k) / n` and `i / n`, the rescaled centred step path of the walk with steps
`x` takes values at distance at least `ε`, if `|S (i + k) - S i - k m| ≥ ε √n`. -/
private theorem ofReal_le_edist_stepPath_of_le_abs {x : ℕ → ℝ} {m ε : ℝ} {n i k : ℕ}
    (hn : 0 < n) (h : ε * √n ≤ |∑ j ∈ range (i + k), x j - ∑ j ∈ range i, x j - k * m|) :
    ENNReal.ofReal ε ≤
      edist (stepPath n (fun j ↦ (√n)⁻¹ * (∑ l ∈ range j, x l - j * m)) ((i + k : ℕ) / n))
        (stepPath n (fun j ↦ (√n)⁻¹ * (∑ l ∈ range j, x l - j * m)) (i / n)) := by
  have hsqrt : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [stepPath_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ≥0).2 hn.ne'),
    Nat.floor_natCast]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hsqrt), ← div_eq_inv_mul, le_div_iff₀ hsqrt]
  refine h.trans_eq (congrArg _ ?_)
  push_cast
  ring

/-- **The modulus of continuity of a random walk.** Let `S k = ξ 0 + ⋯ + ξ (k - 1)` be the partial
sums of independent identically distributed square-integrable real variables of mean `m`. For all
`A`, `ε > 0` and `δ > 0` there is `η > 0` such that, for all `n ≥ 1`, the probability that
`|S (i + k) - S i - k m| ≥ ε √n` for some `i ≤ A n` and `k ≤ η n` is at most `δ`. -/
theorem exists_measure_exists_le_abs_partialSum_sub_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hL2 : MemLp (ξ 0) 2 P) (A : ℝ) {ε : ℝ}
    (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ n : ℕ, 0 < n → P {ω | ∃ i k : ℕ, i ≤ A * n ∧ k ≤ η * n ∧
      ε * √n ≤ |partialSum ξ (i + k) ω - partialSum ξ i ω - k * P[ξ 0]|} ≤ δ := by
  have := hξ.isProbabilityMeasure
  have h := hξ.tendstoInDistribution_stepPath_brownian hident hL2
    (Z := fun ω : C(ℝ≥0, ℝ) ↦ TauCeti.Cadlag.ofContinuous (√(Var[ξ 0; P]) • ω))
    TauCeti.isBrownianReal_eval_wienerMeasure.toIsPreBrownianReal
    fun t ↦ .of_forall fun ω ↦ by simp
  obtain ⟨η, hη, hev⟩ := h.cadlag_exists_eventually_measure_exists_le_edist_le
    (.of_forall fun ω ↦ by
      simpa only [TauCeti.Cadlag.coe_ofContinuous] using (√(Var[ξ 0; P]) • ω).continuous)
    (A.toNNReal + 1) (ENNReal.ofReal_pos.2 hε) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨min (1 / (N + 1)) ((η : ℝ) / 2), by positivity, fun n hn0 ↦ ?_⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hN1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rcases lt_or_ge n N with hnN | hNn
  · -- For `n < N` there is no step within `η n < 1`.
    refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans zero_le
    intro ω ⟨i, k, _, hk, hle⟩
    have hk1 : (k : ℝ) < 1 := calc
      (k : ℝ) ≤ 1 / (N + 1) * n := hk.trans (by gcongr; exact min_le_left _ _)
      _ < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]
        exact_mod_cast hnN.trans (Nat.lt_succ_self N)
    obtain rfl : k = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hk1)
    simp only [add_zero, sub_self, Nat.cast_zero, zero_mul, abs_zero] at hle
    exact hle.not_gt (by positivity)
  refine (measure_mono ?_).trans (hN n hNn)
  rintro ω ⟨i, k, hi, hk, hle⟩
  have hiA : (i : ℝ) / n ≤ A := (div_le_iff₀ hnR).2 hi
  have hkη : (k : ℝ) / n ≤ min (1 / ((N : ℝ) + 1)) ((η : ℝ) / 2) :=
    (div_le_iff₀ hnR).2 (by exact_mod_cast hk)
  have hi' : (i : ℝ≥0) / n ≤ A.toNNReal := by
    rw [← NNReal.coe_le_coe]; push_cast; exact hiA.trans (Real.le_coe_toNNReal A)
  have hk' : (k : ℝ≥0) / n ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; exact (hkη.trans (min_le_left _ _)).trans hN1
  refine ⟨(i + k : ℕ) / n, ?_, i / n, hi'.trans le_self_add, ?_, ?_⟩
  · rw [Nat.cast_add, add_div]
    gcongr
  · rw [NNReal.dist_eq]
    push_cast
    rw [add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have : (0 : ℝ) < η := hη
    linarith [hkη.trans (min_le_right _ _)]
  · exact ofReal_le_edist_stepPath_of_le_abs hn0 (by simpa only [partialSum_apply] using hle)

end ProbabilityTheory.iIndepFun
