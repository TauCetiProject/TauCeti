/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Normed.Module.TypeCotype.Block
import TauCeti.Analysis.Normed.Module.TypeCotype.Dyadic
import TauCeti.Analysis.Normed.Module.TypeCotype.NearExtremizer
import TauCeti.Analysis.SpecificLimits.PowerSaving

/-!
# Quantitative type and cotype from a missing finite block

Suppose a real or complex normed space admits no linear embedding of a given coordinate
space with distortion at most `1 + ε`, where `0 < ε ≤ 1`.
For unit coefficients we obtain the following bounds.

* Excluding `ℓ¹_N` bounds the matched type constant by five up to exponent
  `1 + (ε / (50 N)) ^ (N + 1)`.
* Excluding `ℓ∞_N` bounds the matched cotype constant by five from exponent
  `(50 N / ε) ^ (2 (N + 1))` onwards.

The near-extremizer theorems give a deficit at length `N` in the second-moment test.
Writing `k` for the relevant power and `a = (ε / (50 N)) ^ k`, Bernoulli's inequality
gives `N ^ (4 a) ≤ 1 + (ε / (20 N)) ^ k`. Thus both deficits yield the same power
saving `2 a`. Submultiplicativity propagates this saving to the dyadic sums controlling
the uniform constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–108.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Real

namespace TauCeti.TypeCotype

variable {N k : ℕ} {ε : ℝ}

private theorem block_deficit_le (hN : 0 < N) (hk : 0 < k) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {c : ℝ} (hc : 20 ≤ c) : (ε / (c * N)) ^ k ≤ 1 / 20 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc' : 0 < c := by linarith
  have h : ε / (c * N) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ (mul_pos hc' (Nat.cast_pos.mpr hN)) (by norm_num)]
    nlinarith
  exact (pow_le_of_le_one (by positivity) (by linarith) hk.ne').trans h

private theorem block_rpow_le (hN : 0 < N) (hk : N + 1 ≤ k) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (N : ℝ) ^ (4 * (ε / (50 * N)) ^ k) ≤ 1 + (ε / (20 * N)) ^ k := by
  let a := (ε / (50 * N)) ^ k
  have ha : a ≤ 1 / 20 := block_deficit_le hN (by omega) hε hε₁ (by norm_num)
  have ha₀ : 0 < a := by unfold a; positivity
  have hratio : 4 * (N : ℝ) ≤ (5 / 2 : ℝ) ^ k := by
    calc
      _ ≤ 4 * (2 : ℝ) ^ (N - 1) := by
        have h : N ≤ 2 ^ (N - 1) := by
          have := (N - 1).lt_two_pow_self
          omega
        gcongr
        exact_mod_cast h
      _ = (2 : ℝ) ^ (N + 1) := by
        rw [show N + 1 = N - 1 + 2 by omega, pow_add]
        ring
      _ ≤ (5 / 2 : ℝ) ^ k :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  calc
    _ ≤ 1 + 4 * a * (N - 1 : ℝ) := by
      simpa only [show 1 + ((N : ℝ) - 1) = N by ring] using rpow_one_add_le_one_add_mul_self
        (s := (N : ℝ) - 1) (by linarith [Nat.cast_nonneg (α := ℝ) N])
        (p := 4 * a) (by positivity) (by linarith)
    _ ≤ 1 + (5 / 2 : ℝ) ^ k * a := by nlinarith [mul_le_mul_of_nonneg_right hratio ha₀.le]
    _ = _ := by
      unfold a
      rw [← mul_pow]
      congr 1
      ring

private theorem dyadic_le_of_block_deficit {f : ℕ → ℝ≥0∞}
    (hf : Monotone f) (hmul : ∀ i j, f (i * j) ≤ f i * f j)
    (hsqrt : ∀ i : ℕ, f i ≤ (i : ℝ≥0∞) ^ (1 / 2 : ℝ)) (h₁ : f 1 = 1)
    (hN : 0 < N) (hk : N + 1 ≤ k) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (h : f N ≤ ENNReal.ofReal √(N / (1 + (ε / (20 * N)) ^ k)))
    {b : ℝ} (hb : 1 / (ε / (50 * N)) ^ k ≤ b) :
    2 * (∑' j : ℕ, (((2 : ℝ≥0∞) ^ j) ^ (1 / b - 1 / 2) * f (2 ^ j)) ^ b) ^ (1 / b) ≤ 5 := by
  let a := (ε / (50 * N)) ^ k
  let δ := (ε / (20 * N)) ^ k
  have ha : 0 < a := by unfold a; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have ha' : a ≤ 1 / 20 := block_deficit_le hN (by omega) hε hε₁ (by norm_num)
  have hδ' : δ ≤ 1 / 20 := block_deficit_le hN (by omega) hε hε₁ le_rfl
  have hN₂ : 2 ≤ N := by
    by_contra!
    have hlt : ENNReal.ofReal √((N : ℝ) / (1 + δ)) < 1 := by
      rw [ENNReal.ofReal_lt_one, Real.sqrt_lt' one_pos]
      rw [div_lt_iff₀ (by positivity)]
      have hn : (N : ℝ) = 1 := by exact_mod_cast (show N = 1 by omega)
      linarith
    exact (h.trans_lt hlt).not_ge (h₁.ge.trans (hf hN))
  have hpow : (N : ℝ) ^ (4 * a) ≤ 1 + δ := block_rpow_le hN hk hε hε₁
  have hgain : f N ≤ (N : ℝ≥0∞) ^ (1 / 2 - 2 * a) := by
    refine h.trans ?_
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_sub (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_le_iff,
      div_pow (Real.sqrt N) _ 2,
      Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    refine ⟨by positivity, div_le_div_of_nonneg_left (by positivity) (by positivity) ?_⟩
    simpa only [Nat.cast_ofNat, show 2 * a * 2 = 4 * a by ring] using hpow
  have hs (i : ℕ) (hi : 0 < i) : f i ≤ ENNReal.ofReal √i := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_natCast]
    exact hsqrt i
  refine (mul_le_mul' le_rfl (hf.tsum_dyadic_rpow_rpow_le_two_mul_rpow_of_map_mul_le_mul hmul hs hN₂
    (by positivity) (by linarith) hgain ?_)).trans ?_
  · rw [show 2 / (2 * a) = 1 / a by ring]
    exact hb
  · rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_ofNat (n := 5)]
    apply ENNReal.ofReal_le_ofReal
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := Real.rpow_le_rpow_of_exponent_le hn (show 2 * a ≤ 4 * a by linarith)
    linarith

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- If `E` contains no copy of `ℓ¹_N` with distortion at most `1 + ε`, its matched type
constant is at most five for every exponent up to `1 + (ε / (50 N)) ^ (N + 1)`. -/
theorem tau_le_five_of_not_exists_continuousLinearMap_l1 (hν : IsUnitLaw ν)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmiss : ¬ ∃ (T : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * b * ‖x‖)
    {p : ℝ≥0∞} (hp' : p ≤ ENNReal.ofReal (1 + (ε / (50 * N)) ^ (N + 1))) :
    tau E ν p p ≤ 5 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine (hmiss ⟨0, 1, one_pos, fun x ↦ ?_⟩).elim
    rw [Subsingleton.elim x 0, map_zero, norm_zero]
    simp
  by_cases hp : p = 0
  · subst p
    refine tau_le_iff.mpr fun n x ↦ ?_
    rw [lawNorm_def, eLpNorm_exponent_zero (Continuous.aestronglyMeasurable (by fun_prop))]
    simp
  let a := (ε / (50 * N)) ^ (N + 1)
  let δ := (ε / (20 * N)) ^ (N + 1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 / 20 := block_deficit_le hN (by omega) hε hε₁ (by norm_num)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : typeAt E ν 2 2 N ≤ ENNReal.ofReal √((N : ℝ) / (1 + δ)) := by
    have h : typeAt E ν 2 2 N ≤ ENNReal.ofReal √((1 - δ) * N) :=
      le_of_not_gt fun hlt ↦ hmiss (exists_continuousLinearMap_l1_of_lt_typeAt hν hε hε₁ le_rfl hlt)
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
    rw [le_div_iff₀ (add_pos one_pos hδ)]
    nlinarith [mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) N)]
  have hpq := Real.HolderConjugate.conjExponent (show 1 < 1 + a by linarith)
  have hb : 1 / a ≤ (1 + a).conjExponent := by
    rw [hpq.conjugate_eq, add_sub_cancel_left]
    exact div_le_div_of_nonneg_right hpq.lt.le ha.le
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hd := dyadic_le_of_block_deficit typeAt_monotone (typeAt_mul_le hν le_rfl)
    (fun _ ↦ typeAt_two_le_sqrt (hν.ae_norm_eq_one.mono fun _ hz ↦ hz.le))
    (by rw [typeAt_one two_ne_zero, hν.eLpNorm_id two_ne_zero]) hN le_rfl hε hε₁ ht hb
  have hc : (2 : ℝ≥0∞) ^ (1 / (1 + a)) ≤ 2 := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (one_div_le_one_div_of_le one_pos hpq.lt.le)
  refine (tau_mono_matched_exponent hp hp').trans
    ((tau_ofReal_ofReal_le_two_rpow_mul_tsum_dyadic_rpow_rpow hpq (by linarith)).trans ?_)
  exact (mul_le_mul' hc le_rfl).trans hd

/-- If `E` contains no copy of `ℓ∞_N` with distortion at most `1 + ε`, its matched cotype
constant is at most five for every exponent at least `(50 N / ε) ^ (2 (N + 1))`. -/
theorem cot_le_five_of_not_exists_continuousLinearMap_pi (hν : IsUnitLaw ν)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmiss : ¬ ∃ (T : (Fin N → 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
      ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ (1 + ε) * b * ‖x‖)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((50 * N / ε) ^ (2 * (N + 1))) ≤ q) :
    cot E ν q q ≤ 5 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine (hmiss ⟨0, 1, one_pos, fun x ↦ ?_⟩).elim
    rw [Subsingleton.elim x 0, map_zero, norm_zero]
    simp
  let k := 2 * (N + 1)
  let a := (ε / (50 * N)) ^ k
  let δ := (ε / (20 * N)) ^ k
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 / 20 := block_deficit_le hN (by unfold k; omega) hε hε₁ (by norm_num)
  have hb : 2 ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
  have hq' : ENNReal.ofReal (1 / a) ≤ q := by
    simpa only [a, k, one_div, ← inv_pow, inv_div] using hq
  have hd : cotypeAt E ν 2 2 N ≤ ENNReal.ofReal √((N : ℝ) / (1 + δ)) := by
    have hδ : 0 ≤ δ := by unfold δ; positivity
    exact le_of_not_gt fun hlt ↦ hmiss
      (exists_continuousLinearMap_pi_of_lt_cotypeAt hν hε hε₁ hδ le_rfl hlt)
  have : ν.IsNegInvariant := hν.symmetricLaw.isNegInvariant
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hs := dyadic_le_of_block_deficit cotypeAt_monotone (cotypeAt_mul_le hν le_rfl)
    (fun _ ↦ cotypeAt_two_le_sqrt hν.ae_norm_eq_one one_le_two)
    (by rw [cotypeAt_one two_ne_zero, hν.eLpNorm_id two_ne_zero, inv_one])
    hN (by unfold k; omega : N + 1 ≤ k) hε hε₁ hd (le_refl (1 / a))
  have hc : (3 : ℝ≥0∞) ^ (1 / (1 / a)) ≤ 2 := by
    calc
      _ ≤ ((2 : ℝ≥0∞) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        refine (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 3)
          (one_div_le_one_div_of_le zero_lt_two hb)).trans ?_
        exact ENNReal.rpow_le_rpow (by norm_num) (by norm_num)
      _ = 2 := by rw [← ENNReal.rpow_natCast_mul]; norm_num
  refine (cot_anti_matched_exponent (by positivity) hq').trans
    ((cot_ofReal_ofReal_le_three_rpow_mul_tsum_dyadic_rpow_rpow (hν.memLp_id _) hb).trans ?_)
  exact (mul_le_mul' hc le_rfl).trans hs

end TauCeti.TypeCotype
