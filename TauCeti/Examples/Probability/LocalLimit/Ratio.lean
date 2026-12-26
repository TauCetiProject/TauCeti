/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.LocalLimit.Ratio
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Field.UniformRatio
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.LocalLimit.Stable.PowerTail
import TauCeti.Probability.RandomWalk.PassageTime

/-!
# Examples of local limit theorems as uniform ratio limits

Here `Sₙ` is the sum of the first `n` steps, and `τₖ` is the first time at which the walk started at
`k` is at `0`.

* **Tails of index `0 < α < 1`.** If the right tail of the steps is asymptotic to a positive
  constant times `x ^ (-α)` and the left tail is negligible, the limit density vanishes on
  `(-∞, 0]`, and the ratio form holds uniformly over the admissible `k` with
  `r n ^ (1 / α) ≤ k ≤ R n ^ (1 / α)`, for `0 < r`.
* **First passage with tails of index `1 < α < 2`.** For centred steps at least `-1` with a right
  tail asymptotic to a positive constant times `x ^ (-α)`, the limit density is positive on the
  line, and the ratio form for `P(τₖ = n)` holds uniformly over the admissible `k` with
  `1 ≤ k ≤ A n ^ (1 / α)`.
* **First passage of the simple random walk.** The ratio form holds uniformly over the `k` with
  `1 ≤ k ≤ A √n` and the parity of `n`.
* **The window is needed.** For the passage time `Tₙ` of the simple random walk to the level `n`,
  the ratio form is uniform over `m ≥ r n²` for each `r > 0`, but not over all `m`: at `m = n` the
  ratio tends to `0`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitRatio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℝ} {s : ℝ≥0} {c : ℤ} {d : ℕ}

/-- For steps with a right tail of index `0 < α < 1` and a negligible left tail,
`(n ^ (1 / α) / d) · P(Sₙ = k) / f (k / n ^ (1 / α)) → 1` uniformly over the `k` in `n c + dℤ` with
`r ≤ k / n ^ (1 / α) ≤ R`, where `f` is the density of `stableMeasure α 1 s (s tan (π α / 2))`,
which is positive exactly on `(0, ∞)`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s) (hα0 : 0 < α) (hα : α < 1)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + 1))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - 1)))) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      k / (n : ℝ) ^ α⁻¹ ∈ Set.Icc r R →
      |(n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ range n, X i ω = k} /
        stablePDFReal α 1 s (s * Real.tan (Real.pi * α / 2)) (k / (n : ℝ) ^ α⁻¹) - 1| ≤ ε := by
  have hpos (y : ℝ) (hy : y ∈ Set.Icc r R) :
      0 < stablePDFReal α 1 s (s * Real.tan (Real.pi * α / 2)) y := by
    rw [stablePDFReal_one_pos_iff_of_lt_one ⟨hα0, hα⟩ hs, stableS1Location_of_ne_one hα.ne,
      one_mul, sub_self]
    exact hr.trans_le hy.1
  have h := isCompact_Icc.eventually_forall_norm_div_sub_one_le (l := atTop)
    (p := fun (n : ℕ) (k : ℤ) ↦ (d : ℤ) ∣ k - n * c ∧ k / (n : ℝ) ^ α⁻¹ ∈ Set.Icc r R)
    (u := fun n k ↦ (n : ℝ) ^ α⁻¹ / d * P.real {ω | ∑ i ∈ range n, X i ω = k})
    (continuous_stablePDFReal α 1 s _).continuousOn (fun y hy ↦ (hpos y hy).ne')
    (.of_forall fun n k hk ↦ hk.2) fun ε hε ↦ by
      filter_upwards [hindep.localLimit_lattice_of_tendsto_tails_of_lt_one hident hspan hs hα0 hα
        hright hleft ε hε] with n hn k hk
      simpa only [Real.norm_eq_abs, one_mul] using hn k hk.1
  simpa only [Real.norm_eq_abs, and_imp] using h

/-- For centred steps at least `-1` with a right tail of index `1 < α < 2`,
`(n ^ (1 / α) / d) · n · P(τₖ = n) / (k f (-k / n ^ (1 / α))) → 1` uniformly over the `k` with
`1 ≤ k ≤ A n ^ (1 / α)` and `d ∣ k + n c`, where `f` is the density of
`stableMeasure α 1 s (s tan (π α / 2))`. -/
example {Y : ℕ → Ω → ℤ} (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω) (hspan : (P.map (Y 0)).HasMaximalSpan c d)
    (hmean : P[fun ω ↦ (Y 0 ω : ℝ)] = 0) (hs : 0 < s) (hα1 : 1 < α) (hα : α < 2)
    (htail : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < Y 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + 1)))) (A : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≠ 0 → (d : ℤ) ∣ k + n * c →
      k ≤ A * (n : ℝ) ^ α⁻¹ →
      |(n : ℝ) ^ α⁻¹ / d * n * P.real {ω | (∀ t < n, 0 < (k : ℤ) + ∑ i ∈ range t, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} /
        (k * stablePDFReal α 1 s (s * Real.tan (Real.pi * α / 2)) (-k / (n : ℝ) ^ α⁻¹)) - 1|
          ≤ ε := by
  -- The steps are bounded below, so the left tail vanishes from some point on.
  have hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | Y 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - 1))) := by
    rw [sub_self, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have h0 : P {ω | (Y 0 ω : ℝ) < -x} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hstep.mono fun ω hω ↦ ?_)
      rw [Set.mem_ofPred_eq, not_lt]
      have : (-1 : ℝ) ≤ Y 0 ω := by exact_mod_cast hω
      linarith
    simp [measureReal_def, h0]
  have h := hindep.localLimit_firstHit_ratio_of_localLimit hident hstep
    (a := fun n ↦ (n : ℝ) ^ α⁻¹) (b := 0) (isCompact_Icc (a := -A) (b := 0))
    (continuous_stablePDFReal α 1 s (s * Real.tan (Real.pi * α / 2))).continuousOn
    (fun y _ ↦ (stablePDFReal_pos_of_one_le ⟨hα1.le, hα.le⟩ (by simp) hs _ y).ne')
    (by simpa [hmean] using
      hindep.localLimit_lattice_of_tendsto_tails_of_one_lt hident hspan hs hα1 hα htail hleft)
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop 0] with n hn hn0 k hk hdvd hkA
  have hpos : 0 < (n : ℝ) ^ α⁻¹ := by positivity
  simpa using hn k hk hdvd (by
    rw [Pi.zero_apply, sub_zero, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith [k.cast_nonneg (α := ℝ)])

variable {ξ : ℕ → Ω → ℤ}

/-- For the simple random walk, `(√n / 2) · n · P(τₖ = n) / (k g(-k / √n)) → 1` uniformly over the
`k` with `1 ≤ k ≤ A √n` and the parity of `n`, where `g` is the density of `N(0, 1)`. -/
example (h : IsSimpleRandomWalk P ξ) (A : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≠ 0 → 2 ∣ (k : ℤ) + n → k ≤ A * √(n : ℝ) →
      |√(n : ℝ) / 2 * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0} /
        (k * gaussianPDFReal 0 1 (-k / √(n : ℝ))) - 1| ≤ ε := by
  have hspan : (P.map (ξ 0)).HasMaximalSpan 1 2 := (h.hasLaw 0).map_eq ▸ hasMaximalSpan_signLaw
  have hlaw := (h.hasLaw 0).intCast_of_signLaw
  simpa [hlaw.integral_rademacherMeasure, hlaw.variance_rademacherMeasure] using
    h.indep.localLimit_firstHit_ratio_gaussianPDFReal (h.identDistrib · 0) (h.ae_neg_one_le 0)
      hspan (hlaw.memLp_rademacherMeasure 2) A

/-- The lower bound `r n² ≤ m`, `r > 0`, in the ratio form for the passage times `Tₙ` cannot be
dropped. At the smallest value `m = n`, `P(Tₙ = n) = 2 ^ (-n)` is of smaller order than the Lévy
density at `1 / n`, which is of order `n ^ (3 / 2) e ^ (-n / 2)`. -/
example (h : IsSimpleRandomWalk P ξ) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≡ n [MOD 2] →
      |(n : ℝ) ^ 2 / 2 * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} /
        levyPDFReal 0 1 (m / (n : ℝ) ^ 2) - 1| ≤ ε := by
  intro H
  -- At `m = n` the ratio is `√(2π) / 2 · √n · (√e / 2) ^ n`.
  have hlim : Tendsto (fun n : ℕ ↦ √(2 * Real.pi) / 2 * (n * (Real.exp (1 / 2) / 2) ^ n)) atTop
      (𝓝 0) := by
    have he : Real.exp (1 / 2) / 2 < 1 := by
      rw [div_lt_one two_pos, ← Real.lt_log_iff_exp_lt two_pos]
      linarith [Real.log_two_gt_d9]
    simpa using (tendsto_self_mul_const_pow_of_lt_one (by positivity) he).const_mul
      (√(2 * Real.pi) / 2)
  obtain ⟨n, hn, hlt, hn0⟩ := ((H (1 / 2) one_half_pos).and
    ((hlim.eventually_lt_const one_half_pos).and (eventually_gt_atTop 0))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hP : P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = n} = 1 / 2 ^ n := by
    simpa [hn'.ne'] using h.measureReal_hittingAfter_natCast_eq_add_two_mul hn0.ne' 0
  have hg : levyPDFReal 0 1 (n / (n : ℝ) ^ 2) =
      (√(2 * Real.pi))⁻¹ * (n * √(n : ℝ)) * (Real.exp (1 / 2) ^ n)⁻¹ := by
    have hx : (n : ℝ) / (n : ℝ) ^ 2 = (n : ℝ)⁻¹ := by field_simp
    have hpow : (n : ℝ)⁻¹ ^ (-(3 / 2 : ℝ)) = n * √(n : ℝ) := by
      rw [Real.rpow_neg_eq_inv_rpow, inv_inv, Real.rpow_three_div_two_eq_mul_sqrt]
    rw [hx, levyPDFReal_of_lt (by positivity), sub_zero, hpow, one_div, Real.sqrt_inv,
      ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 2
    field_simp
  have hratio := (abs_le.1 (hn n rfl)).1
  have hsqrt : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast hn0))
  have hle : (n : ℝ) ^ 2 / 2 * (1 / 2 ^ n) / levyPDFReal 0 1 (n / (n : ℝ) ^ 2) ≤
      √(2 * Real.pi) / 2 * (n * (Real.exp (1 / 2) / 2) ^ n) := by
    calc _ = √(2 * Real.pi) / 2 * (√(n : ℝ) * (Real.exp (1 / 2) / 2) ^ n) := by
          rw [hg, div_pow]
          field_simp
          rw [Real.sq_sqrt hn'.le]
      _ ≤ _ := by gcongr
  rw [hP] at hratio
  linarith

end TauCeti.Examples.LocalLimitRatio
