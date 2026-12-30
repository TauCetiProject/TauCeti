/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Martingale.Difference.Independent
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Kolmogorov's maximal inequality

For independent square-integrable centred real random variables `X i` with partial sums `S k`, the
probability that some `|S k|`, `k ≤ n`, is at least `a > 0` is at most
`(∑ i < n, Var (X i)) / a ^ 2`
(`ProbabilityTheory.iIndepFun.measureReal_exists_le_abs_partialSum_le`). This is Chebyshev's
inequality for `S n`, with the running maximum of `|S k|` in place of `|S n|`.

The partial sums form a martingale, so their squares form a submartingale, to which Doob's maximal
inequality applies.

Applied to the variables from an index on, the inequality bounds the oscillation of the partial sums
over a window of indices
(`ProbabilityTheory.iIndepFun.measureReal_exists_le_abs_sum_sub_sum_le`).

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition (version of 11 January 2019),
  Theorem 2.5.5, p. 91.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open TauCeti.Probability (partialSum partialSum_apply ae_forall_le_partialSum_eq memLp_partialSum
  drawFiltration)

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Kolmogorov's maximal inequality for measurable random variables. -/
private theorem measureReal_exists_le_abs_partialSum_le_of_measurable {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hXm : ∀ i, Measurable (X i)) (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, μ[X i] = 0) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} ≤ (∑ i ∈ range n, Var[X i; μ]) / a ^ 2 := by
  have := hind.isProbabilityMeasure
  have hSL (k : ℕ) : MemLp (partialSum X k) 2 μ := memLp_partialSum fun i _ ↦ hX i
  have hM := hind.martingale_partialSum (fun i ↦ (hXm i).stronglyMeasurable)
    (fun i ↦ (hX i).integrable one_le_two) hmean
  have hsub : Submartingale (fun k ω ↦ partialSum X k ω ^ 2) (drawFiltration X hXm) μ := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hM.norm_rpow one_le_two fun k ↦ by
        simpa only [Real.rpow_two] using (hSL k).integrable_norm_pow two_ne_zero
  have hmean0 : μ[partialSum X n] = 0 := by
    simp only [partialSum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hX i).integrable one_le_two]
    exact sum_eq_zero fun i _ ↦ hmean i
  have hvar : ∫ ω, partialSum X n ω ^ 2 ∂μ = ∑ i ∈ range n, Var[X i; μ] := by
    rw [← variance_of_integral_eq_zero (hSL n).aestronglyMeasurable.aemeasurable hmean0,
      ← IndepFun.variance_sum (fun i _ ↦ hX i) fun i _ j _ hij ↦ hind.indepFun hij]
    congr 1
    ext ω
    simp [partialSum_apply]
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (c : ℝ) = a ^ 2 := ⟨⟨a ^ 2, sq_nonneg a⟩, rfl⟩
  have hE : {ω | ∃ k ≤ n, (c : ℝ) ≤ partialSum X k ω ^ 2} =
      {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} := by
    ext ω
    simp only [hc, Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    rw [← sq_abs (partialSum X k ω), pow_le_pow_iff_left₀ ha.le (abs_nonneg _) two_ne_zero]
  have h := hsub.submartingaleOnCover.mul_measure_exists_le_le_le c n (hsub.integrable n)
    (ae_of_all _ fun ω ↦ sq_nonneg _)
  rw [hE] at h
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ sq_nonneg _),
    ENNReal.coe_toReal, hc] at h'
  rw [le_div_iff₀' (by positivity)]
  exact h'.trans_eq hvar

/-- **Kolmogorov's maximal inequality.** Let `X i`, `i < n`, be independent square-integrable
random variables of mean `0`, with partial sums `S k`. For `a > 0`, the probability that some
`|S k|`, `k ≤ n`, is at least `a` is at most `(∑ i < n, Var (X i)) / a ^ 2`. -/
theorem measureReal_exists_le_abs_partialSum_le {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) {n : ℕ}
    (hX : ∀ i < n, MemLp (X i) 2 μ) (hmean : ∀ i < n, μ[X i] = 0) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} ≤ (∑ i ∈ range n, Var[X i; μ]) / a ^ 2 := by
  -- Replace the variables by a measurable independent family, vanishing from `n` on.
  obtain ⟨Y, hYm, hXY, hY0, hindY⟩ := hind.exists_measurable_ae_eq (s := {i | i < n})
    (fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable) 0
  have hset : μ.real {ω | ∃ k ≤ n, a ≤ |partialSum X k ω|} =
      μ.real {ω | ∃ k ≤ n, a ≤ |partialSum Y k ω|} :=
    measureReal_congr <| Filter.Eventually.set_eq <|
      (ae_forall_le_partialSum_eq (n := n) hXY).mono fun ω hω ↦
        exists_congr fun k ↦ and_congr_right fun hk ↦ by rw [hω k hk]
  rw [hset, sum_congr rfl fun i hi ↦ variance_congr (hXY i (mem_range.1 hi))]
  refine hindY.measureReal_exists_le_abs_partialSum_le_of_measurable hYm (fun i ↦ ?_) (fun i ↦ ?_)
    n ha
  · by_cases hi : i < n
    · exact (memLp_congr_ae (hXY i hi)).1 (hX i hi)
    · rw [hY0 i hi]
      have := hind.isProbabilityMeasure
      exact memLp_const 0
  · by_cases hi : i < n
    · rw [← integral_congr_ae (hXY i hi), hmean i hi]
    · simp [hY0 i hi]

/-- **Oscillation of partial sums over a window.** Let `X i` be independent random variables which,
for `i` in the window `m - L ≤ i < m + L`, are square integrable and centred with variance at most
`v`. The probability that some partial sum `∑_{i < k} X i`, with `k` at distance at most `L` from
`m`, is at distance at least `a > 0` from `∑_{i < m} X i` is at most `8 L v / a ^ 2`. -/
theorem measureReal_exists_le_abs_sum_sub_sum_le {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) {m L : ℕ}
    (hX : ∀ i, m - L ≤ i → i < m + L → MemLp (X i) 2 μ)
    (hmean : ∀ i, m - L ≤ i → i < m + L → μ[X i] = 0) {v : ℝ}
    (hv : ∀ i, m - L ≤ i → i < m + L → Var[X i; μ] ≤ v) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ k, m ≤ k + L ∧ k ≤ m + L ∧
      a ≤ |∑ i ∈ range k, X i ω - ∑ i ∈ range m, X i ω|} ≤ 8 * L * v / a ^ 2 := by
  have := hind.isProbabilityMeasure
  -- Compare both partial sums with the one at the left end `p` of the window, of length `q ≤ 2 L`.
  set p := m - L with hp
  obtain ⟨q, hq⟩ : ∃ q, p + q = m + L := ⟨m + L - p, by omega⟩
  have hshift (j : ℕ) (ω : Ω) : ∑ i ∈ range (p + j), X i ω - ∑ i ∈ range p, X i ω =
      partialSum (fun i ↦ X (p + i)) j ω := by
    rw [sum_range_add_sub_sum_range (X · ω), partialSum_apply]
  have hsub : {ω | ∃ k, m ≤ k + L ∧ k ≤ m + L ∧
      a ≤ |∑ i ∈ range k, X i ω - ∑ i ∈ range m, X i ω|} ⊆
      {ω | ∃ j ≤ q, a / 2 ≤ |partialSum (fun i ↦ X (p + i)) j ω|} := by
    rintro ω ⟨k, hk₁, hk₂, hk⟩
    have hk' := hshift (k - p) ω
    have hm' := hshift (m - p) ω
    rw [Nat.add_sub_of_le (by omega)] at hk' hm'
    by_contra hne
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hne
    have h₁ := hne (k - p) (by omega)
    have h₂ := hne (m - p) (by omega)
    rw [← hk'] at h₁
    rw [← hm'] at h₂
    rw [abs_lt] at h₁ h₂
    exact hk.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ (∑ i ∈ range q, Var[X (p + i); μ]) / (a / 2) ^ 2 :=
        (hind.precomp (add_right_injective p)).measureReal_exists_le_abs_partialSum_le
          (fun i _ ↦ hX _ (by omega) (by omega)) (fun i _ ↦ hmean _ (by omega) (by omega))
          (half_pos ha)
    _ ≤ 2 * L * v / (a / 2) ^ 2 := by
        gcongr
        calc _ ≤ ∑ _i ∈ range q, v := sum_le_sum fun i hi ↦
              hv _ (by omega) (by have := mem_range.1 hi; omega)
          _ = q * v := by simp
          _ ≤ 2 * L * v := ?_
        rcases L.eq_zero_or_pos with rfl | hL
        · simp [show q = 0 by omega]
        · have hv₀ : 0 ≤ v := (variance_nonneg _ _).trans (hv m (by omega) (by omega))
          gcongr
          exact_mod_cast (by omega : q ≤ 2 * L)
    _ = 8 * L * v / a ^ 2 := by
        field_simp
        ring

end ProbabilityTheory.iIndepFun
