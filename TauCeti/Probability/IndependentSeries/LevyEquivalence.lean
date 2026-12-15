/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.IndependentSeries.LevyOttaviani

/-!
# Lévy's equivalence theorem: convergence in probability

For the partial sums `S n = ∑ i < n, X i` of independent random variables, convergence in
probability already implies almost sure convergence, to the same limit. This fails for general
sequences of random variables, where convergence in probability only gives an almost surely
convergent subsequence; independence of the summands upgrades it to the whole sequence.

The variables take values in a seminormed group `E`, so the statements cover real random
variables as well as Banach-space-valued ones. The key estimate is the Lévy–Ottaviani
inequality `ProbabilityTheory.iIndepFun.mul_measureReal_exists_two_mul_lt_norm_partialSum_le`,
applied to the shifted family `X m, X (m + 1), …`: if all increments `S l - S k` with
`m ≤ k ≤ l` exceed `ε` in norm with probability at most `δ ≤ 1 / 2`, then the probability that
some `S k` with `k ≥ m` lies more than `2 * ε` away from `S m` is at most `2 * δ`. For partial
sums that are Cauchy in probability, the oscillation of `S` beyond time `m` therefore tends to
`0` in probability as `m → ∞`, so almost every path is Cauchy. The limit in probability is then
identified along an almost surely convergent subsequence. No completeness of `E` and no
measurability of the limit is needed.

## Main results

* `ProbabilityTheory.iIndepFun.ae_cauchySeq_partialSum_of_tendsto_measure`: if the partial sums
  of independent summands are Cauchy in probability, almost every path of partial sums is a
  Cauchy sequence; `ProbabilityTheory.iIndepFun.ae_exists_tendsto_partialSum_of_tendsto_measure`
  is the resulting almost sure convergence of the series when `E` is complete.
* `ProbabilityTheory.iIndepFun.ae_tendsto_partialSum_of_tendstoInMeasure`: if the partial sums
  of independent summands converge in probability to `g`, they converge to `g` almost surely.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition (version of 11 January 2019),
  Exercise 2.5.10, p. 91.
* Kiyosi Itô and Makiko Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. 5 (1968), 35–48, doi:10.18910/11410; Theorem 3.1, p. 37,
  and its proof, p. 38.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open TauCeti.Probability (partialSum partialSum_shift)

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]
  {X : ℕ → Ω → E}

namespace ProbabilityTheory.iIndepFun

/-- The Lévy–Ottaviani inequality for the tail beyond time `m`: if every increment `S l - S k`
with `m ≤ k ≤ l` exceeds `ε > 0` in norm with probability at most `δ ≤ 1 / 2`, then the
probability that some `S k` with `k ≥ m` is more than `2 * ε` away from `S m` is at most
`2 * δ`. -/
private theorem measure_exists_two_mul_lt_norm_partialSum_sub_le (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≤ 1 / 2)
    (h : ∀ k, m ≤ k → ∀ l, k ≤ l →
      μ.real {ω | ε < ‖partialSum X l ω - partialSum X k ω‖} ≤ δ) :
    μ {ω | ∃ k, m ≤ k ∧ 2 * ε < ‖partialSum X k ω - partialSum X m ω‖} ≤
      ENNReal.ofReal (2 * δ) := by
  have := hind.isProbabilityMeasure
  -- `Y` is the shifted family `X m, X (m + 1), …`, whose partial sums are increments of `S`.
  let Y : ℕ → Ω → E := fun i ↦ X (m + i)
  have hindY : iIndepFun Y μ := hind.precomp (add_right_injective m)
  have hYS (k : ℕ) (ω : Ω) : partialSum Y k ω = partialSum X (m + k) ω - partialSum X m ω :=
    partialSum_shift X m k ω
  -- `A n`: the event of the Lévy–Ottaviani inequality for `Y` with horizon `n`.
  let A (n : ℕ) : Set Ω := {ω | ∃ k ∈ Finset.Icc 1 n, 2 * ε < ‖partialSum Y k ω‖}
  have hA : Monotone A := fun n n' hnn' ω ⟨k, hk, hω⟩ ↦
    ⟨k, Finset.Icc_subset_Icc_right hnn' hk, hω⟩
  have hsub : {ω | ∃ k, m ≤ k ∧ 2 * ε < ‖partialSum X k ω - partialSum X m ω‖} ⊆ ⋃ n, A n := by
    rintro ω ⟨k, hk, hω⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    -- The time `k = m` is excluded, since the increment vanishes there and `0 < ε`.
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 fun hj ↦ by
      subst hj
      simp only [add_zero, sub_self, norm_zero] at hω
      linarith
    exact Set.mem_iUnion.2 ⟨j, j, Finset.mem_Icc.2 ⟨hj, le_rfl⟩, by rwa [hYS]⟩
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hLO := hindY.mul_measureReal_exists_two_mul_lt_norm_partialSum_le (n := n)
    (fun i _ ↦ hX (m + i)) (a := ε) (c := 1 - δ) fun k hk ↦ by
      have hkn := (Finset.mem_Icc.1 hk).2
      -- The good event `‖S (m + n) - S (m + k)‖ ≤ ε` and its complement cover the space.
      have hcover : (1 : ℝ) ≤
          μ.real {ω | ‖partialSum X (m + n) ω - partialSum X (m + k) ω‖ ≤ ε} +
            μ.real {ω | ε < ‖partialSum X (m + n) ω - partialSum X (m + k) ω‖} :=
        calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
          _ ≤ μ.real ({ω | ‖partialSum X (m + n) ω - partialSum X (m + k) ω‖ ≤ ε} ∪
              {ω | ε < ‖partialSum X (m + n) ω - partialSum X (m + k) ω‖}) :=
            measureReal_mono fun ω _ ↦ by
              simp only [Set.mem_union, Set.mem_ofPred_eq]
              exact le_or_gt _ _
          _ ≤ _ := measureReal_union_le _ _
      simp only [hYS, sub_sub_sub_cancel_right]
      linarith [h (m + k) (Nat.le_add_right m k) (m + n) (by omega)]
  have hlast : μ.real {ω | ε < ‖partialSum Y n ω‖} ≤ δ := by
    simpa only [hYS] using h m le_rfl (m + n) (Nat.le_add_right m n)
  nlinarith [mul_nonneg (sub_nonneg.2 hδ) (measureReal_nonneg (μ := μ) (s := A n))]

/-- If the partial sums are Cauchy in probability, then for every `ε > 0` almost every path of
partial sums eventually oscillates by at most `4 * ε`. -/
private theorem ae_exists_forall_norm_partialSum_sub_le (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hC : ∀ ε, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      μ {ω | ε ≤ dist (partialSum X p.1 ω) (partialSum X p.2 ω)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ m, ∀ k, m ≤ k → ∀ l, m ≤ l →
      ‖partialSum X k ω - partialSum X l ω‖ ≤ 4 * ε := by
  have := hind.isProbabilityMeasure
  -- `O m`: the oscillation of the partial sums beyond time `m` exceeds `4 * ε`.
  let O (m : ℕ) : Set Ω :=
    {ω | ∃ k, m ≤ k ∧ ∃ l, m ≤ l ∧ 4 * ε < ‖partialSum X k ω - partialSum X l ω‖}
  have hO (m : ℕ) :
      O m ⊆ {ω | ∃ k, m ≤ k ∧ 2 * ε < ‖partialSum X k ω - partialSum X m ω‖} := by
    rintro ω ⟨k, hk, l, hl, hω⟩
    simp only [Set.mem_ofPred_eq]
    by_contra! hc
    linarith [hc k hk, hc l hl, norm_sub_rev (partialSum X m ω) (partialSum X l ω),
      norm_sub_le_norm_sub_add_norm_sub (partialSum X k ω) (partialSum X m ω) (partialSum X l ω)]
  have hnull : μ (⋂ m, O m) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) bot_le
    rw [zero_add]
    set δ : ℝ := min ((η : ℝ) / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) one_half_pos
    -- Beyond some time `N`, every increment exceeds `ε` with probability at most `δ`.
    obtain ⟨N, hN⟩ : ∃ N, ∀ k, N ≤ k → ∀ l, k ≤ l →
        μ.real {ω | ε < ‖partialSum X l ω - partialSum X k ω‖} ≤ δ := by
      obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1 <|
        ENNReal.tendsto_nhds_zero.1 (hC ε hε) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
      refine ⟨max N₁ N₂, fun k hk l hkl ↦ ?_⟩
      have hlk := hN (l, k) ⟨le_of_max_le_left (hk.trans hkl), le_of_max_le_right hk⟩
      refine (measureReal_mono fun ω hω ↦ ?_).trans
        ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hlk |>.trans
          (ENNReal.toReal_ofReal hδ.le).le)
      rw [Set.mem_ofPred_eq, dist_eq_norm] at *
      exact hω.le
    calc μ (⋂ m, O m) ≤ μ (O N) := measure_mono (Set.iInter_subset _ N)
      _ ≤ ENNReal.ofReal (2 * δ) := (measure_mono (hO N)).trans <|
          measure_exists_two_mul_lt_norm_partialSum_sub_le hind hX hε (min_le_right _ _) hN
      _ ≤ η := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left ((η : ℝ) / 2) (1 / 2)])
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  simp only [Set.mem_iInter, not_forall] at hω
  obtain ⟨m, hm⟩ := hω
  refine ⟨m, fun k hk l hl ↦ ?_⟩
  by_contra! hkl
  exact hm ⟨k, hk, l, hl, hkl⟩

/-- **Partial sums that are Cauchy in probability are almost surely Cauchy.** Let `X` be an
independent family of almost everywhere measurable random variables in a seminormed group, with
partial sums `S n = ∑ i < n, X i`. If for every `ε > 0` the probability that `S k` and `S l` are
at least `ε` apart tends to `0` as `k, l → ∞`, then almost every sequence `n ↦ S n ω` is a Cauchy
sequence. -/
theorem ae_cauchySeq_partialSum_of_tendsto_measure (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hC : ∀ ε, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      μ {ω | ε ≤ dist (partialSum X p.1 ω) (partialSum X p.2 ω)}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, CauchySeq fun n ↦ partialSum X n ω := by
  have h := ae_all_iff.2 fun j : ℕ ↦
    ae_exists_forall_norm_partialSum_sub_le hind hX hC (Nat.one_div_pos_of_nat (n := j))
  filter_upwards [h] with ω hω
  refine Metric.cauchySeq_iff.2 fun r hr ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (div_pos hr four_pos)
  obtain ⟨m, hm⟩ := hω j
  refine ⟨m, fun k hk l hl ↦ ?_⟩
  rw [dist_eq_norm]
  linarith [hm k hk l hl]

/-- Partial sums of independent summands in a complete seminormed group that are Cauchy in
probability converge almost surely: for almost every `ω` the series `∑ X i ω` converges. -/
theorem ae_exists_tendsto_partialSum_of_tendsto_measure [CompleteSpace E]
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hC : ∀ ε, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      μ {ω | ε ≤ dist (partialSum X p.1 ω) (partialSum X p.2 ω)}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) :=
  (hind.ae_cauchySeq_partialSum_of_tendsto_measure hX hC).mono fun _ ↦ cauchySeq_tendsto_of_complete

/-- **Lévy's equivalence theorem, convergence in probability.** Let `X` be an independent family
of almost everywhere measurable random variables in a seminormed group, with partial sums
`S n = ∑ i < n, X i`. If `S n` converges in probability to `g`, then `S n → g` almost surely.
No measurability of `g` is assumed. -/
theorem ae_tendsto_partialSum_of_tendstoInMeasure (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {g : Ω → E}
    (h : TendstoInMeasure μ (partialSum X) atTop g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 (g ω)) := by
  have hC := hind.ae_cauchySeq_partialSum_of_tendsto_measure hX fun ε hε ↦ by
    simpa only [prod_atTop_atTop_eq] using h.tendsto_measure_dist_ge_prod hε
  obtain ⟨ns, hns, hlim⟩ := h.exists_seq_tendsto_ae
  filter_upwards [hC, hlim] with ω hωC hωlim
  exact tendsto_nhds_of_cauchySeq_of_subseq hωC hns.tendsto_atTop hωlim

end ProbabilityTheory.iIndepFun
