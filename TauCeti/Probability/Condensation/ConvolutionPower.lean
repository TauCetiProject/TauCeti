/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.SubexponentialMass
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Convolution powers of subexponential mass functions

Let `μ` be a probability measure on `ℕ` with a subexponential mass function. For every fixed `r`,
the mass at `k` of the sum of `r` independent letters of law `μ`, divided by `μ.real {k}`, tends to
`r`: a large value of the sum comes from a single large letter, and each of the `r` letters can be
the large one. For `r ≠ 0` it follows that the law of the sum is again subexponential. For `r = 0`
the law is the unit mass at `0`, which is not subexponential.

**Kesten's bound** controls all `r` at once: for every `ε > 0` there is a constant `C` such that,
for all large `k` and all `r` simultaneously, this mass is at most `C * (1 + ε) ^ r * μ.real {k}`.
It provides the domination that is needed to sum over a random number of letters.

Both rest on `TauCeti.Condensation.SubexponentialMass.tendsto_conv_div`, the asymptotics of the
convolution of two finite measures whose masses are comparable with those of `μ`.

## Main statements

* `TauCeti.Condensation.SubexponentialMass.tendsto_sumMass_div` and
  `TauCeti.Condensation.SubexponentialMass.iidSumLaw`: the masses of the sum of a fixed number of
  letters, for every number `r` of letters, and the subexponentiality of its law for `r ≠ 0`.
* `TauCeti.Condensation.SubexponentialMass.exists_eventually_forall_sumMass_le`: Kesten's bound.

## References

* S. Foss, D. Korshunov and S. Zachary, *An Introduction to Heavy-Tailed and Subexponential
  Distributions*, second edition, Springer (2013), Chapter 4: Corollary 4.10 and Theorem 4.11
  (pp. 81–82), here for the counting measure on `ℕ`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace TauCeti.Condensation

variable {μ ν : Measure ℕ}

namespace SubexponentialMass

/-- The masses of the convolution of `μ` with its restriction to the tail `j > H`. -/
private theorem tendsto_restrict_Ioi_conv_div [IsProbabilityMeasure μ] (h : SubexponentialMass μ)
    (H : ℕ) :
    Tendsto (fun k : ℕ ↦
      (μ.restrict (Set.Ioi H) ∗ μ).real {k} / μ.real {k}) atTop
      (𝓝 (1 + μ.real (Set.Ioi H))) := by
  have hratio : Tendsto (fun k : ℕ ↦
      (μ.restrict (Set.Ioi H)).real {k} / μ.real {k}) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (H + 1), h.eventually_pos] with k hk hpk
    rw [measureReal_restrict_apply (measurableSet_singleton k),
      Set.singleton_inter_of_mem (Set.mem_Ioi.2 hk)]
    exact (div_self hpk.ne').symm
  have hlim := tendsto_conv_div (μ := μ) (ν := μ.restrict (Set.Ioi H)) (ρ := μ)
    (a := 1) (b := 1) h hratio (h.tendsto_add_div 0)
  have huniv : (μ.restrict (Set.Ioi H)).real Set.univ = μ.real (Set.Ioi H) :=
    measureReal_restrict_apply_univ _
  simpa [huniv] using hlim

/-- For large `k`, the mass at `k - j` is at most twice the mass at `k`, for all `j ≤ H` at once. -/
private theorem eventually_forall_range_sub_le_two_mul (h : LongTailedMass μ) (H : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ j ∈ Finset.range (H + 1),
      μ.real {k - j} ≤ 2 * μ.real {k} := by
  have hratio : ∀ j : ℕ, ∀ᶠ k in atTop, μ.real {k - j} ≤ 2 * μ.real {k} := by
    intro j
    filter_upwards [h.eventually_pos,
      (h.tendsto_sub_div j).eventually_lt_const
        (by norm_num : (1 : ℝ) < 2)] with k hk hlt
    exact (div_le_iff₀ hk).1 hlt.le
  exact (eventually_all_finset (Finset.range (H + 1))).2 fun j _ ↦ hratio j

/-- In a finite range of `k` with positive masses `μ.real {k}`, the masses of `ν ∗ μ` are at most a
multiple of those of `μ` that does not depend on `ν`. -/
private theorem conv_le_mul_of_mem_Ico [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {H K₁ k : ℕ} (hpos : ∀ j, H < j → 0 < μ.real {j})
    (hk : k ∈ Finset.Ico (H + 1) K₁) :
    (ν ∗ μ).real {k} ≤
      (2 + ∑ i ∈ Finset.Ico (H + 1) K₁, 1 / μ.real {i}) * μ.real {k} := by
  have hle1 : (ν ∗ μ).real {k} ≤ 1 := measureReal_le_one
  have hkH : H < k := by have := (Finset.mem_Ico.1 hk).1; omega
  have hpk : 0 < μ.real {k} := hpos k hkH
  have hterm : 1 / μ.real {k} ≤ 2 + ∑ i ∈ Finset.Ico (H + 1) K₁, 1 / μ.real {i} := by
    have hsum := Finset.single_le_sum (f := fun i : ℕ ↦ 1 / μ.real {i})
      (fun i hi ↦ div_nonneg zero_le_one
        (le_of_lt (hpos i (by have := (Finset.mem_Ico.1 hi).1; omega))))
      hk
    linarith
  have hCk : 1 ≤ (2 + ∑ i ∈ Finset.Ico (H + 1) K₁, 1 / μ.real {i}) * μ.real {k} :=
    (div_le_iff₀ hpk).1 hterm
  exact hle1.trans hCk

/-- One step of the induction for Kesten's bound at a single large `k`: the terms `j ≤ H` of the
convolution contribute at most `2 * μ.real {k}`, the others at most `(1 + ε) * A * μ.real {k}`. -/
private theorem conv_le_of_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {H k : ℕ} {A ε : ℝ}
    (hpos : ∀ j, H < j → 0 < μ.real {j})
    (hA : ∀ j, H + 1 ≤ j → ν.real {j} ≤ A * μ.real {j}) (hA0 : 0 ≤ A)
    (hk : H + 1 ≤ k)
    (hshift : ∀ j ∈ Finset.range (H + 1), μ.real {k - j} ≤ 2 * μ.real {k})
    (hconv_lt : (μ.restrict (Set.Ioi H) ∗ μ).real {k} / μ.real {k} < 1 + ε) :
    (ν ∗ μ).real {k} ≤ ((1 + ε) * A + 2) * μ.real {k} := by
  have hsum_eq : (ν ∗ μ).real {k} =
      (∑ j ∈ Finset.range (H + 1), ν.real {j} * μ.real {k - j}) +
        ∑ j ∈ Finset.Ico (H + 1) (k + 1), ν.real {j} * μ.real {k - j} := by
    rw [Measure.conv_real_singleton_nat]
    exact (Finset.sum_range_add_sum_Ico (fun j ↦ ν.real {j} * μ.real {k - j})
      (by omega : H + 1 ≤ k + 1)).symm
  have hend : ∑ j ∈ Finset.range (H + 1), ν.real {j} * μ.real {k - j} ≤
      2 * μ.real {k} := by
    calc ∑ j ∈ Finset.range (H + 1), ν.real {j} * μ.real {k - j}
        ≤ ∑ j ∈ Finset.range (H + 1), ν.real {j} * (2 * μ.real {k}) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hshift j hj) measureReal_nonneg
      _ = (∑ j ∈ Finset.range (H + 1), ν.real {j}) * (2 * μ.real {k}) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * (2 * μ.real {k}) := by
          have hsum_le : ∑ j ∈ Finset.range (H + 1), ν.real {j} ≤ 1 := by
            rw [sum_measureReal_singleton]
            exact measureReal_le_one
          exact mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (by norm_num) measureReal_nonneg)
      _ = 2 * μ.real {k} := by norm_num
  have htail : ∑ j ∈ Finset.Ico (H + 1) (k + 1), ν.real {j} * μ.real {k - j} ≤
      A * (μ.restrict (Set.Ioi H) ∗ μ).real {k} := by
    rw [Finset.Ico_add_one_add_one_eq_Ioc]
    exact μ.sum_Ioc_mul_le_mul_restrict_conv_real_singleton_nat ν μ fun j hj _ ↦ hA j hj
  have htail_le : A * (μ.restrict (Set.Ioi H) ∗ μ).real {k} ≤
      A * ((1 + ε) * μ.real {k}) := by
    refine mul_le_mul_of_nonneg_left ?_ hA0
    have hpk : 0 < μ.real {k} := hpos k (by omega)
    exact ((div_lt_iff₀ hpk).1 hconv_lt).le
  calc (ν ∗ μ).real {k}
      = (∑ j ∈ Finset.range (H + 1), ν.real {j} * μ.real {k - j}) +
          ∑ j ∈ Finset.Ico (H + 1) (k + 1), ν.real {j} * μ.real {k - j} := hsum_eq
    _ ≤ 2 * μ.real {k} + A * ((μ.restrict (Set.Ioi H) ∗ μ).real {k}) :=
        add_le_add hend htail
    _ ≤ 2 * μ.real {k} + A * ((1 + ε) * μ.real {k}) := by linarith [htail_le]
    _ = ((1 + ε) * A + 2) * μ.real {k} := by ring

/-- **Sums of a fixed number of letters.** For a probability law `μ` on `ℕ` with a subexponential
mass function and every fixed `r`, the mass at `k` of the sum of `r` independent letters of law `μ`,
divided by `μ.real {k}`, tends to `r`. For `r = 0` this says that the ratio tends to `0`. -/
theorem tendsto_sumMass_div [IsProbabilityMeasure μ] (h : SubexponentialMass μ) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ sumMass μ r k / μ.real {k}) atTop (𝓝 (r : ℝ)) := by
  induction r with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [sumMass_zero, Nat.ne_of_gt hk]
  | succ r ih =>
    have hν : Tendsto (fun k : ℕ ↦ (TauCeti.iidSumLaw μ r).real {k} / μ.real {k})
        atTop (𝓝 (r : ℝ)) := by
      simpa only [sumMass_def] using ih
    have hlim := tendsto_conv_div (μ := μ) (ν := TauCeti.iidSumLaw μ r) (ρ := μ)
      (a := (r : ℝ)) (b := 1) h hν (h.tendsto_add_div 0)
    have hlim' : Tendsto (fun k : ℕ ↦
        (TauCeti.iidSumLaw μ r ∗ μ).real {k} / μ.real {k}) atTop (𝓝 ((r + 1 : ℕ) : ℝ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hlim
    simpa only [sumMass_def, Measure.iidSumLaw_succ] using hlim'

/-- For a probability law `μ` on `ℕ` with a subexponential mass function and `r ≠ 0`, the law of the
sum of `r` independent letters of law `μ` has a subexponential mass function. For `r = 0` this law
is the unit mass at `0`, whose mass function is not subexponential. -/
theorem iidSumLaw [IsProbabilityMeasure μ] (h : SubexponentialMass μ) {r : ℕ} (hr : r ≠ 0) :
    SubexponentialMass (TauCeti.iidSumLaw μ r) := by
  have hν : Tendsto (fun k : ℕ ↦ (TauCeti.iidSumLaw μ r).real {k} / μ.real {k})
      atTop (𝓝 (r : ℝ)) := by
    simpa only [sumMass_def] using tendsto_sumMass_div h r
  exact of_tendsto_div (ν := TauCeti.iidSumLaw μ r) (a := (r : ℝ)) h hν
    (Nat.cast_ne_zero.2 hr)

/-- The cutoffs for Kesten's bound: `H` is such that the masses of `μ` beyond `H` are positive and
have sum less than `ε`, and `N₁` is such that, for all `k ≥ N₁`, the mass at `k` of the convolution
of the restriction of `μ` to `j > H` with `μ` is less than `1 + ε` times `μ.real {k}`, and
`μ.real {k - j}` is at most `2 * μ.real {k}` for every `j ≤ H`. -/
private theorem exists_cutoff_conv_le [IsProbabilityMeasure μ] (h : SubexponentialMass μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H N₁ : ℕ, (∀ j, H < j → 0 < μ.real {j}) ∧
      ∀ k, N₁ ≤ k →
        (μ.restrict (Set.Ioi H) ∗ μ).real {k} / μ.real {k} < 1 + ε ∧
          ∀ j ∈ Finset.range (H + 1), μ.real {k - j} ≤ 2 * μ.real {k} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h.eventually_pos
  obtain ⟨H, hHN, hHε⟩ := ((eventually_ge_atTop N).and
    (μ.tendsto_measureReal_Ioi_atTop.eventually_lt_const hε)).exists
  have hHpos : ∀ j, H < j → 0 < μ.real {j} := fun j hj ↦ hN j (by omega)
  have hev : ∀ᶠ k in atTop,
      (μ.restrict (Set.Ioi H) ∗ μ).real {k} / μ.real {k} < 1 + ε ∧
        ∀ j ∈ Finset.range (H + 1), μ.real {k - j} ≤ 2 * μ.real {k} :=
    ((tendsto_restrict_Ioi_conv_div h H).eventually_lt_const
      (by linarith : 1 + μ.real (Set.Ioi H) < 1 + ε)).and
      (eventually_forall_range_sub_le_two_mul h.toLongTailedMass H)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  exact ⟨H, N₁, hHpos, hN₁⟩

/-- One step of the induction for Kesten's bound. The cutoff `K` and the constant `C` depend on `μ`
and `ε` only: if the masses of a probability law `ν` are at most `A` times those of `μ` from `K` on,
then the masses of `ν ∗ μ` are at most `(1 + ε) * A + C` times those of `μ` from `K` on. -/
private theorem exists_forall_conv_le [IsProbabilityMeasure μ] (h : SubexponentialMass μ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν] (A : ℝ),
      (∀ k, K ≤ k → ν.real {k} ≤ A * μ.real {k}) →
        ∀ k, K ≤ k → (ν ∗ μ).real {k} ≤ ((1 + ε) * A + C) * μ.real {k} := by
  obtain ⟨H, N₁, hHpos, hN₁⟩ := exists_cutoff_conv_le h hε
  set C : ℝ := 2 + ∑ i ∈ Finset.Ico (H + 1) N₁, 1 / μ.real {i} with hCdef
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico (H + 1) N₁, 1 / μ.real {i} :=
    Finset.sum_nonneg fun i hi ↦ div_nonneg zero_le_one
      (le_of_lt (hHpos i (by have := (Finset.mem_Ico.1 hi).1; omega)))
  have hCpos : 0 < C := by rw [hCdef]; linarith
  have hCge2 : 2 ≤ C := by linarith [hCdef, hsum_nonneg]
  refine ⟨H + 1, by omega, C, hCpos, ?_⟩
  intro ν hν A hA k hk
  have hKpos : 0 < μ.real {H + 1} := hHpos (H + 1) (by omega)
  have hA0 : 0 ≤ A :=
    nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hA (H + 1) le_rfl)) hKpos
  by_cases hkN₁ : k < N₁
  · have hleSmall : (ν ∗ μ).real {k} ≤ C * μ.real {k} := by
      rw [hCdef]
      exact conv_le_mul_of_mem_Ico hHpos (Finset.mem_Ico.2 ⟨hk, hkN₁⟩)
    calc (ν ∗ μ).real {k} ≤ C * μ.real {k} := hleSmall
      _ ≤ ((1 + ε) * A + C) * μ.real {k} :=
        mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + ε) hA0]) measureReal_nonneg
  · obtain ⟨hconv_lt, hshift⟩ := hN₁ k (le_of_not_gt hkN₁)
    calc (ν ∗ μ).real {k} ≤ ((1 + ε) * A + 2) * μ.real {k} :=
          conv_le_of_bound hHpos hA hA0 hk hshift hconv_lt
      _ ≤ ((1 + ε) * A + C) * μ.real {k} := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        linarith [hCge2]

/-- Kesten's bound by induction on `r`, from the bound `hstep` for one convolution with `μ`. -/
private theorem sumMass_le_of_bound [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : ε ≠ 0) {K : ℕ} {C₀ : ℝ}
    (hstep : ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν] (A : ℝ),
      (∀ k, K ≤ k → ν.real {k} ≤ A * μ.real {k}) →
        ∀ k, K ≤ k → (ν ∗ μ).real {k} ≤ ((1 + ε) * A + C₀) * μ.real {k})
    (hKpos : 0 < K) (r k : ℕ) (hk : K ≤ k) :
    sumMass μ r k ≤ (C₀ / ε) * ((1 + ε) ^ r - 1) * μ.real {k} := by
  induction r generalizing k with
  | zero =>
    rw [sumMass_zero, ite_eq_right (by omega : k ≠ 0)]
    simp
  | succ r ih =>
    have hA : ∀ j, K ≤ j → (TauCeti.iidSumLaw μ r).real {j} ≤
        ((C₀ / ε) * ((1 + ε) ^ r - 1)) * μ.real {j} := by
      intro j hj
      simpa only [sumMass_def] using ih j hj
    have hstepk := hstep (TauCeti.iidSumLaw μ r)
      ((C₀ / ε) * ((1 + ε) ^ r - 1)) hA k hk
    rw [sumMass_def, Measure.iidSumLaw_succ]
    have hcoef : (1 + ε) * ((C₀ / ε) * ((1 + ε) ^ r - 1)) + C₀ =
        (C₀ / ε) * ((1 + ε) ^ (r + 1) - 1) := by
      rw [pow_succ]
      field_simp
      ring
    rwa [hcoef] at hstepk

/-- **Kesten's bound.** For a probability law `μ` on `ℕ` with a subexponential mass function and
every `ε > 0` there is a constant `C > 0` such that, for all large `k` and all `r` simultaneously,
the mass at `k` of the sum of `r` independent letters of law `μ` is at most
`C * (1 + ε) ^ r * μ.real {k}`. The range of `k` does not depend on `r`. -/
theorem exists_eventually_forall_sumMass_le [IsProbabilityMeasure μ] (h : SubexponentialMass μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ r : ℕ,
      sumMass μ r k ≤ C * (1 + ε) ^ r * μ.real {k} := by
  obtain ⟨K, hKpos, C₀, hCpos, hstep⟩ := exists_forall_conv_le h hε
  refine ⟨C₀ / ε, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K] with k hk
  intro r
  calc sumMass μ r k
      ≤ (C₀ / ε) * ((1 + ε) ^ r - 1) * μ.real {k} :=
        sumMass_le_of_bound hε.ne' hstep hKpos r k hk
    _ ≤ (C₀ / ε) * (1 + ε) ^ r * μ.real {k} := by
        have hcoefle : (C₀ / ε) * ((1 + ε) ^ r - 1) ≤ (C₀ / ε) * (1 + ε) ^ r :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right hcoefle measureReal_nonneg

end SubexponentialMass

end TauCeti.Condensation
