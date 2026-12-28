/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.SubexponentialMass
import TauCeti.Analysis.SpecificLimits.ConsecutiveRatio
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Convolution powers of subexponential mass functions

Let `μ` be a probability measure on `ℕ` with a subexponential mass function, and let `ν` and `ρ` be
finite measures on `ℕ` whose masses, divided by those of `μ`, tend to `a` and `b`. Then the mass of
`ν ∗ ρ` at `k`, divided by `μ.real {k}`, tends to `a * ρ(ℕ) + ν(ℕ) * b`. The two terms come from the
pairs of summands in which the first, respectively the second, is close to `k` and the other one is
of order one. The constants `a` and `b` can be zero, so that `ν` and `ρ` can also be laws with much
smaller masses or with finite support.

Two facts about the sum of `r` independent letters of law `μ` follow. For fixed `r` its mass at `k`,
divided by `μ.real {k}`, tends to `r`: a large value of the sum comes from a single large letter,
and each of the `r` letters can be the large one. **Kesten's bound** controls all `r` at once: for
every `ε > 0` there is a constant `C` such that, for all large `k` and all `r` simultaneously, this
mass is at most `C * (1 + ε) ^ r * μ.real {k}`. It provides the domination that is
needed to sum over a random number of letters.

## Main statements

* `TauCeti.Condensation.SubexponentialMass.tendsto_conv_div`: the masses of the convolution of two
  finite measures whose masses are comparable with those of a subexponential law.
* `TauCeti.Condensation.LongTailedMass.of_tendsto_div` and
  `TauCeti.Condensation.SubexponentialMass.of_tendsto_div`: long-tailedness, and subexponentiality
  among probability laws, are preserved when the masses are asymptotically multiplied by a nonzero
  constant.
* `TauCeti.Condensation.SubexponentialMass.tendsto_sumMass_div` and
  `TauCeti.Condensation.SubexponentialMass.iidSumLaw`: the masses of the sum of a fixed number of
  letters, and the subexponentiality of its law.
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

variable {μ ν ρ : Measure ℕ} {a b : ℝ}

/-- If the masses of `μ` are long-tailed and `ν.real {k} / μ.real {k}` tends to a nonzero constant,
then the masses of `ν` are long-tailed. -/
theorem LongTailedMass.of_tendsto_div (h : LongTailedMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a)) (ha : a ≠ 0) :
    LongTailedMass ν :=
  ⟨Filter.Tendsto.apply_succ_div_apply_of_tendsto_div (u := fun k : ℕ ↦ μ.real {k})
    (v := fun k : ℕ ↦ ν.real {k}) h.tendsto_succ_div hν ha⟩

namespace SubexponentialMass

/-- **Convolution of masses comparable with a subexponential law.** Let `μ` be a probability law on
`ℕ` with a subexponential mass function. If `ν` and `ρ` are finite measures such that
`ν.real {k} / μ.real {k}` tends to `a` and `ρ.real {k} / μ.real {k}` tends to `b`, then
`(ν ∗ ρ).real {k} / μ.real {k}` tends to `a * ρ.real Set.univ + ν.real Set.univ * b`. The constants
`a` and `b` can be zero. -/
theorem tendsto_conv_div [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : SubexponentialMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a))
    (hρ : Tendsto (fun k : ℕ ↦ ρ.real {k} / μ.real {k}) atTop (𝓝 b)) :
    Tendsto (fun k : ℕ ↦ (ν ∗ ρ).real {k} / μ.real {k}) atTop
      (𝓝 (a * ρ.real Set.univ + ν.real Set.univ * b)) := by
  have hne : ∀ᶠ k : ℕ in atTop, μ.real {k} ≠ 0 := h.eventually_pos.mono fun _ hk ↦ hk.ne'
  obtain ⟨A, hA0, hA⟩ := (Asymptotics.isBigO_of_div_tendsto_nhds
    (hne.mono fun _ hk h0 ↦ absurd h0 hk) a hν).exists_pos
  obtain ⟨B, hB⟩ := (Asymptotics.isBigO_of_div_tendsto_nhds
    (hne.mono fun _ hk h0 ↦ absurd h0 hk) b hρ).bound
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hA.bound.and hB)
  simp only [Real.norm_of_nonneg measureReal_nonneg] at hJ
  refine h.tendsto_conv_div_of_forall_isLittleO hν hρ fun κ hκ _ ↦
    (Asymptotics.IsBigO.of_bound (A * B) ?_).trans_isLittleO (h.isLittleO_sum_Ioo hκ)
  filter_upwards [hκ.eventually_ge_atTop J] with k hkJ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Ioo] at hj
  have hνj := (hJ j (by omega)).1
  have hρj := (hJ (k - j) (by omega)).2
  calc ν.real {j} * ρ.real {k - j}
      ≤ (A * μ.real {j}) * (B * μ.real {k - j}) := by gcongr
    _ = A * B * (μ.real {j} * μ.real {k - j}) := by ring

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
  have hCk : 1 ≤ (2 + ∑ i ∈ Finset.Ico (H + 1) K₁, 1 / μ.real {i}) * μ.real {k} := by
    have h := mul_le_mul_of_nonneg_right hterm hpk.le
    rwa [div_mul_cancel₀ _ hpk.ne'] at h
  exact hle1.trans hCk

/-- The part `H < j ≤ k` of the convolution of `ν` and `μ`, if the masses of `ν` beyond `H` are at
most `A` times those of `μ`. -/
private theorem sum_Ico_conv_le [SigmaFinite μ] {H k : ℕ} {A : ℝ} (hk : H + 1 ≤ k + 1)
    (hA : ∀ j, H + 1 ≤ j → ν.real {j} ≤ A * μ.real {j}) :
    ∑ j ∈ Finset.Ico (H + 1) (k + 1), ν.real {j} * μ.real {k - j} ≤
      A * ((μ.restrict (Set.Ioi H) ∗ μ).real {k}) := by
  have hterm : ∀ j ∈ Finset.Ico (H + 1) (k + 1),
      ν.real {j} * μ.real {k - j} ≤
        (A * (μ.restrict (Set.Ioi H)).real {j}) * μ.real {k - j} := by
    intro j hj
    have hjH : H + 1 ≤ j := (Finset.mem_Ico.1 hj).1
    have hμ'j : (μ.restrict (Set.Ioi H)).real {j} = μ.real {j} := by
      rw [measureReal_restrict_apply (measurableSet_singleton j),
        Set.singleton_inter_of_mem (Set.mem_Ioi.2 hjH)]
    rw [hμ'j]
    exact mul_le_mul_of_nonneg_right (hA j hjH) measureReal_nonneg
  calc ∑ j ∈ Finset.Ico (H + 1) (k + 1), ν.real {j} * μ.real {k - j}
      ≤ ∑ j ∈ Finset.Ico (H + 1) (k + 1),
          (A * (μ.restrict (Set.Ioi H)).real {j}) * μ.real {k - j} :=
        Finset.sum_le_sum hterm
    _ = A * ∑ j ∈ Finset.Ico (H + 1) (k + 1),
          (μ.restrict (Set.Ioi H)).real {j} * μ.real {k - j} := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = A * ((μ.restrict (Set.Ioi H) ∗ μ).real {k}) := by
        congr 1
        have hzero : ∑ j ∈ Finset.range (H + 1),
            (μ.restrict (Set.Ioi H)).real {j} * μ.real {k - j} = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj' : j ∉ Set.Ioi H := by have := Finset.mem_range.1 hj; simp; omega
            rw [measureReal_restrict_apply (measurableSet_singleton j),
              Set.singleton_inter_of_notMem hj', measureReal_empty, zero_mul]
        rw [Measure.conv_real_singleton_nat, ← Finset.sum_range_add_sum_Ico
          (fun j ↦ (μ.restrict (Set.Ioi H)).real {j} * μ.real {k - j}) hk,
          hzero, zero_add]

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
  have htail := sum_Ico_conv_le (ν := ν) (A := A) (by omega : H + 1 ≤ k + 1) hA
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

/-- If `μ` and `ν` are probability laws on `ℕ`, the mass function of `μ` is subexponential and
`ν.real {k} / μ.real {k}` tends to a nonzero constant, then the mass function of `ν` is
subexponential. -/
theorem of_tendsto_div [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : SubexponentialMass μ)
    (hν : Tendsto (fun k : ℕ ↦ ν.real {k} / μ.real {k}) atTop (𝓝 a)) (ha : a ≠ 0) :
    SubexponentialMass ν := by
  have hconv : TauCeti.iidSumLaw ν 2 = ν ∗ ν := by
    simpa using iidSumLaw_succ ν 1
  have htwo : Tendsto (fun k : ℕ ↦ sumMass ν 2 k / μ.real {k}) atTop (𝓝 (2 * a)) := by
    have hlim := tendsto_conv_div (μ := μ) (ν := ν) (ρ := ν) (a := a) (b := a) h hν hν
    simpa [sumMass_def, hconv, probReal_univ, two_mul] using hlim
  refine ⟨LongTailedMass.of_tendsto_div h.toLongTailedMass hν ha, ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ (sumMass ν 2 k / μ.real {k}) /
      (ν.real {k} / μ.real {k})) atTop (𝓝 2) := by
    have hdiv := htwo.div hν ha
    have hcancel : (2 * a) / a = 2 := by field_simp
    rw [hcancel] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [h.eventually_pos] with k hk
  exact div_div_div_cancel_right₀ hk.ne' _ _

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
    simpa only [sumMass_def, iidSumLaw_succ] using hlim'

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
have a small sum, and `N₁` is such that the limits for this `H` are attained up to `ε`. -/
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
  have hA0 : 0 ≤ A := by
    by_contra hneg
    have hneg' : A < 0 := lt_of_not_ge hneg
    have hle := hA (H + 1) le_rfl
    linarith [mul_neg_of_neg_of_pos hneg' hKpos,
      measureReal_nonneg (μ := ν) (s := {H + 1})]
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
    {ε : ℝ} (hε : 0 < ε) {K : ℕ} {C₀ : ℝ} (hCpos : 0 < C₀)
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
    rw [sumMass_def, iidSumLaw_succ]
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
        sumMass_le_of_bound hε hCpos hstep hKpos r k hk
    _ ≤ (C₀ / ε) * (1 + ε) ^ r * μ.real {k} := by
        have hcoefle : (C₀ / ε) * ((1 + ε) ^ r - 1) ≤ (C₀ / ε) * (1 + ε) ^ r :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_right hcoefle measureReal_nonneg

end SubexponentialMass

end TauCeti.Condensation
