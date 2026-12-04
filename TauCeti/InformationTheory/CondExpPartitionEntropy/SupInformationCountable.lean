/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.SupInformation
public import TauCeti.InformationTheory.PartitionEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.Martingale.MaximalInequality.Indicator

/-!
# Chung's maximal inequality for countable labels

Let `a : X → ι` be a label with countably many values and measurable atoms on a probability
space, and let `ℱ` be a filtration. On the atom `a ⁻¹' {i}`, the conditional information given
`ℱ n` exceeds `λ` only where the conditional probability of that atom drops below `exp (-λ)`, and
by the maximal inequality for conditional probabilities
(`TauCeti.measure_inter_setOf_exists_condExp_indicator_lt_le`) this happens at some time on a
subset of the atom of measure at most `min (μ (a ⁻¹' {i})) (exp (-λ))`. Summing these tails over
`λ ∈ ℕ` bounds the lower integral of the supremum of the conditional informations over the atom by
`-p log p + C p`, where `p = μ (a ⁻¹' {i})` and `C = 1 + (1 - exp (-1))⁻¹`
(`TauCeti.tsum_min_exp_neg_pow_le`). Summing over the atoms gives Chung's bound

`∫⁻ x, ⨆ n, I(a | ℱ n)(x) ∂μ ≤ H_μ(a) + C`

(`TauCeti.lintegral_iSup_condInformation_le_countablePartitionEntropy`). For a label of finite
entropy the supremum is therefore integrable, the domination needed by the martingale proof of
the Shannon–McMillan–Breiman theorem for countable labels. For finite labels the uniform bound of
`TauCeti.lintegral_iSup_condInformation_le` needs no entropy hypothesis.

## Main results

* `TauCeti.lintegral_iSup_condInformation_le_countablePartitionEntropy`: Chung's maximal
  inequality.
* `TauCeti.lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top`,
  `TauCeti.integrable_toReal_iSup_condInformation_of_countablePartitionEntropy_ne_top`,
  `TauCeti.ae_norm_toReal_condInformation_le_iSup_of_countablePartitionEntropy_ne_top`: for a
  label of finite entropy the supremum is integrable and dominates every conditional information.

## References

* K. L. Chung, *A note on the ergodic theorem of information theory*, Ann. Math. Statist. 32
  (1961), 612–614, the maximal lemma.
-/

public section

open MeasureTheory Set Real Filter Function
open scoped ENNReal

namespace TauCeti

/-- `exp (-m)` as a power of `exp (-1)`, in `ℝ≥0∞`. -/
private theorem ofReal_exp_neg_natCast (m : ℕ) :
    ENNReal.ofReal (exp (-(m : ℝ))) = ENNReal.ofReal (exp (-1)) ^ m := by
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul, mul_neg_one]

/-- **Summing truncated exponential tails.** For `p ≤ 1`,
`∑ m, min p (exp (-1) ^ m) ≤ -p log p + p * (1 + (1 - exp (-1))⁻¹)`: the first `⌊-log p⌋ + 1`
terms are at most `p`, and the later ones are at most `p` times a geometric series. -/
theorem tsum_min_exp_neg_pow_le {p : ℝ≥0∞} (hp : p ≤ 1) :
    ∑' m : ℕ, min p (ENNReal.ofReal (exp (-1)) ^ m) ≤
      ENNReal.ofReal (negMulLog p.toReal) + p * (1 + (1 - ENNReal.ofReal (exp (-1)))⁻¹) := by
  set q := ENNReal.ofReal (exp (-1))
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  set r := p.toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hp0 hpt
  have hr1 : r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  set L := -log r
  have hL0 : 0 ≤ L := neg_nonneg.2 (log_nonpos hr0.le hr1)
  set M := ⌊L⌋₊ + 1
  -- the tail terms are at most `p` times a geometric series
  have hqM : q ^ M ≤ p := by
    rw [← ofReal_exp_neg_natCast, ← ENNReal.ofReal_toReal hpt]
    refine ENNReal.ofReal_le_ofReal ?_
    calc exp (-(M : ℝ)) ≤ exp (-L) := by
          refine exp_le_exp.2 (neg_le_neg ?_)
          push_cast [M]
          exact (Nat.lt_floor_add_one L).le
      _ = r := by rw [neg_neg, exp_log hr0]
  have htail : ∑' m : ℕ, min p (q ^ (m + M)) ≤ (1 - q)⁻¹ * p := by
    rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun m ↦ (min_le_right _ _).trans ?_
    rw [pow_add]
    gcongr
  have hhead : ∑ m ∈ Finset.range M, min p (q ^ m) ≤ M * p := by
    refine (Finset.sum_le_sum fun m _ ↦ min_le_left _ _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfloor : (⌊L⌋₊ : ℝ≥0∞) * p ≤ ENNReal.ofReal (negMulLog r) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hpt, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (⌊L⌋₊ : ℝ) * r ≤ L * r := mul_le_mul_of_nonneg_right (Nat.floor_le hL0) hr0.le
      _ = negMulLog r := by simp only [L, negMulLog]; ring
  rw [((CompleteLattice.summable (f := fun m : ℕ ↦ min p (q ^ (m + M)))).hasSum.sum_range_add
    ).tsum_eq]
  calc ∑ m ∈ Finset.range M, min p (q ^ m) + ∑' m : ℕ, min p (q ^ (m + M))
      ≤ M * p + (1 - q)⁻¹ * p := add_le_add hhead htail
    _ = (⌊L⌋₊ : ℝ≥0∞) * p + p * (1 + (1 - q)⁻¹) := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        ring
    _ ≤ ENNReal.ofReal (negMulLog r) + p * (1 + (1 - q)⁻¹) := by gcongr

variable {X ι : Type*} {mX : MeasurableSpace X} {μ : Measure X}

/-- **Chung's maximal inequality.** For a label `a` with countably many values and measurable
atoms on a probability space and a filtration `ℱ`, the supremum over `n` of the conditional
information given `ℱ n` has lower integral at most `H_μ(a) + 1 + (1 - exp (-1))⁻¹`. No
measurability of the supremum is claimed or needed. -/
theorem lintegral_iSup_condInformation_le_countablePartitionEntropy [IsProbabilityMeasure μ]
    [Countable ι] {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) (ℱ : Filtration ℕ mX) :
    ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ ≤
      countablePartitionEntropy μ a + (1 + (1 - ENNReal.ofReal (exp (-1)))⁻¹) := by
  set q := ENNReal.ofReal (exp (-1))
  set F : X → ℝ≥0∞ := fun x ↦ ⨆ n, condInformation μ (ℱ n) a x
  have hU : (⋃ i, a ⁻¹' {i}) = univ := by
    ext x
    simp
  have hd : Pairwise (Disjoint on fun i ↦ a ⁻¹' {i}) := fun i j hij ↦
    Set.disjoint_left.2 fun x hx hy ↦ hij (hx.symm.trans hy)
  -- on each atom, the tails are bounded by the atom mass and by the maximal inequality
  have hatom (i : ι) : ∫⁻ x in a ⁻¹' {i}, F x ∂μ ≤
      ENNReal.ofReal (negMulLog (μ.real (a ⁻¹' {i}))) + μ (a ⁻¹' {i}) * (1 + (1 - q)⁻¹) := by
    refine (lintegral_le_tsum_measure_natCast_lt _ F).trans ?_
    have hm (m : ℕ) : μ.restrict (a ⁻¹' {i}) {x | (m : ℝ≥0∞) < F x} ≤
        min (μ (a ⁻¹' {i})) (q ^ m) := by
      rw [Measure.restrict_apply' (ha i)]
      refine le_min (measure_mono inter_subset_right) ?_
      calc μ ({x | (m : ℝ≥0∞) < F x} ∩ a ⁻¹' {i})
          ≤ μ (a ⁻¹' {i} ∩
              {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < exp (-(m : ℝ))}) := by
            refine measure_mono fun x ⟨hx, hxi⟩ ↦ ⟨hxi, ?_⟩
            obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show (m : ℝ≥0∞) < F x from hx)
            refine ⟨n, ?_⟩
            have h := condAtomProb_lt_exp_neg_of_lt_condInformation (μ := μ) (Nat.cast_nonneg m)
              (by rwa [ENNReal.ofReal_natCast])
            rwa [condAtomProb_def, show a x = i from hxi] at h
        _ ≤ ENNReal.ofReal (exp (-(m : ℝ))) *
              μ {x | ∃ n, (μ[(a ⁻¹' {i}).indicator 1 | ℱ n]) x < exp (-(m : ℝ))} :=
            measure_inter_setOf_exists_condExp_indicator_lt_le (ha i) ℱ _
        _ ≤ ENNReal.ofReal (exp (-(m : ℝ))) * 1 := by gcongr; exact prob_le_one
        _ = q ^ m := by rw [mul_one, ofReal_exp_neg_natCast]
    exact (tsum_le_tsum hm).trans (tsum_min_exp_neg_pow_le prob_le_one)
  calc ∫⁻ x, F x ∂μ = ∫⁻ x in ⋃ i, a ⁻¹' {i}, F x ∂μ := by rw [hU, Measure.restrict_univ]
    _ = ∑' i, ∫⁻ x in a ⁻¹' {i}, F x ∂μ := lintegral_iUnion ha hd F
    _ ≤ ∑' i, (ENNReal.ofReal (negMulLog (μ.real (a ⁻¹' {i}))) +
          μ (a ⁻¹' {i}) * (1 + (1 - q)⁻¹)) := tsum_le_tsum hatom
    _ = countablePartitionEntropy μ a + (1 + (1 - q)⁻¹) := by
        rw [tsum_add, ENNReal.tsum_mul_right, ← measure_iUnion hd ha, hU, measure_univ,
          one_mul, countablePartitionEntropy_def]

/-- For a label of finite entropy with countably many values and measurable atoms on a
probability space, the supremum of the conditional informations along a filtration has finite
lower integral. -/
theorem lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top
    [IsProbabilityMeasure μ] [Countable ι] {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hH : countablePartitionEntropy μ a ≠ ∞) (ℱ : Filtration ℕ mX) :
    ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ < ∞ := by
  refine (lintegral_iSup_condInformation_le_countablePartitionEntropy ha ℱ).trans_lt ?_
  have h₁ : ENNReal.ofReal (exp (-1)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le).2
      (exp_lt_one_iff.2 (by norm_num))
  exact ENNReal.add_lt_top.2 ⟨hH.lt_top, ENNReal.add_lt_top.2
    ⟨ENNReal.one_lt_top, ENNReal.inv_lt_top.2 (tsub_pos_of_lt h₁)⟩⟩

/-- For a label of finite entropy with countably many values and measurable atoms on a
probability space, the real-valued supremum of the conditional informations along a filtration
is integrable. -/
theorem integrable_toReal_iSup_condInformation_of_countablePartitionEntropy_ne_top
    [IsProbabilityMeasure μ] [Countable ι] {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hH : countablePartitionEntropy μ a ≠ ∞) (ℱ : Filtration ℕ mX) :
    Integrable (fun x ↦ (⨆ n, condInformation μ (ℱ n) a x).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top
    (Measurable.iSup fun n ↦ measurable_condInformation (ℱ.le n) ha).aemeasurable
    (lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top ha hH ℱ).ne

/-- For a label of finite entropy with countably many values and measurable atoms on a
probability space, almost everywhere the real-valued conditional information given each `ℱ n` is
bounded by the real-valued supremum of the conditional informations along `ℱ`. -/
theorem ae_norm_toReal_condInformation_le_iSup_of_countablePartitionEntropy_ne_top
    [IsProbabilityMeasure μ] [Countable ι] {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hH : countablePartitionEntropy μ a ≠ ∞) (ℱ : Filtration ℕ mX) :
    ∀ᵐ x ∂μ, ∀ n, ‖(condInformation μ (ℱ n) a x).toReal‖ ≤
      (⨆ n, condInformation μ (ℱ n) a x).toReal := by
  have hfin : ∀ᵐ x ∂μ, ⨆ n, condInformation μ (ℱ n) a x < ∞ :=
    ae_lt_top (Measurable.iSup fun n ↦ measurable_condInformation (ℱ.le n) ha)
      (lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top ha hH ℱ).ne
  filter_upwards [hfin] with x hx n
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hx.ne (le_iSup (fun n ↦ condInformation μ (ℱ n) a x) n)

end TauCeti
