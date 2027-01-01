/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.Probability.Process.PathLaw.BlockProbability
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Integral.Indicator
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Typical sets for a memoryless source

Consider an almost everywhere measurable label on a probability space with values in a
finite alphabet with measurable singletons. Write `H` for its entropy. A word of length `n`
is typical if its probability under independent sampling lies between
`exp (-(n * (H + ε)))` and `exp (-(n * (H - ε)))`.
These words capture asymptotically all the probability of an independent, identically
distributed source when `ε > 0`. Their number controls the size of a codebook that can
represent long blocks with small probability of error.

## Main results

* `TauCeti.card_typicalSet_le` bounds the number of typical words by `exp (n * (H + ε))`
  for every real `ε` and every length, including zero. More generally,
  `AEMeasurable.card_typicalSet_le` gives the same bound for any measure of mass at most one.
* `TauCeti.tendsto_measureReal_typicalSet` is the asymptotic equipartition property for
  positive `ε`. Pairwise independence of the identically distributed letters suffices.
* `TauCeti.eventually_card_typicalSet_ge` gives the eventual lower bound
  `(1 - δ) * exp (n * (H - ε))` for positive `ε` and any fixed real `δ`.
* `ProbabilityTheory.IdentDistrib.typicalSet_eq` shows that identically distributed labels
  have the same typical words.

## References

Claude E. Shannon introduced the asymptotic equipartition property in
*A Mathematical Theory of Communication* (1948). We follow the finite memoryless case in
Robert G. Gallager, *Principles of Digital Communication I*, MIT 6.450, Fall 2006,
Chapter 2, Coding for discrete sources, definition (2.25), p. 39, estimates (2.26),
and Theorem 2.7.1, p. 40.

We use natural logarithms to agree with `TauCeti.labelEntropy` and include both endpoints
of the probability interval. The product definition excludes words containing impossible
letters even though `Real.log 0 = 0`.

The map `TauCeti.blockLabel` reads the first `n` letters of a process.
For independent letters with a common law,
`ProbabilityTheory.iIndepFun.measureReal_preimage_blockLabel` expresses the probability
of a set of blocks as a sum of product weights.

Both counting estimates depend only on the one-letter law, so they assume no process.
The upper count holds at every length and the lower count holds eventually.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {X₀ : Ω → ι} {ε : ℝ} {n : ℕ} [Fintype ι]

/-- Words whose product weight lies in the closed exponential window around the
one-letter entropy. The empty word is typical for every tolerance. -/
noncomputable def typicalSet (μ : Measure Ω) (X₀ : Ω → ι) (ε : ℝ) (n : ℕ) :
    Finset (Fin n → ι) :=
  {x | exp (-(n * (labelEntropy μ X₀ + ε))) ≤ μ.blockProbability X₀ x ∧
    μ.blockProbability X₀ x ≤ exp (-(n * (labelEntropy μ X₀ - ε)))}

/-- Membership in the typical set is a two-sided bound on the product weight. -/
@[simp]
theorem mem_typicalSet_iff {x : Fin n → ι} :
    x ∈ typicalSet μ X₀ ε n ↔
      exp (-(n * (labelEntropy μ X₀ + ε))) ≤ μ.blockProbability X₀ x ∧
      μ.blockProbability X₀ x ≤ exp (-(n * (labelEntropy μ X₀ - ε))) :=
  mem_filter_univ x

/-- At length zero the typical set consists of the unique empty word, even for
negative tolerances. -/
@[simp]
theorem _root_.MeasureTheory.Measure.typicalSet_zero (μ : Measure Ω) (X₀ : Ω → ι) (ε : ℝ) :
    typicalSet μ X₀ ε 0 = univ := by
  apply Finset.eq_univ_of_forall
  intro x
  simp

-- `simp` turns `univ` over the one-word type into `{default}`, so `typicalSet_zero` and `mem_univ`
-- alone leave it with `x = default`. Hence this rule, applied before the set is rewritten.
/-- The empty word is typical at every tolerance. -/
@[simp↓]
theorem mem_typicalSet_zero (x : Fin 0 → ι) : x ∈ typicalSet μ X₀ ε 0 := by
  rw [μ.typicalSet_zero]
  exact mem_univ _

/-- Increasing the tolerance enlarges the typical set. -/
theorem _root_.MeasureTheory.Measure.typicalSet_monotone (μ : Measure Ω) (X₀ : Ω → ι) (n : ℕ) :
    Monotone fun ε ↦ typicalSet μ X₀ ε n := by
  intro ε η h x hx
  obtain ⟨hl, hu⟩ := mem_typicalSet_iff.mp hx
  refine mem_typicalSet_iff.mpr ⟨le_trans ?_ hl, le_trans hu ?_⟩ <;> gcongr

/-- The total product mass of a collection of typical words, times the reciprocal of the largest
allowed word mass, is a lower bound for their number. -/
theorem _root_.MeasureTheory.Measure.sum_blockProbability_mul_exp_le_card_of_subset_typicalSet
    (μ : Measure Ω) (X₀ : Ω → ι) (ε : ℝ) (n : ℕ) {S : Finset (Fin n → ι)}
    (hS : S ⊆ typicalSet μ X₀ ε n) :
    (∑ x ∈ S, μ.blockProbability X₀ x) * exp (n * (labelEntropy μ X₀ - ε)) ≤ #S := by
  have h := sum_le_card_nsmul S (μ.blockProbability X₀) _
    fun _ hx ↦ (mem_typicalSet_iff.mp (hS hx)).2
  rwa [nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at h

/-- At positive lengths, typicality means that the word has positive weight and its
information per letter differs from entropy by at most the tolerance. The positivity
clause is essential for alphabets with unused letters. -/
theorem mem_typicalSet_iff_pos_and_abs_le (hn : 0 < n) {x : Fin n → ι} :
    x ∈ typicalSet μ X₀ ε n ↔ 0 < μ.blockProbability X₀ x ∧
      |-log (μ.blockProbability X₀ x) / n - labelEntropy μ X₀| ≤ ε := by
  rw [mem_typicalSet_iff]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases (μ.blockProbability_nonneg X₀ x).eq_or_lt with hp | hp
  · simp [← hp, (exp_pos _).not_ge]
  rw [← le_log_iff_exp_le hp, ← log_le_iff_le_exp hp, and_iff_right hp]
  simp only [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hn', div_le_iff₀ hn']
  grind

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Identically distributed labels on a finite alphabet with measurable singletons have the
same typical words at every tolerance and length, even when they live on different measure
spaces. -/
theorem _root_.ProbabilityTheory.IdentDistrib.typicalSet_eq {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {Y₀ : Ω' → ι} (h : IdentDistrib X₀ Y₀ μ ν) (ε : ℝ) (n : ℕ) :
    typicalSet μ X₀ ε n = typicalSet ν Y₀ ε n := by
  ext x
  simp only [mem_typicalSet_iff, h.blockProbability_eq, h.labelEntropy_eq]

/-- Under a measure of total mass at most one, an almost everywhere measurable label on a
finite alphabet with measurable singletons has at most `exp (n * (H + ε))` typical words at
every length and real tolerance. -/
theorem _root_.AEMeasurable.card_typicalSet_le
    (hX₀ : AEMeasurable X₀ μ) (hμ : μ Set.univ ≤ 1) (ε : ℝ) (n : ℕ) :
    (#(typicalSet μ X₀ ε n) : ℝ) ≤ exp (n * (labelEntropy μ X₀ + ε)) := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have h := card_nsmul_le_sum (typicalSet μ X₀ ε n) (μ.blockProbability X₀) _
    fun _ hx ↦ (mem_typicalSet_iff.mp hx).1
  rw [← hX₀.measureReal_pi_eq_sum_blockProbability, nsmul_eq_mul, exp_neg,
    ← div_eq_mul_inv] at h
  refine (div_le_one (exp_pos _)).mp (h.trans ?_)
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  refine (measure_mono (Set.subset_univ _)).trans ?_
  rw [Measure.pi_univ]
  exact Finset.prod_le_one fun _ _ ↦ by
    rwa [Measure.map_apply_of_aemeasurable hX₀ MeasurableSet.univ, Set.preimage_univ]

/-- For an almost everywhere measurable label on a finite alphabet with measurable singletons,
under a zero or probability measure, at most `exp (n * (H + ε))` words are typical at length
`n`, for every real `ε`. -/
theorem card_typicalSet_le [IsZeroOrProbabilityMeasure μ]
    (hX₀ : AEMeasurable X₀ μ) (ε : ℝ) (n : ℕ) :
    (#(typicalSet μ X₀ ε n) : ℝ) ≤ exp (n * (labelEntropy μ X₀ + ε)) :=
  hX₀.card_typicalSet_le prob_le_one ε n

/-- **Asymptotic equipartition property.** For pairwise independent, identically distributed
letters on a finite alphabet with measurable singletons and any positive tolerance, the
probability that the first `n` letters form a typical word tends to one. -/
theorem tendsto_measureReal_typicalSet [IsProbabilityMeasure μ] {X : ℕ → Ω → ι}
    (hind : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real (blockLabel X n ⁻¹' ↑(typicalSet μ (X 0) ε n))) atTop (𝓝 1) := by
  let A := fun n ↦ blockLabel X n ⁻¹' ↑(typicalSet μ (X 0) ε n)
  have hm (n : ℕ) : NullMeasurableSet (A n) μ :=
    (aemeasurable_blockLabel fun i ↦ (hid i).aemeasurable_fst).nullMeasurableSet_preimage
      (Finset.measurableSet _)
  -- Exclude null fibres simultaneously at every time before taking logarithms.
  have hne (i : ℕ) := (hid i).symm.ae_snd (p := fun a ↦ μ.real (X 0 ⁻¹' {a}) ≠ 0)
    (Set.to_countable _).measurableSet ae_measureReal_preimage_ne_zero
  let I := fun a ↦ -log (μ.real (X 0 ⁻¹' {a}))
  have hI : Measurable I := .of_discrete
  have h₀ := (hid 0).aemeasurable_fst
  have hlln := strong_law_ae (fun i ↦ I ∘ X i) (Integrable.of_finite.comp_aemeasurable h₀)
    (fun _ _ hij ↦ (hind hij).comp hI hI) (fun i ↦ (hid i).comp hI)
  simp only [Function.comp_apply] at hlln
  have hH : ∫ ω, I (X 0 ω) ∂μ = labelEntropy μ (X 0) := by
    rw [integral_comp_eq_sum_measureReal_preimage_singleton h₀ I]
    simp only [I, labelEntropy_def, negMulLog_def, smul_eq_mul, mul_neg, neg_mul]
  rw [hH] at hlln
  -- Almost every path has typical prefixes at all sufficiently large lengths.
  have hlim := tendsto_measure_preimage_of_ae_eventually_eq (F := fun n ω ↦ ω ∈ A n)
    (g := fun _ ↦ True) (fun n ↦ (hm n).mem) (by
      filter_upwards [hlln, ae_all_iff.mpr hne] with ω hω hpos
      filter_upwards [eventually_gt_atTop 0, hω.eventually (Metric.ball_mem_nhds _ hε)]
        with n hn havg
      rw [Real.dist_eq, ← Fin.sum_univ_eq_sum_range (fun i ↦ I (X i ω)), smul_eq_mul] at havg
      simp only [A, Set.mem_preimage, mem_coe, eq_iff_iff, iff_true,
        mem_typicalSet_iff_pos_and_abs_le hn, Measure.blockProbability_pos_iff, blockLabel_apply]
      refine ⟨fun i ↦ hpos i, ?_⟩
      simp only [Measure.blockProbability_def, blockLabel_apply]
      rw [log_prod (fun (i : Fin n) _ ↦ hpos i), div_eq_inv_mul]
      simpa only [I, sum_neg_distrib] using havg.le) (measurableSet_singleton True)
  simp only [Set.preimage_singleton_true, Set.ofPred_mem_eq, Set.ofPred_true, measure_univ] at hlim
  simpa only [Function.comp_def, ← measureReal_def, A, ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim

/-- The typical words carry asymptotically all of the product mass: for an almost everywhere
measurable label on a finite alphabet with measurable singletons, under a probability measure,
the sum of the product weights of the typical words of length `n` tends to one for every
positive tolerance. -/
theorem _root_.AEMeasurable.tendsto_sum_blockProbability_typicalSet [IsProbabilityMeasure μ]
    (hX₀ : AEMeasurable X₀ μ) (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ x ∈ typicalSet μ X₀ ε n, μ.blockProbability X₀ x) atTop (𝓝 1) := by
  let X := fun (i : ℕ) (x : ℕ → ι) ↦ x i
  have hiid := (μ.map X₀).isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hid (i : ℕ) : IdentDistrib (X i) X₀ (Measure.infinitePi fun _ ↦ μ.map X₀) μ :=
    (hiid.hasLaw i).identDistrib (hasLaw_map hX₀)
  have h := tendsto_measureReal_typicalSet (X := X)
    (fun _ _ hij ↦ hiid.iIndepFun.indepFun hij) (fun i ↦ hiid.identDistrib i 0) hε
  simpa only [(hid 0).typicalSet_eq,
    fun n ↦ iIndepFun.measureReal_preimage_blockLabel (X := X) (n := n)
    (hiid.iIndepFun.precomp Fin.val_injective) (fun i ↦ hid i.val)] using h

/-- For an almost everywhere measurable label on a finite alphabet with measurable singletons,
under a probability measure, and any positive tolerance, the number of typical words is
eventually at least `(1 - δ) * exp (n * (H - ε))`. The law of a single label suffices,
and the bound holds for every fixed real `δ`. -/
theorem eventually_card_typicalSet_ge [IsProbabilityMeasure μ]
    (hX₀ : AEMeasurable X₀ μ) (hε : 0 < ε) (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1 - δ) * exp (n * (labelEntropy μ X₀ - ε)) ≤
      #(typicalSet μ X₀ ε n) := by
  have hhalf := half_pos hε
  have hmass := hX₀.tendsto_sum_blockProbability_typicalSet hhalf
  -- At half the tolerance it suffices to capture mass (1 - δ) exp(-n ε / 2), which tends to zero.
  have hsmall := (tendsto_const_mul_exp_neg_mul_atTop (1 - δ) hhalf).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.eventually_lt hmass zero_lt_one] with n hn
  rw [Function.comp_apply] at hn
  calc
    _ = (1 - δ) * exp (-(ε / 2 * n)) * exp (n * (labelEntropy μ X₀ - ε / 2)) := by
      rw [mul_assoc, ← exp_add]
      ring_nf
    _ ≤ (∑ x ∈ typicalSet μ X₀ (ε / 2) n, μ.blockProbability X₀ x) *
        exp (n * (labelEntropy μ X₀ - ε / 2)) :=
      mul_le_mul_of_nonneg_right hn.le (exp_pos _).le
    _ ≤ #(typicalSet μ X₀ (ε / 2) n) :=
      μ.sum_blockProbability_mul_exp_le_card_of_subset_typicalSet X₀ _ n Finset.Subset.rfl
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (μ.typicalSet_monotone X₀ n (half_le_self hε.le)))

end TauCeti
