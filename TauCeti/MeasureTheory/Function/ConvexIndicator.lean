/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Komlos
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Convex combinations of indicators of events

For a finitely supported probability vector `w` and sets `A i`, the function
`w.convexIndicator A = ∑ i, w i 1_{A i}` is the `w`-weight of the sets `A i` containing a point.

If every `A n` has a complement of measure at most `ε`, the sets `A n` may still have an empty
intersection. The main result of this file is a substitute for a common large subset: outside one
set of measure at most `5 ε`, for every `n` a majority of the sets `A n, A (n + 1), …`, counted with
suitable weights, contains the point. The weights come from the Komlós lemma in `L²`, applied to
the indicators of the complements. Beiglböck and Siorpaes use this to replace a sequence of
stopping times by a single one in their proof of the Bichteler–Dellacherie theorem.

## Main definition

* `Convexity.StdSimplex.convexIndicator w A`: the function `∑ i, w i 1_{A i}`.

## Main statements

* `Convexity.StdSimplex.measure_le_convexIndicator_le`: Markov's inequality for a convex
  combination of indicators of sets of measure at most `ε`, and
  `Convexity.StdSimplex.measure_convexIndicator_le`, its form for sets whose complements have
  measure at most `ε`.
* `TauCeti.exists_convexWeights_forall_gt_half`: if the complements of the `A n` have measure at
  most `ε`, there are forward convex weights `μ n`, vanishing below `n`, such that all the functions
  `(μ n).convexIndicator A` are greater than `1 / 2` outside a set of measure at most `5 ε`.

## References

* M. Beiglböck, P. Siorpaes, *Riemann-integration and a new proof of the Bichteler–Dellacherie
  theorem*, Stochastic Processes and their Applications 124 (2014), Lemma 4.2.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/BichtelerDellacherie/ConvexCombination.lean` by Rémy Degenne, declarations
`convexIndicator`, `measure_convexIndicator_le`, `exists_convexWeights_forall_gt_half`. The
statements here need neither a finite measure nor measurable sets, and allow every `ε`.
-/

public section

open Convexity Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Convexity.StdSimplex

variable {I Ω : Type*} {w : StdSimplex ℝ I} {A B : I → Set Ω} {ω : Ω}

/-- The convex combination `∑ i, w i 1_{A i}` of the indicators of the sets `A i`, with the weights
of the finitely supported probability vector `w`. -/
noncomputable def convexIndicator (w : StdSimplex ℝ I) (A : I → Set Ω) (ω : Ω) : ℝ :=
  w.weights.sum fun i c ↦ c * (A i).indicator 1 ω

/-- The definition of `convexIndicator`, as a sum over the support of the weights. -/
theorem convexIndicator_apply (w : StdSimplex ℝ I) (A : I → Set Ω) (ω : Ω) :
    w.convexIndicator A ω = ∑ i ∈ w.weights.support, w.weights i * (A i).indicator 1 ω := (rfl)

/-- `convexIndicator` as a convex combination of functions. -/
theorem convexIndicator_eq_sum_smul (w : StdSimplex ℝ I) (A : I → Set Ω) :
    w.convexIndicator A = w.weights.sum fun i c ↦ c • (A i).indicator (1 : Ω → ℝ) := by
  ext ω
  simp [convexIndicator_apply, Finsupp.sum]

/-- With all the weight on `i`, the convex combination of indicators is the indicator of `A i`. -/
@[simp]
theorem convexIndicator_single (i : I) (A : I → Set Ω) :
    (single i : StdSimplex ℝ I).convexIndicator A = (A i).indicator 1 := by
  ext ω
  simp [convexIndicator]

/-- For a constant family of sets, the convex combination of indicators is the indicator of the
common set. -/
@[simp]
theorem convexIndicator_const (w : StdSimplex ℝ I) (S : Set Ω) :
    w.convexIndicator (fun _ ↦ S) = S.indicator 1 := by
  ext ω
  rw [convexIndicator, ← Finsupp.sum_mul, w.total, one_mul]

/-- A convex combination of indicators is nonnegative. -/
theorem convexIndicator_nonneg (w : StdSimplex ℝ I) (A : I → Set Ω) (ω : Ω) :
    0 ≤ w.convexIndicator A ω := by
  rw [convexIndicator_apply]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (w.weights_nonneg i) (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- `convexIndicator` is monotone in the sets. -/
theorem convexIndicator_mono (w : StdSimplex ℝ I) (hAB : ∀ i, A i ⊆ B i) (ω : Ω) :
    w.convexIndicator A ω ≤ w.convexIndicator B ω := by
  rw [convexIndicator_apply, convexIndicator_apply]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (indicator_le_indicator_of_subset (hAB i) (fun _ ↦ zero_le_one) ω) (w.weights_nonneg i)

/-- The convex combinations of the indicators of the sets and of their complements add up to `1`. -/
theorem convexIndicator_compl (w : StdSimplex ℝ I) (A : I → Set Ω) (ω : Ω) :
    w.convexIndicator (fun i ↦ (A i)ᶜ) ω = 1 - w.convexIndicator A ω := by
  rw [eq_sub_iff_add_eq, convexIndicator_apply, convexIndicator_apply, ← Finset.sum_add_distrib,
    ← w.total, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : ω ∈ A i <;> simp [h]

/-- A convex combination of indicators is at most `1`. -/
theorem convexIndicator_le_one (w : StdSimplex ℝ I) (A : I → Set Ω) (ω : Ω) :
    w.convexIndicator A ω ≤ 1 := by
  linarith [w.convexIndicator_compl A ω, w.convexIndicator_nonneg (fun i ↦ (A i)ᶜ) ω]

variable [mΩ : MeasurableSpace Ω]

/-- A convex combination of indicators of measurable sets is measurable. -/
theorem measurable_convexIndicator (w : StdSimplex ℝ I) (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (w.convexIndicator A) := by
  rw [funext (w.convexIndicator_apply A)]
  exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul (measurable_one.indicator (hA i))

variable {P : Measure Ω} {ε : ℝ≥0∞} {c : ℝ}

/-- **Markov's inequality for a convex combination of indicators**: if the sets `A i` have measure
at most `ε` and `0 < c`, then `c ≤ ∑ i, w i 1_{A i}` on a set of measure at most `ε / c`. The sets
need not be measurable. -/
theorem measure_le_convexIndicator_le (w : StdSimplex ℝ I) (hA : ∀ i, P (A i) ≤ ε) (hc : 0 < c) :
    P {ω | c ≤ w.convexIndicator A ω} ≤ ε / ENNReal.ofReal c := by
  let N i := toMeasurable P (A i)
  have hN : eLpNorm (w.convexIndicator N) 1 P ≤ ε := by
    rw [convexIndicator_eq_sum_smul]
    refine w.eLpNorm_sum_weights_smul_le le_rfl fun i _ ↦ ?_
    refine (eLpNorm_indicator_const_le (c := (1 : ℝ)) 1
      (measurableSet_toMeasurable P (A i)).nullMeasurableSet).trans ?_
    simpa using hA i
  calc P {ω | c ≤ w.convexIndicator A ω}
    _ ≤ P {ω | ENNReal.ofReal c ≤ ‖w.convexIndicator N ω‖ₑ} := by
        refine measure_mono fun ω hω ↦ ?_
        rw [mem_ofPred_eq, Real.eNorm_of_nonneg (w.convexIndicator_nonneg N ω)]
        exact ENNReal.ofReal_le_ofReal
          (hω.trans (w.convexIndicator_mono (fun i ↦ subset_toMeasurable P (A i)) ω))
    _ ≤ (ENNReal.ofReal c)⁻¹ * eLpNorm (w.convexIndicator N) 1 P := by
        simpa using meas_ge_le_mul_pow_eLpNorm_eNorm P one_ne_zero ENNReal.one_ne_top
          (f := w.convexIndicator N) (ENNReal.ofReal_pos.2 hc).ne' (by simp)
    _ ≤ ε / ENNReal.ofReal c := by
        rw [ENNReal.div_eq_inv_mul]
        gcongr

/-- **Markov's inequality for a convex combination of indicators of large sets**: if the
complements of the sets `A i` have measure at most `ε` and `c < 1`, then `∑ i, w i 1_{A i} ≤ c` on a
set of measure at most `ε / (1 - c)`. The sets need not be measurable. -/
theorem measure_convexIndicator_le (w : StdSimplex ℝ I) (hA : ∀ i, P (A i)ᶜ ≤ ε) (hc : c < 1) :
    P {ω | w.convexIndicator A ω ≤ c} ≤ ε / ENNReal.ofReal (1 - c) := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (w.measure_le_convexIndicator_le hA (sub_pos.2 hc))
  rw [mem_ofPred_eq, convexIndicator_compl]
  exact sub_le_sub_left hω 1

end Convexity.StdSimplex

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : ℕ → Set Ω} {ε : ℝ≥0∞}

/-- For sets `A n` of measure at most `ε < ∞`, some forward convex combinations of their indicators
converge in measure. -/
private theorem exists_convexWeights_tendstoInMeasure (hε : ε ≠ ∞)
    (hA : ∀ n, MeasurableSet (A n)) (hAε : ∀ n, P (A n) ≤ ε) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ k < n, (η n).weights k = 0) ∧
      ∃ g : Ω → ℝ, TendstoInMeasure P (fun n ↦ (η n).convexIndicator A) atTop g := by
  have hbdd : ⨆ n, eLpNorm ((A n).indicator (1 : Ω → ℝ)) 2 P < ∞ := by
    refine (iSup_le fun n ↦ (eLpNorm_indicator_const_le (c := (1 : ℝ)) 2
      (hA n).nullMeasurableSet).trans ?_).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (y := 1 / (2 : ℝ≥0∞).toReal) (by positivity) hε)
    rw [eNorm_one, one_mul]
    gcongr
    exact hAε n
  obtain ⟨η, hη, hlim⟩ := exists_stdSimplex_forall_tendsto_eLpNorm_two
    (ι := Unit) (f := fun _ n ↦ (A n).indicator (1 : Ω → ℝ)) fun _ ↦ hbdd
  obtain ⟨g, -, hg⟩ := hlim ()
  simp_rw [← StdSimplex.convexIndicator_eq_sum_smul] at hg
  exact ⟨η, hη, g, tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hg⟩

/-- The case `0 < ε < ∞` of `exists_convexWeights_forall_gt_half`, stated for the complements, which
are moreover assumed to be measurable. -/
private theorem exists_convexWeights_forall_lt_half (hε : ε ≠ 0) (hε' : ε ≠ ∞)
    (hA : ∀ n, MeasurableSet (A n)) (hAε : ∀ n, P (A n) ≤ ε) :
    ∃ μ : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ k < n, (μ n).weights k = 0) ∧
      P {ω | ∃ n, 1 / 2 ≤ (μ n).convexIndicator A ω} ≤ 5 * ε := by
  obtain ⟨η, hη, g, hg⟩ := exists_convexWeights_tendstoInMeasure hε' hA hAε
  -- a sequence `N j ≥ j` along which the convex combinations are close to `g` in measure
  have hev (j : ℕ) : ∀ᶠ n in atTop,
      P {ω | ENNReal.ofReal (1 / 12) ≤ edist ((η n).convexIndicator A ω) (g ω)}
        ≤ 2⁻¹ ^ (j + 1) * ε :=
    ENNReal.tendsto_nhds_zero.1 (hg _ (by norm_num)) _
      (ENNReal.mul_pos (ENNReal.pow_pos (by simp) _).ne' hε)
  choose N hNj hN using fun j ↦ ((eventually_ge_atTop j).and (hev j)).exists
  refine ⟨fun j ↦ η (N j), fun j k hk ↦ hη _ k (hk.trans_le (hNj j)), ?_⟩
  -- off the exceptional sets, all the convex combinations are within `1 / 6` of the first one
  let E (j : ℕ) : Set Ω :=
    {ω | ENNReal.ofReal (1 / 12) ≤ edist ((η (N j)).convexIndicator A ω) (g ω)}
  have hsub : {ω | ∃ j, 1 / 2 ≤ (η (N j)).convexIndicator A ω} ⊆
      {ω | 1 / 4 ≤ (η (N 0)).convexIndicator A ω} ∪ ⋃ j, E j := by
    rintro ω ⟨j, hj⟩
    by_contra hω
    simp only [E, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le,
      edist_lt_ofReal, Real.dist_eq, abs_lt] at hω
    linarith [(hω.2 0).1, (hω.2 j).2]
  have hsum : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
    simp [ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]
  have hquarter : ε / ENNReal.ofReal (1 / 4) = 4 * ε := by
    simp [ENNReal.ofReal_inv_of_pos, ENNReal.div_eq_inv_mul]
  calc P {ω | ∃ j, 1 / 2 ≤ (η (N j)).convexIndicator A ω}
    _ ≤ P {ω | 1 / 4 ≤ (η (N 0)).convexIndicator A ω} + ∑' j, P (E j) :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (by gcongr; exact measure_iUnion_le _))
    _ ≤ ε / ENNReal.ofReal (1 / 4) + ∑' j : ℕ, 2⁻¹ ^ (j + 1) * ε := by
        gcongr with j
        · exact (η (N 0)).measure_le_convexIndicator_le hAε (by norm_num)
        · exact hN j
    _ = 5 * ε := by
        rw [ENNReal.tsum_mul_right, hsum, hquarter]
        ring

/-- **Common large set for forward convex combinations of indicators** (Beiglböck–Siorpaes,
Lemma 4.2, measure-theoretic part). If the complements of the sets `A n` have measure at most `ε`,
there are probability vectors `μ n`, vanishing below `n`, such that the convex combinations
`∑ k, μ n k 1_{A k}` are all greater than `1 / 2` outside a single set of measure at most `5 ε`.
The measure is arbitrary and the sets need not be measurable. -/
theorem exists_convexWeights_forall_gt_half (hA : ∀ n, P (A n)ᶜ ≤ ε) :
    ∃ μ : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ k < n, (μ n).weights k = 0) ∧
      P {ω | ∀ n, 1 / 2 < (μ n).convexIndicator A ω}ᶜ ≤ 5 * ε := by
  -- for `ε = 0` and `ε = ∞` no averaging is needed
  have hsingle (n k : ℕ) (hk : k < n) : (StdSimplex.single n : StdSimplex ℝ ℕ).weights k = 0 := by
    simp [hk.ne']
  rcases eq_or_ne ε 0 with rfl | hε
  · refine ⟨fun n ↦ .single n, hsingle, ?_⟩
    have hnull : P (⋃ n, (A n)ᶜ) = 0 := measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.1 (hA n)
    rw [mul_zero, nonpos_iff_eq_zero]
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    contrapose! hω
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hω
    simp only [mem_compl_iff, not_not, mem_ofPred_eq, StdSimplex.convexIndicator_single]
    intro n
    norm_num [hω n]
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨fun n ↦ .single n, hsingle, by simp⟩
  obtain ⟨μ, hμ, hP⟩ := exists_convexWeights_forall_lt_half hε hε'
    (fun n ↦ measurableSet_toMeasurable P (A n)ᶜ) fun n ↦ (measure_toMeasurable _).trans_le (hA n)
  refine ⟨μ, hμ, (measure_mono fun ω hω ↦ ?_).trans hP⟩
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hω
  obtain ⟨n, hn⟩ := hω
  have h := (μ n).convexIndicator_mono (fun k ↦ subset_toMeasurable P (A k)ᶜ) ω
  rw [StdSimplex.convexIndicator_compl] at h
  exact ⟨n, by linarith⟩

end TauCeti
