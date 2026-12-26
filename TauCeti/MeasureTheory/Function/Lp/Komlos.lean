/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.Analysis.InnerProductSpace.Komlos
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.MeasureTheory.Function.UniformIntegrable

/-!
# Komlós lemmas in `L²` and `L¹`

A sequence of random variables that is bounded in `L²`, or uniformly integrable, need not have a
convergent subsequence, but it has convergent *forward convex combinations*: there are probability
vectors `η n : StdSimplex ℝ ℕ`, with `η n` vanishing below `n`, such that `∑ m, η n m • f m`
converges in `L²`, respectively in `L¹`. The functions take values in a real Hilbert space.

The `L¹` statement is the compactness step in the short proof of the Doob–Meyer decomposition by
Beiglböck, Schachermayer and Veliyev, where it is applied to the terminal values of discrete
compensators along finer and finer grids. It is deduced from the `L²` statement for the truncations
`f m 1_{‖f m‖ ≤ i}`: one choice of weights works for all the levels `i`, and uniform integrability
makes the error of the truncation small in `L¹`, uniformly over all convex combinations.

## Main results

* `TauCeti.exists_stdSimplex_forall_tendsto_eLpNorm_two`: countably many sequences bounded in `L²`
  have forward convex combinations converging in `L²`, with common weights.
* `TauCeti.komlos_convergence_L2`: the truncations of a sequence at all integer levels have forward
  convex combinations converging in `L²`, with common weights.
* `MeasureTheory.UniformIntegrable.komlos_convergence_L1`,
  `MeasureTheory.UniformIntegrable.komlos_L1`: the Komlós lemma for a uniformly integrable
  sequence, with explicit forward convex weights and in terms of convex hulls.

Uniform integrability cannot be weakened to a bound in `L¹`: on `[0, 1]`, all the forward convex
combinations of `f n = (n + 1) 1_{[0, 1/(n + 1)]}` have integral `1` and they tend to `0` almost
everywhere, so they do not converge in `L¹`.

## References

* J. Komlós, *A generalization of a problem of Steinhaus*, Acta Math. Acad. Sci. Hungar. 18
  (1967), 217–229.
* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209, Lemma 2.1.
-/

public section

open Convexity Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]

namespace TauCeti

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Komlós lemma in `L²`, with common weights.** For countably many sequences `f i` bounded in
`L²`, there is one sequence `η` of forward convex weights, `η n` vanishing below `n`, such that
`∑ m, η n m • f i m` converges in `L²` as `n → ∞` for every `i`. -/
theorem exists_stdSimplex_forall_tendsto_eLpNorm_two {ι : Type*} [Countable ι]
    {f : ι → ℕ → Ω → E} (hf : ∀ i, ⨆ m, eLpNorm (f i m) 2 P < ∞) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∀ i, ∃ g : Ω → E, MemLp g 2 P ∧
        Tendsto (fun n ↦ eLpNorm (((η n).weights.sum fun m c ↦ c • f i m) - g) 2 P)
          atTop (𝓝 0) := by
  have hf_mem (i : ι) (m : ℕ) : MemLp (f i m) 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((le_iSup _ m).trans_lt (hf i))
  have hbdd (i : ι) : Bornology.IsBounded (range fun m ↦ (hf_mem i m).toLp (f i m)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨(⨆ m, eLpNorm (f i m) 2 P).toReal, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono (hf i).ne (le_iSup (fun m ↦ eLpNorm (f i m) 2 P) m)
  obtain ⟨η, hη, hη_lim⟩ := komlos_convex_weights_diagonal hbdd
  refine ⟨η, hη, fun i ↦ ?_⟩
  obtain ⟨g, hg⟩ := hη_lim i
  have hmem (n : ℕ) : MemLp ((η n).weights.sum fun m c ↦ c • f i m) 2 P :=
    memLp_finsetSum' _ fun m _ ↦ (hf_mem i m).const_smul _
  refine ⟨g, Lp.memLp g, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hmem _ (Lp.memLp g)).1 ?_⟩
  rw [Lp.toLp_coeFn]
  refine hg.congr fun n ↦ ?_
  refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    (MemLp.toLp_finsetSum' (hmem n) fun m ↦ (hf_mem i m).const_smul ((η n).weights m)).symm
  exact (MemLp.toLp_const_smul _ (hf_mem i m)).symm

/-- **Truncated Komlós lemma in `L²`.** On a finite measure space, there is one sequence `η` of
forward convex weights, `η n` vanishing below `n`, such that for every truncation level `i : ℕ`
the convex combinations `∑ m, η n m • f m 1_{‖f m‖ ≤ i}` converge in `L²` as `n → ∞`. No
integrability of the functions `f m` is needed. -/
theorem komlos_convergence_L2 [IsFiniteMeasure P] {f : ℕ → Ω → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∀ i : ℕ, ∃ g : Ω → E, MemLp g 2 P ∧
        Tendsto (fun n ↦ eLpNorm (((η n).weights.sum
          fun m c ↦ c • {ω | ‖f m ω‖ ≤ (i : ℝ)}.indicator (f m)) - g) 2 P) atTop (𝓝 0) := by
  refine exists_stdSimplex_forall_tendsto_eLpNorm_two
    (f := fun (i : ℕ) m ↦ {ω | ‖f m ω‖ ≤ (i : ℝ)}.indicator (f m)) fun i ↦ ?_
  refine (iSup_le fun m ↦ eLpNorm_le_of_ae_bound (C := i) ?_ (.of_forall fun ω ↦
    norm_indicator_setOf_norm_le_le (f m) i.cast_nonneg ω)).trans_lt (by finiteness)
  exact (hf m).indicator₀ (nullMeasurableSet_le (hf m).norm.aemeasurable aemeasurable_const)

end TauCeti

namespace MeasureTheory.UniformIntegrable

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Komlós lemma in `L¹`, with explicit weights.** For a uniformly integrable sequence `f` with
values in a real Hilbert space, on a finite measure space, there are forward convex weights `η`,
`η n` vanishing below `n`, such that `∑ m, η n m • f m` converges in `L¹` as `n → ∞`. -/
theorem komlos_convergence_L1 [IsFiniteMeasure P] {f : ℕ → Ω → E} (hf : UniformIntegrable f 1 P) :
    ∃ η : ℕ → StdSimplex ℝ ℕ, (∀ n, ∀ m < n, (η n).weights m = 0) ∧
      ∃ g : Ω → E, MemLp g 1 P ∧
        Tendsto (fun n ↦ eLpNorm (((η n).weights.sum fun m c ↦ c • f m) - g) 1 P)
          atTop (𝓝 0) := by
  obtain ⟨η, hη, hη_lim⟩ := TauCeti.komlos_convergence_L2 hf.aestronglyMeasurable
  let G : ℕ → Ω → E := fun n ↦ (η n).weights.sum fun m c ↦ c • f m
  have hG (n : ℕ) : MemLp (G n) 1 P :=
    memLp_finsetSum' _ fun m _ ↦ (hf.memLp one_ne_zero m).const_smul _
  -- for every `δ > 0`, the combinations `G n` are eventually `2 δ`-close to a fixed function
  have hG_near (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ g, ∀ᶠ n in atTop, eLpNorm (G n - g) 1 P ≤ δ + δ := by
    -- truncate at a level with small error, where the convex combinations converge to some `g`
    obtain ⟨i, hi⟩ := (tendsto_natCast_atTop_atTop.eventually
      (hf.eventually_forall_eLpNorm_sub_indicator_le one_ne_zero ENNReal.one_ne_top hδ)).exists
    obtain ⟨g, -, hg⟩ := hη_lim i
    refine ⟨g, ?_⟩
    filter_upwards [(TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm
      one_le_two hg).eventually_le_const hδ] with n hn
    -- the error of the truncation is as small for the convex combinations
    have herr := (η n).eLpNorm_sum_weights_smul_le le_rfl fun m _ ↦ hi m
    simp only [smul_sub, Finsupp.sum_sub] at herr
    rw [← sub_add_sub_cancel]
    exact (eLpNorm_add_le le_rfl).trans (add_le_add herr hn)
  -- hence `G` is a Cauchy sequence in `L¹`
  have hcauchy : CauchySeq fun n ↦ (hG n).toLp (G n) := by
    refine EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδε⟩ := exists_between (ENNReal.div_pos hε.ne' (ENNReal.ofNat_ne_top (n := 4)))
    obtain ⟨g, hg⟩ := hG_near δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 hg
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Lp.edist_toLp_toLp, ← sub_sub_sub_cancel_right (G m) (G n) g]
    refine ((eLpNorm_sub_le le_rfl).trans (add_le_add (hN m hm) (hN n hn))).trans_lt ?_
    rw [show δ + δ + (δ + δ) = 4 * δ by ring]
    exact ENNReal.mul_lt_of_lt_div' hδε
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨η, hη, g, Lp.memLp g, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hG _ (Lp.memLp g)).1 ?_⟩
  rwa [Lp.toLp_coeFn]

/-- **Komlós lemma in `L¹`** (Beiglböck–Schachermayer–Veliyev). For a uniformly integrable sequence
`f` with values in a real Hilbert space, on a finite measure space, there are convex combinations
`g n` of `f n, f (n + 1), …` converging in `L¹`. -/
theorem komlos_L1 [IsFiniteMeasure P] {f : ℕ → Ω → E} (hf : UniformIntegrable f 1 P) :
    ∃ (g : ℕ → Ω → E) (glim : Ω → E), MemLp glim 1 P ∧
      (∀ n, g n ∈ convexHull ℝ (range fun m ↦ f (n + m))) ∧
      Tendsto (fun n ↦ eLpNorm (g n - glim) 1 P) atTop (𝓝 0) := by
  obtain ⟨η, hη, g, hg, hlim⟩ := hf.komlos_convergence_L1
  refine ⟨_, g, hg, fun n ↦ (convex_convexHull ℝ _).sum_weights_smul_mem fun m hm ↦ ?_, hlim⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun h ↦ hm (hη n m h))
  exact subset_convexHull ℝ _ (mem_range_self k)

end MeasureTheory.UniformIntegrable
