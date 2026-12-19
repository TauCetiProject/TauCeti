/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.Topology.Metrizable.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.Probability.IndependentSeries.LevyOttaviani

/-!
# Boundedness of independent partial sums in probability and almost surely

For the partial sums `S n = ∑ i < n, X i` of independent random variables with values in a
seminormed group, boundedness in probability is equivalent to almost sure boundedness of the
whole path `n ↦ S n ω`. Almost sure boundedness implies boundedness in probability for any
family of maps with almost everywhere measurable norms. The converse needs
independence: for a general sequence, the moving indicators `n • 1_{I n}` of intervals `I n` of
lengths tending to zero that sweep the unit interval infinitely often are bounded in
probability, but almost surely unbounded.

No symmetry of the summands is assumed. Boundedness in probability bounds every increment
`S l - S k` with `k, l` large in probability, and the Lévy–Ottaviani inequality
`ProbabilityTheory.iIndepFun.measure_exists_two_mul_lt_norm_partialSum_sub_le` turns this into a
bound in probability on the oscillation of the whole tail. In a nonseparable space the summands
are first moved into one closed separable subgroup, where addition is jointly measurable for the
Borel σ-algebra. The equivalence holds along `atTop` and along `⊤`, that is for bounds that hold
eventually or for every index.

This equivalence is the first step of the Hoffmann-Jørgensen–Kwapień criterion: in a Banach space
containing no copy of `c₀`, independent symmetric series whose partial sums are bounded in
probability converge almost surely.

## Main results

* `ProbabilityTheory.iIndepFun.ae_exists_forall_norm_partialSum_le_of_isBoundedInProbabilityAlong`:
  partial sums of independent summands that are bounded in probability are almost surely
  bounded.
* `ProbabilityTheory.iIndepFun.isBoundedInProbabilityAlong_partialSum_iff`: partial sums of
  independent summands are bounded in probability exactly when they are almost surely bounded.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*, Springer,
  2017, §6.4.
* R. Durrett, *Probability: Theory and Examples*, 5th edition (version of 11 January 2019),
  Exercise 2.5.9, p. 91, for the Lévy–Ottaviani inequality.
* S. Kwapień, *On Banach spaces containing c₀*, Studia Math. **52** (1974), 187–188.
-/

public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open TauCeti (IsBoundedInProbabilityAlong)
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SeminormedAddCommGroup E]
  {X : ℕ → Ω → E} {l : Filter ℕ}

namespace ProbabilityTheory.iIndepFun

/-- The forward implication when addition on the target is jointly measurable: partial sums of
independent almost everywhere measurable summands that are bounded in probability are almost
surely bounded. -/
private theorem ae_exists_forall_norm_partialSum_le_of_measurable [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableAdd₂ E] (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hb : IsBoundedInProbabilityAlong (fun _ ↦ μ) (partialSum X) atTop) :
    ∀ᵐ ω ∂μ, ∃ M, ∀ n, ‖partialSum X n ω‖ ≤ M := by
  have := hind.isProbabilityMeasure
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) bot_le
  rw [zero_add]
  -- Choose `C` such that `‖S n‖ > C` has probability at most `ε ≤ η / 4` for all `n ≥ N`.
  set ε : ℝ := min ((η : ℝ) / 4) (1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  obtain ⟨C, hC, hev⟩ := TauCeti.isBoundedInProbabilityAlong_iff.1 hb ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  -- Then every increment `S l - S k` with `N ≤ k ≤ l` exceeds `2 * C` with probability `≤ 2 * ε`.
  have hinc (k : ℕ) (hk : N ≤ k) (j : ℕ) (hkj : k ≤ j) :
      μ.real {ω | 2 * C < ‖partialSum X j ω - partialSum X k ω‖} ≤ 2 * ε := by
    have hsub : {ω | 2 * C < ‖partialSum X j ω - partialSum X k ω‖} ⊆
        {ω | C < ‖partialSum X j ω‖} ∪ {ω | C < ‖partialSum X k ω‖} := fun ω hω ↦ by
      by_contra hω'
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hω hω'
      linarith [norm_sub_le (partialSum X j ω) (partialSum X k ω)]
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 2 * ε := by linarith [hN j (hk.trans hkj), hN k hk]
  have hosc := hind.measure_exists_two_mul_lt_norm_partialSum_sub_le hX (m := N)
    (by positivity : 0 < 2 * C) (by linarith [min_le_right ((η : ℝ) / 4) (1 / 4)]) hinc
  -- Off the event of this Lévy–Ottaviani bound, the whole path is bounded.
  calc μ {ω | ¬∃ M, ∀ n, ‖partialSum X n ω‖ ≤ M}
      ≤ μ {ω | ∃ k, N ≤ k ∧ 2 * (2 * C) < ‖partialSum X k ω - partialSum X N ω‖} :=
        measure_mono fun ω hω ↦ Set.mem_ofPred.2 <| by
          by_contra! h
          refine hω ?_
          have hbdd : IsBoundedUnder (· ≤ ·) cofinite fun n ↦ ‖partialSum X n ω‖ := by
            rw [Nat.cofinite_eq_atTop]
            refine ⟨‖partialSum X N ω‖ + 2 * (2 * C),
              eventually_map.2 (eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩)⟩
            linarith [norm_le_norm_add_norm_sub' (partialSum X k ω) (partialSum X N ω), h k hk]
          obtain ⟨M, hM⟩ := hbdd.bddAbove_range_of_cofinite
          exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩
    _ ≤ ENNReal.ofReal (2 * (2 * ε)) := hosc
    _ ≤ η := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left ((η : ℝ) / 4) (1 / 4)])

/-- **Bounded in probability implies almost surely bounded.** Let `X` be an independent family of
almost everywhere strongly measurable summands in a seminormed group with its Borel σ-algebra,
and `S n = ∑ i < n, X i`. If the partial sums are bounded in probability along a filter `l`
with `atTop ≤ l`, for instance `atTop` or `⊤`, then almost every path `n ↦ S n ω` is
bounded. -/
theorem ae_exists_forall_norm_partialSum_le_of_isBoundedInProbabilityAlong [MeasurableSpace E]
    [BorelSpace E] (hind : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hl : atTop ≤ l) (hb : IsBoundedInProbabilityAlong (fun _ ↦ μ) (partialSum X) l) :
    ∀ᵐ ω ∂μ, ∃ M, ∀ n, ‖partialSum X n ω‖ ≤ M := by
  -- Move the summands into a closed separable subgroup `V`, where addition is measurable.
  obtain ⟨V₀, hV, hsep, hmem⟩ := exists_isClosed_isSeparable_submodule_ae_mem (R := ℤ) hX
  let V : AddSubgroup E := V₀.toAddSubgroup
  have : SecondCountableTopology V := hsep.secondCountableTopology
  obtain ⟨r, hr, hfix⟩ : ∃ r : E → V, Measurable r ∧ ∀ x : V, r x = x :=
    hV.measurableSet.exists_measurable_proj ⟨0, V.zero_mem⟩
  have heq : ∀ᵐ ω ∂μ, ∀ n, ((partialSum (fun i ↦ r ∘ X i) n ω : V) : E) = partialSum X n ω := by
    filter_upwards [ae_all_iff.2 hmem] with ω hω n
    simp only [partialSum_apply, Function.comp_apply, AddSubgroup.val_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Subtype.val (hfix ⟨X i ω, hω i⟩)
  -- The events of the boundedness hypothesis agree almost everywhere for `X` and `r ∘ X`.
  have hbV : IsBoundedInProbabilityAlong (fun _ ↦ μ) (partialSum fun i ↦ r ∘ X i) atTop := by
    refine TauCeti.isBoundedInProbabilityAlong_iff.2 fun ε hε ↦
      (TauCeti.isBoundedInProbabilityAlong_iff.1 (hb.mono_left hl) ε hε).imp
        fun C ⟨hC, hev⟩ ↦ ⟨hC, hev.mono fun n hn ↦ ?_⟩
    refine (measureReal_congr (eventuallyEqSet_iff.2 ?_)).trans_le hn
    filter_upwards [heq] with ω hω
    rw [AddSubgroup.coe_norm, hω n]
  have hindV := hind.comp (fun _ ↦ r) fun _ ↦ hr
  filter_upwards [hindV.ae_exists_forall_norm_partialSum_le_of_measurable
    (fun i ↦ hr.comp_aemeasurable (hX i).aemeasurable) hbV, heq] with ω ⟨M, hM⟩ hω
  exact ⟨M, fun n ↦ by rw [← hω n, ← AddSubgroup.coe_norm]; exact hM n⟩

/-- **Partial sums of independent summands are bounded in probability exactly when they are
almost surely bounded.** Let `X` be an independent family of almost everywhere strongly
measurable summands in a seminormed group with its Borel σ-algebra, and `S n = ∑ i < n, X i`.
Along any filter `l` with `atTop ≤ l`, for instance `atTop` or `⊤`, the partial sums are bounded
in probability exactly when almost every path `n ↦ S n ω` is bounded. -/
theorem isBoundedInProbabilityAlong_partialSum_iff [MeasurableSpace E] [BorelSpace E]
    (hind : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hl : atTop ≤ l) :
    IsBoundedInProbabilityAlong (fun _ ↦ μ) (partialSum X) l ↔
      ∀ᵐ ω ∂μ, ∃ M, ∀ n, ‖partialSum X n ω‖ ≤ M := by
  have := hind.isProbabilityMeasure
  exact ⟨hind.ae_exists_forall_norm_partialSum_le_of_isBoundedInProbabilityAlong hX hl,
    TauCeti.isBoundedInProbabilityAlong_of_ae_exists_forall_norm_le
      fun n ↦ (aestronglyMeasurable_partialSum fun i _ ↦ hX i).norm.aemeasurable⟩

end ProbabilityTheory.iIndepFun
