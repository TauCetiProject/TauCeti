/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Martingale.Basic
import TauCeti.Analysis.QuadraticSums.DenseGrid
import TauCeti.Probability.Martingale.ZeroQuadraticVariation
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Topology.Order.DenseGrid

/-!
# Local martingales of finite variation without jumps are constant

A local martingale whose paths have finite variation and no jumps is indistinguishable from its
initial value (`ProbabilityTheory.Locally.indist_initial_of_boundedVariationOn`). This is the
rigidity result behind the uniqueness of the decomposition of a process into a local martingale and
a process of finite variation, when both have no jumps. On a single interval, a martingale whose
paths there have bounded variation and no jumps has equal values at the two ends, almost surely
(`MeasureTheory.Martingale.ae_eq_of_boundedVariationOn`).

The time index is a linear order with a separable order topology and compact closed
intervals, such as `ℝ≥0`, `[0, T]` or `ℕ`. The values are in a Banach space. No condition is
imposed on the filtration, and no moment or deterministic bound on the martingale or on its
variation.

## Paths without jumps

The jump of a càdlàg path at a time `b` is the difference between its value at `b` and its left
limit there, or its value at `a` if `b` covers `a` (`a ⋖ b`). Hence a path has no jumps if and only
if it is continuous and `f a = f b` whenever `a ⋖ b`, and these are the two hypotheses of the
theorems. The second one holds trivially on a densely ordered index such as `ℝ≥0`, by
`not_covBy_of_denselyOrdered`. It cannot be omitted: on `ℕ` every path is continuous and of finite
variation on bounded intervals.

## Proof

Along grids which become dense in the interval, the largest increment of a path without jumps tends
to zero, hence so does the sum of its squared increments if it has bounded variation. A martingale
with vanishing quadratic variation is constant
(`MeasureTheory.Martingale.ae_eq_of_tendstoInMeasure_sum_norm_sq`). For a local martingale, this
applies to each localized martingale.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [TopologicalSpace.SeparableSpace ι] [CompactIccSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {ℱ : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

namespace MeasureTheory.Martingale

/-- A martingale whose paths almost surely have bounded variation and no jumps on `[S, T]`
satisfies `M T = M S` almost surely. A path has no jumps on `[S, T]` when it is continuous there
and has equal values at the ends `a ⋖ b` of every gap of `[S, T]`; on a densely ordered index there
are no gaps. No bound on the martingale or on its variation is required. -/
theorem ae_eq_of_boundedVariationOn {M : ι → Ω → E} (hM : Martingale M ℱ P) {S T : ι}
    (hST : S ≤ T) (hc : ∀ᵐ ω ∂P, ContinuousOn (M · ω) (Icc S T))
    (hgap : ∀ᵐ ω ∂P, ∀ a ∈ Icc S T, ∀ b ∈ Icc S T, a ⋖ b → M a ω = M b ω)
    (hv : ∀ᵐ ω ∂P, BoundedVariationOn (M · ω) (Icc S T)) : M T =ᵐ[P] M S := by
  obtain ⟨u, hu, hu₀, huT, hmem, hdense⟩ := TauCeti.exists_seq_monotone_grid_mem_Ioo hST
  have hMm (t : ι) : AEStronglyMeasurable (M t) P := (hM.integrable t).aestronglyMeasurable
  refine hM.ae_eq_of_tendstoInMeasure_sum_norm_sq (n := fun k ↦ k + 1)
    (fun k ↦ (hu k).monotoneOn _) hu₀ huT ?_ ?_
  · refine tendstoInMeasure_of_tendsto_ae (fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((hMm (u k (i + 1))).sub (hMm (u k i))).norm.pow 2) ?_
    filter_upwards [hc, hgap, hv] with ω hc hgap hv
    simpa only [dist_eq_norm, Pi.zero_apply] using hv.tendsto_sum_dist_sq_of_grid hc hgap
      (fun k ↦ (hu k).monotoneOn _) (fun k i _ ↦ hmem k i) fun a ha b hb hab ↦
        have ⟨_, hd, hk⟩ := hdense a ha b hb hab
        hk.mono fun _ ⟨i, hi, h⟩ ↦ ⟨i, hi, h ▸ hd⟩
  · filter_upwards [hv] with ω hv
    exact ⟨_, Eventually.of_forall fun k i _ ↦
      (dist_eq_norm _ _).symm.trans_le (hv.dist_le (hmem k i) (left_mem_Icc.2 hST))⟩

end MeasureTheory.Martingale

variable [OrderBot ι] {X : ι → Ω → E}

/-- **A local martingale of finite variation without jumps is constant in time**: it is
indistinguishable from its initial value. The paths have no jumps when they are continuous and have
equal values at the ends `a ⋖ b` of every gap of the index; on a densely ordered index such as `ℝ≥0`
there are no gaps. The initial value need not be integrable, and no condition is imposed on the
filtration. -/
theorem ProbabilityTheory.Locally.indist_initial_of_boundedVariationOn
    (hX : Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hgap : ∀ᵐ ω ∂P, ∀ a b, a ⋖ b → X a ω = X b ω)
    (hv : ∀ t, ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Icc ⊥ t)) :
    X ≡ᵐ[P] fun _ ↦ X ⊥ := by
  refine TauCeti.indist_of_ae_continuous hc (Eventually.of_forall fun _ ↦ continuous_const)
    fun t ↦ ?_
  -- Every localized martingale is constant in time.
  have hstage (n : ℕ) :
      stopIndicator (hX.localSeq n) X t =ᵐ[P] stopIndicator (hX.localSeq n) X ⊥ :=
    (hX.stopIndicator_localSeq n).ae_eq_of_boundedVariationOn bot_le
      ((isStable_iff_stopIndicator.1 (ℱ.isStable_ae_continuous P) X hc _
        (hX.isLocalizingSequence_localSeq.isStoppingTime n)).mono fun _ h ↦ h.continuousOn)
      (hgap.mono fun ω h a _ b _ hab ↦ stopIndicator_eq_of_covBy hab (h a b hab) _)
      ((hv t).mono fun ω h ↦ h.stopIndicator (Icc_bot (a := t) ▸ IsLowerSet.Iic t) _)
  filter_upwards [ae_all_iff.2 hstage, hX.ae_tendsto_stopIndicator_localSeq t,
    hX.ae_tendsto_stopIndicator_localSeq ⊥] with ω h ht h₀
  exact tendsto_nhds_unique ht (h₀.congr fun n ↦ (h n).symm)

/-- A martingale with paths of finite variation without jumps is indistinguishable from its initial
value. See `ProbabilityTheory.Locally.indist_initial_of_boundedVariationOn` for local martingales
and for the meaning of the hypotheses. -/
theorem MeasureTheory.Martingale.indist_initial_of_boundedVariationOn
    (hX : Martingale X ℱ P) (hc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hgap : ∀ᵐ ω ∂P, ∀ a b, a ⋖ b → X a ω = X b ω)
    (hv : ∀ t, ∀ᵐ ω ∂P, BoundedVariationOn (X · ω) (Icc ⊥ t)) :
    X ≡ᵐ[P] fun _ ↦ X ⊥ :=
  (Locally.of_prop hX).indist_initial_of_boundedVariationOn hc hgap hv
