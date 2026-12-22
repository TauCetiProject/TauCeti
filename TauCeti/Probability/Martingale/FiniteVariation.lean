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

/-!
# Local martingales of finite variation without jumps are constant

A local martingale whose paths have finite variation and no jumps is indistinguishable from its
initial value (`ProbabilityTheory.Locally.indist_initial_of_boundedVariationOn`). This is the
rigidity result behind the uniqueness of the decomposition of a process into a local martingale and
a process of finite variation, when both have no jumps. On a single interval, a martingale whose
paths there have bounded variation and no jumps has equal values at the two ends, almost surely
(`MeasureTheory.Martingale.ae_eq_of_boundedVariationOn`).

The time index is a linear order with a second-countable order topology and compact closed
intervals, such as `ℝ≥0`, `[0, T]` or `ℕ`. The values are in a Banach space. No condition is
imposed on the filtration, and no moment or deterministic bound on the martingale or on its
variation.

## Paths without jumps

The jump of a càdlàg path at a time `b` is the difference between its value at `b` and its left
limit there, or its value at `a` if `b` covers `a` (`a ⋖ b`). Hence a path has no jumps if and only
if it is continuous and `f a = f b` whenever `a ⋖ b`, and these are the two hypotheses of the
theorems. The second one holds trivially on a densely ordered index such as `ℝ≥0`, by `not_covBy`.
It cannot be omitted: on `ℕ` every path is continuous and of finite variation on bounded intervals.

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
  [SecondCountableTopology ι] [CompactIccSpace ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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
  refine hM.ae_eq_of_tendstoInMeasure_sum_norm_sq hu hu₀ (n := fun k ↦ k + 1) huT ?_ ?_
  · refine tendstoInMeasure_of_tendsto_ae (fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((hMm (u k (i + 1))).sub (hMm (u k i))).norm.pow 2) ?_
    filter_upwards [hc, hgap, hv] with ω hc hgap hv
    simpa only [dist_eq_norm, Pi.zero_apply] using hv.tendsto_sum_dist_sq_of_grid hc hgap
      (fun k ↦ (hu k).monotoneOn _) (fun k i _ ↦ hmem k i) hdense
  · filter_upwards [hv] with ω hv
    exact ⟨_, Eventually.of_forall fun k i _ ↦
      (dist_eq_norm _ _).symm.trans_le (hv.dist_le (hmem k i) (left_mem_Icc.2 hST))⟩

end MeasureTheory.Martingale

section StopIndicator

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [Zero E] {X : ι → Ω → E} {ω : Ω}

/-- A path of `stopIndicator τ X` is zero, or the path of `X`, or the path of `X` stopped at a
time. -/
private theorem stopIndicator_path_cases (τ : Ω → WithTop ι) (X : ι → Ω → E) (ω : Ω) :
    (stopIndicator τ X · ω) = (fun _ ↦ 0) ∨ (stopIndicator τ X · ω) = (X · ω) ∨
      ∃ s, (stopIndicator τ X · ω) = fun t ↦ X (min t s) ω := by
  by_cases h : ⊥ < τ ω
  · right
    cases hτ : τ ω with
    | top => exact .inl <| funext fun t ↦ stopIndicator_apply_of_lt (hτ ▸ WithTop.coe_lt_top t)
    | coe s =>
      refine .inr ⟨s, funext fun t ↦ ?_⟩
      simp only [stopIndicator_apply, ite_eq_left h]
      rw [hτ, ← WithTop.coe_min, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  · exact .inl <| funext fun t ↦ stopIndicator_apply_of_eq_bot (not_bot_lt_iff.1 h)

/-- If the path of `X` has equal values at the ends of every gap, then so does the path of
`stopIndicator τ X`. -/
private theorem stopIndicator_eq_of_covBy (h : ∀ a b, a ⋖ b → X a ω = X b ω) (τ : Ω → WithTop ι)
    {a b : ι} (hab : a ⋖ b) : stopIndicator τ X a ω = stopIndicator τ X b ω := by
  rcases stopIndicator_path_cases τ X ω with hs | hs | ⟨s, hs⟩
  · exact (congrFun hs a).trans (congrFun hs b).symm
  · exact (congrFun hs a).trans ((h a b hab).trans (congrFun hs b).symm)
  · refine (congrFun hs a).trans (Eq.trans ?_ (congrFun hs b).symm)
    rcases lt_or_ge a s with has | hsa
    · simp only [min_eq_left has.le, min_eq_left (hab.ge_of_gt has), h a b hab]
    · simp only [min_eq_right hsa, min_eq_right (hsa.trans hab.le)]

/-- If the path of `X` has bounded variation on `[⊥, t]`, then so does the path of
`stopIndicator τ X`. -/
private theorem boundedVariationOn_stopIndicator [PseudoEMetricSpace E] {t : ι}
    (h : BoundedVariationOn (X · ω) (Icc ⊥ t)) (τ : Ω → WithTop ι) :
    BoundedVariationOn (stopIndicator τ X · ω) (Icc ⊥ t) := by
  rcases stopIndicator_path_cases τ X ω with hs | hs | ⟨s, hs⟩ <;> rw [hs]
  · exact (eVariationOn.constant_on (subsingleton_singleton.anti
      (image_subset_iff.2 fun _ _ ↦ rfl))).trans_ne ENNReal.zero_ne_top
  · exact h
  · exact ne_top_of_le_ne_top h (eVariationOn.comp_le_of_monotoneOn (X · ω) (min · s)
      (fun _ _ _ _ hab ↦ min_le_min_right s hab) fun _ ha ↦ ⟨bot_le, (min_le_left _ _).trans ha.2⟩)

end StopIndicator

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
      (hgap.mono fun ω h a _ b _ hab ↦ stopIndicator_eq_of_covBy h _ hab)
      ((hv t).mono fun ω h ↦ boundedVariationOn_stopIndicator h _)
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
