/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticOrder.IncreasingConvex
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Order.PartialSups
import TauCeti.Analysis.Convex.Distance
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.StopLoss

/-!
# The convex order

For laws `μ, ν` on `ℝ` with finite first moment, `μ` is below `ν` in the convex order,
`TauCeti.ConvexOrderLE μ ν`, when `∫ φ dμ ≤ ∫ φ dν` for every convex `φ : ℝ → ℝ` integrable under
both. It compares laws with the same mean by their spread, and the Dirac mass at the mean is the
least law with that mean.

The main result is the stop-loss characterisation `TauCeti.convexOrderLE_iff_stopLoss`: for
probability measures, the order holds exactly when both laws have finite first moment, the same
mean, and ordered stop-loss transforms, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. One
direction tests the order with `x`, `-x` and the convex functions `x ↦ (x - t)⁺`; the other is
`ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`, which approximates a convex function
by maxima of its tangent lines.

A closed convex set that carries the larger law carries the smaller one, if the latter is finite
(`TauCeti.ConvexOrderLE.ae_mem_of_isClosed_of_convex`): test the order with the distance to the set.

Integrability under the larger law suffices to test the order. Let `μ ≤cx ν` be finite measures, `ν`
concentrated on a closed set `s`, and `φ` convex and lower semicontinuous on `s`. Then `φ` is a
supremum of countably many affine functions on `s`, and Fatou's lemma transfers integrability and
the inequality of the means from `ν` to `μ`
(`TauCeti.ConvexOrderLE.integrable_and_integral_le_of_convexOn`). The case `s = ℝ` is the strong
form `TauCeti.ConvexOrderLE.integrable_and_integral_le` of the order.

The convex order is the increasing convex order between laws with the same mean
(`TauCeti.convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq`). With equal means the
lower quantile integral `∫ u in Ioo 0 p, μ.quantile u` is the mean less the upper one
(`MeasureTheory.Measure.setIntegral_quantile_add_setIntegral_quantile_eq_integral`), so the upper
quantile form of the increasing convex order turns into the lower quantile form
`TauCeti.convexOrderLE_iff_quantile`. Since the means of a convolution add up
(`MeasureTheory.Measure.integral_id_conv`), the closure of the increasing convex order under
convolution gives that of the convex order, `TauCeti.ConvexOrderLE.conv`.

## Main results

* `TauCeti.ConvexOrderLE`: the convex order.
* `TauCeti.convexOrderLE_iff_stopLoss`: the stop-loss characterisation.
* `TauCeti.convexOrderLE_iff_integral_abs_sub_le`: the absolute-deviation form, with
  `∫ |x - t| dμ ≤ ∫ |x - t| dν` for every `t` in place of the stop-loss transforms.
* `TauCeti.convexOrderLE_iff_quantile`: the lower quantile integral form,
  `∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u` for every level `p ∈ [0, 1]`.
* `TauCeti.ConvexOrderLE.integrable_and_integral_le`: the strong form.
* `TauCeti.ConvexOrderLE.ae_mem_of_isClosed_of_convex`: a closed convex set carrying the larger law
  carries the smaller one.
* `TauCeti.ConvexOrderLE.integrable_and_integral_le_of_convexOn`: if the larger law is concentrated
  on a closed set, the strong form holds for functions that are convex and lower semicontinuous on
  that set only.
* `TauCeti.ConvexOrderLE.increasingConvexOrderLE`: the convex order implies the increasing convex
  order, and `TauCeti.convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq` characterises
  it as the increasing convex order with equal means.
* `TauCeti.convexOrderLE_refl`, `TauCeti.ConvexOrderLE.trans`, `TauCeti.ConvexOrderLE.antisymm`:
  the convex order is a partial order on probability measures with finite first moment.
* `TauCeti.ConvexOrderLE.conv`: the convex order is closed under convolution.
* `TauCeti.convexOrderLE_dirac_iff`: the Dirac mass at `m` is below exactly the laws with finite
  first moment and mean `m`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (3.A.1), p. 109,
  Theorem 3.A.1, p. 110, Theorem 3.A.2, p. 111, Theorem 3.A.5, p. 112, and Theorem 3.A.12(d),
  p. 120.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

/-- The convex order `μ ≤cx ν` between laws with finite first moment: every convex `φ` integrable
under both laws has `∫ φ dμ ≤ ∫ φ dν`. -/
def ConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
      ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the convex order. -/
theorem convexOrderLE_def : ConvexOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  Iff.rfl

/-- The left law in the convex order has finite first moment. -/
theorem ConvexOrderLE.integrable_left (h : ConvexOrderLE μ ν) : Integrable id μ :=
  h.1

/-- The right law in the convex order has finite first moment. -/
theorem ConvexOrderLE.integrable_right (h : ConvexOrderLE μ ν) : Integrable id ν :=
  h.2.1

/-- The comparison of expectations of a convex function defining the convex order. -/
theorem ConvexOrderLE.integral_le (h : ConvexOrderLE μ ν) {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hφμ : Integrable φ μ) (hφν : Integrable φ ν) :
    ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.2.2 φ hconv hφμ hφν

/-- **Supports in the convex order.** Let `μ ≤cx ν` with `μ` finite. If `ν` is concentrated on a
closed convex set `s`, then so is `μ`. For `s = ∅` this says that `μ = 0` if `ν = 0`. -/
theorem ConvexOrderLE.ae_mem_of_isClosed_of_convex [IsFiniteMeasure μ] (h : ConvexOrderLE μ ν)
    {s : Set ℝ} (hs : IsClosed s) (hsc : Convex ℝ s) (hνs : ∀ᵐ x ∂ν, x ∈ s) : ∀ᵐ x ∂μ, x ∈ s := by
  -- This generalizes the lemma of the same name in Tau Ceti PR #73372, which is for two probability
  -- measures and also tests the order with the distance to `s`. Here only `μ` has to be finite.
  -- A nonnegative convex function that vanishes `ν`-a.e. also vanishes `μ`-a.e.
  have key {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (h0 : 0 ≤ φ) (hφμ : Integrable φ μ)
      (hφν : φ =ᵐ[ν] 0) : φ =ᵐ[μ] 0 := by
    have h1 := h.integral_le hφ hφμ ((integrable_zero ℝ ℝ ν).congr hφν.symm)
    rw [integral_eq_zero_of_ae hφν] at h1
    exact (integral_eq_zero_iff_of_nonneg h0 hφμ).1 (h1.antisymm (integral_nonneg h0))
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact (key (convexOn_const 1 convex_univ) (fun _ ↦ zero_le_one) (integrable_const 1)
      (hνs.mono fun _ hx ↦ hx.elim)).mono fun _ hx ↦ (one_ne_zero hx).elim
  -- Apply this to the distance to `s`, which is at most the distance to `y`.
  have hint : Integrable (fun x ↦ Metric.infDist x s) μ := by
    refine (h.integrable_left.sub (integrable_const y)).mono
      (Metric.continuous_infDist_pt s).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simpa only [Real.norm_of_nonneg Metric.infDist_nonneg, Pi.sub_apply, id_eq, dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (x := x) hy
  exact (key hsc.convexOn_infDist (fun _ ↦ Metric.infDist_nonneg) hint
    (hνs.mono fun _ hx ↦ Metric.infDist_zero_of_mem hx)).mono
      fun _ hx ↦ (hs.mem_iff_infDist_zero ⟨y, hy⟩).2 hx

/-- **The convex order tested on a closed set.** Let `μ ≤cx ν` be finite measures with `ν`
concentrated on a closed set `s`, and let `φ` be convex and lower semicontinuous on `s`. If `φ` is
integrable under `ν`, then it is integrable under `μ`, and `∫ φ dμ ≤ ∫ φ dν`. No convex extension of
`φ` to the line is required: for `s = [0, ∞)` the function `x ↦ -√x` is admissible. -/
theorem ConvexOrderLE.integrable_and_integral_le_of_convexOn [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ConvexOrderLE μ ν) {s : Set ℝ} (hs : IsClosed s)
    (hνs : ∀ᵐ x ∂ν, x ∈ s) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) (hφc : LowerSemicontinuousOn φ s)
    (hφν : Integrable φ ν) :
    Integrable φ μ ∧ ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  -- On `s` the function `φ` is the supremum of countably many affine functions `g i`.
  obtain ⟨l, c, hle, hsup⟩ := hφ.real_sSup_of_nat_affine_eq hs hφc
  let g (i : ℕ) (x : ℝ) : ℝ := l i x + c i
  have hgsup {x : ℝ} (hx : x ∈ s) : ⨆ i, g i x = φ x := by
    simpa [g] using congrFun hsup ⟨x, hx⟩
  have hconv (N : ℕ) : ConvexOn ℝ univ (partialSups g N) := by
    have hg (i : ℕ) : ConvexOn ℝ univ (g i) :=
      ((l i).toLinearMap.convexOn convex_univ).add_const (c i)
    induction N with
    | zero => simpa using hg 0
    | succ N ih => simpa only [partialSups_add_one] using ih.sup (hg (N + 1))
  have hint {m : Measure ℝ} [IsFiniteMeasure m] (hm : Integrable id m) (N : ℕ) :
      Integrable (partialSups g N) m := by
    have hg (i : ℕ) : Integrable (g i) m := ((l i).integrable_comp hm).add (integrable_const (c i))
    exact memLp_one_iff_integrable.1 (MemLp.partialSups fun i _ ↦ memLp_one_iff_integrable.2 (hg i))
  -- The partial suprema are at most `φ`, so their means under `μ` are at most `∫ φ dν`.
  have hD (N : ℕ) : ∫ x, partialSups g N x ∂μ ≤ ∫ x, φ x ∂ν := by
    refine (h.integral_le (hconv N) (hint h.integrable_left N) (hint h.integrable_right N)).trans
      (integral_mono_ae (hint h.integrable_right N) hφν (hνs.mono fun x hx ↦ ?_))
    rw [Pi.partialSups_apply]
    exact partialSups_le _ _ _ fun i _ ↦ hle i ⟨x, hx⟩
  -- Apply Fatou's lemma to the nonnegative functions `partialSups g N - g 0`.
  have h0 : Integrable (g 0) μ := by simpa using hint h.integrable_left 0
  have hF (N : ℕ) : Integrable (fun x ↦ partialSups g N x - g 0 x) μ :=
    (hint h.integrable_left N).sub h0
  have hF₀ (N : ℕ) : 0 ≤ᵐ[μ] fun x ↦ partialSups g N x - g 0 x :=
    .of_forall fun x ↦ sub_nonneg.2 (le_partialSups_of_le g N.zero_le x)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun N ↦ partialSups g N x - g 0 x) atTop (𝓝 (φ x - g 0 x)) := by
    filter_upwards [h.ae_mem_of_isClosed_of_convex hs hφ.1 hνs] with x hx
    have hbdd : BddAbove (range fun i ↦ g i x) := ⟨φ x, forall_mem_range.2 fun i ↦ hle i ⟨x, hx⟩⟩
    have h1 := tendsto_atTop_ciSup (partialSups fun i ↦ g i x).monotone
      (bddAbove_range_partialSups.2 hbdd)
    rw [ciSup_partialSups_eq hbdd, hgsup hx] at h1
    simpa only [Pi.partialSups_apply] using h1.sub_const (g 0 x)
  have hD' (N : ℕ) : ∫ x, (partialSups g N x - g 0 x) ∂μ ≤ ∫ x, φ x ∂ν - ∫ x, g 0 x ∂μ :=
    (integral_sub (hint h.integrable_left N) h0).trans_le (sub_le_sub_right (hD N) _)
  have hφμ : Integrable φ μ := by
    simpa only [Pi.add_def, sub_add_cancel] using (integrable_of_tendsto_of_integral_le
      (.of_forall hF) (.of_forall hF₀) hlim (Frequently.of_forall hD')).add h0
  have h2 := integral_le_of_tendsto_of_integral_le (.of_forall hF) (.of_forall hF₀) hlim
    (Frequently.of_forall hD')
  rw [integral_sub hφμ h0] at h2
  exact ⟨hφμ, by linarith⟩

/-- Laws in the convex order have the same mean. -/
theorem ConvexOrderLE.integral_id_eq (h : ConvexOrderLE μ ν) : ∫ x, x ∂μ = ∫ x, x ∂ν := by
  refine le_antisymm (h.integral_le (convexOn_id convex_univ) h.integrable_left
    h.integrable_right) ?_
  have := h.integral_le (φ := fun x ↦ -x) (concaveOn_id convex_univ).neg h.integrable_left.neg
    h.integrable_right.neg
  rw [integral_neg, integral_neg] at this
  linarith

/-- The convex order implies the increasing convex order. -/
theorem ConvexOrderLE.increasingConvexOrderLE (h : ConvexOrderLE μ ν) :
    IncreasingConvexOrderLE μ ν :=
  increasingConvexOrderLE_def.2
    ⟨h.integrable_left, h.integrable_right, fun _ _ hconv ↦ h.integral_le hconv⟩

/-- The convex order orders the stop-loss transforms `∫ (x - t)⁺`, when the larger law is a
finite measure. -/
theorem ConvexOrderLE.integral_max_sub_zero_le [IsFiniteMeasure ν] (h : ConvexOrderLE μ ν)
    (t : ℝ) : ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν :=
  h.increasingConvexOrderLE.integral_max_sub_zero_le t

/-- The convex order is reflexive on laws with finite first moment. -/
theorem convexOrderLE_refl (hμ : Integrable id μ) : ConvexOrderLE μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ ↦ le_rfl⟩

/-- **Stop-loss characterisation of the convex order.** Probability measures on `ℝ` are in the
convex order exactly when both have finite first moment, their means agree, and their stop-loss
transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. -/
theorem convexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_id_eq,
    h.integral_max_sub_zero_le⟩, ?_⟩
  rintro ⟨hμ, hν, hmean, hstop⟩
  exact ⟨hμ, hν, fun φ hconv hφμ hφν ↦
    hconv.integral_le_integral_of_integral_max_sub_zero_le hμ hν hstop
      (fun _ ↦ (congrArg _ hmean).le) hφμ hφν⟩

/-- The convex order is the increasing convex order between laws with the same mean. -/
theorem convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ IncreasingConvexOrderLE μ ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν := by
  rw [convexOrderLE_iff_stopLoss, increasingConvexOrderLE_iff_stopLoss]
  tauto

/-- **Lower quantile integral characterisation of the convex order.** Probability measures on `ℝ`
are in the convex order exactly when both have finite first moment, their means agree, and their
lower quantile integrals are ordered the other way,
`∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u` for every level `p ∈ [0, 1]`: the
larger law puts more weight on its lower tail. -/
theorem convexOrderLE_iff_quantile [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ p ∈ Icc (0 : ℝ) 1, ∫ u in Ioo 0 p, ν.quantile u ≤ ∫ u in Ioo 0 p, μ.quantile u := by
  rw [convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq,
    increasingConvexOrderLE_iff_quantile]
  -- The lower quantile integral at `p` is the mean less the upper one.
  open Measure in
  constructor
  · rintro ⟨⟨hμ, hν, hq⟩, hmean⟩
    refine ⟨hμ, hν, hmean, fun p hp ↦ ?_⟩
    linarith [hq p hp, setIntegral_quantile_add_setIntegral_quantile_eq_integral hμ p,
      setIntegral_quantile_add_setIntegral_quantile_eq_integral hν p]
  · rintro ⟨hμ, hν, hmean, hq⟩
    refine ⟨⟨hμ, hν, fun p hp ↦ ?_⟩, hmean⟩
    linarith [hq p hp, setIntegral_quantile_add_setIntegral_quantile_eq_integral hμ p,
      setIntegral_quantile_add_setIntegral_quantile_eq_integral hν p]

/-- **The strong form of the convex order.** If `μ ≤cx ν` are finite measures, a convex function `φ`
integrable under `ν` is integrable under `μ`, and `∫ φ dμ ≤ ∫ φ dν`. -/
theorem ConvexOrderLE.integrable_and_integral_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ConvexOrderLE μ ν) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (hφν : Integrable φ ν) :
    Integrable φ μ ∧ ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.integrable_and_integral_le_of_convexOn isClosed_univ (by simp) hφ
    (ConvexOn.continuousOn isOpen_univ hφ).lowerSemicontinuousOn hφν

/-- The convex order is transitive on probability measures. -/
theorem ConvexOrderLE.trans [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    [IsProbabilityMeasure ρ] (h₁ : ConvexOrderLE μ ν) (h₂ : ConvexOrderLE ν ρ) :
    ConvexOrderLE μ ρ :=
  convexOrderLE_iff_stopLoss.2 ⟨h₁.integrable_left, h₂.integrable_right,
    h₁.integral_id_eq.trans h₂.integral_id_eq, fun t ↦
      (h₁.integral_max_sub_zero_le t).trans (h₂.integral_max_sub_zero_le t)⟩

/-- The convex order is antisymmetric on probability measures. -/
theorem ConvexOrderLE.antisymm [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h₁ : ConvexOrderLE μ ν) (h₂ : ConvexOrderLE ν μ) : μ = ν :=
  h₁.increasingConvexOrderLE.antisymm h₂.increasingConvexOrderLE

/-- **Closure of the convex order under convolution.** If `μ₁ ≤cx ν₁` and `μ₂ ≤cx ν₂` for
probability measures, then `μ₁ ∗ μ₂ ≤cx ν₁ ∗ ν₂`: sums of independent variables are ordered when
the summands are. -/
theorem ConvexOrderLE.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂]
    (h₁ : ConvexOrderLE μ₁ ν₁) (h₂ : ConvexOrderLE μ₂ ν₂) : ConvexOrderLE (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) :=
  convexOrderLE_iff_increasingConvexOrderLE_and_integral_id_eq.2
    ⟨h₁.increasingConvexOrderLE.conv h₂.increasingConvexOrderLE, by
      rw [Measure.integral_id_conv h₁.integrable_left h₂.integrable_left,
        Measure.integral_id_conv h₁.integrable_right h₂.integrable_right, h₁.integral_id_eq,
        h₂.integral_id_eq]⟩

/-- **Absolute-deviation form of the convex order.** Probability measures on `ℝ` are in the
convex order exactly when both have finite first moment, their means agree, and
`∫ |x - t| dμ ≤ ∫ |x - t| dν` for every `t`. -/
theorem convexOrderLE_iff_integral_abs_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧ ∫ x, x ∂μ = ∫ x, x ∂ν ∧
      ∀ t : ℝ, ∫ x, |x - t| ∂μ ≤ ∫ x, |x - t| ∂ν := by
  rw [convexOrderLE_iff_stopLoss]
  refine and_congr_right fun hμ ↦ and_congr_right fun hν ↦ and_congr_right fun hmean ↦
    forall_congr' fun t ↦ ?_
  rw [integral_abs_sub_eq hμ, integral_abs_sub_eq hν, hmean]
  constructor <;> intro h <;> linarith

/-- **The Dirac mass at the mean is the least law with that mean.** The Dirac mass at `m` is below
a probability measure `μ` in the convex order exactly when `μ` has finite first moment and mean
`m`; the inequality is Jensen's. -/
theorem convexOrderLE_dirac_iff [IsProbabilityMeasure μ] {m : ℝ} :
    ConvexOrderLE (Measure.dirac m) μ ↔ Integrable id μ ∧ ∫ x, x ∂μ = m := by
  refine ⟨fun h ↦ ⟨h.integrable_right, by simpa using h.integral_id_eq.symm⟩, ?_⟩
  rintro ⟨hμ, rfl⟩
  refine ⟨integrable_dirac eNorm_lt_top, hμ, fun φ hφ _ hφμ ↦ ?_⟩
  rw [integral_dirac]
  exact hφ.map_integral_le (ConvexOn.continuousOn isOpen_univ hφ)
    isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hμ hφμ

end TauCeti
