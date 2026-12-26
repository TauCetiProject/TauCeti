/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Basic
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftStep.Function

/-!
# Riemann–Stieltjes sums of càdlàg integrands

Let `μ` be a vector measure of finite variation on an interval `(a, b]` of a linear order, `f` a
function bounded on `[a, b)` which has left values on `(a, b]`, and `B` a continuous bilinear map.
This file proves that the left-endpoint sums `∑ i, B (f (u i)) (μ (u i, u (i + 1)])` over finer and
finer grids `a = u 0 ≤ ⋯ ≤ u N = b` converge to `∫ᵛ s in (a, b], f s⁻ ∂[B; μ]`, the integral of the
left values of `f`. If the closed intervals of the order are compact, then this applies to every
càdlàg function `f`, since `f` is then bounded on `[a, b]`. If `μ` is the Stieltjes measure of a
right-continuous function `g` of bounded variation, these are the sums
`∑ i, B (f (u i)) (g (u (i + 1)) - g (u i))`.

For a continuous integrand and arbitrary tags, see `BoundedVariationOn.tendsto_sum_tagged_sub`. If
`f` and `μ` have a common jump, then the limit can depend on the tags, and left endpoints give the
left value `f s⁻` in place of `f s`.

## Main results

* `MeasureTheory.VectorMeasure.integrableOn_Ioc_of_tendsto_coe_Iio_atTop`: the left values of a
  bounded function are integrable against `μ` on `(a, b]`, if the index has a second-countable order
  topology.
* `MeasureTheory.VectorMeasure.tendsto_sum_left_Ioc`: convergence of the left-endpoint sums for a
  bounded integrand which has left values, along a countably generated filter. The topology of the
  index need not be second countable.
* `IsCadlag.integrableOn_Ioc_of_tendsto_coe_Iio_atTop`, `IsCadlag.tendsto_sum_left_Ioc`: the case
  of a càdlàg integrand, on an order whose closed intervals are compact, with the same countability
  assumptions. The compactness is also assumed in the results below, and so is a second-countable
  order topology.
* `IsCadlag.tendsto_sum_left_sub_stieltjesMeasure`: Riemann–Stieltjes sums against a
  right-continuous function of bounded variation, on an index which may have gaps. On a densely
  ordered index, `IsCadlag.tendsto_sum_left_sub_vectorMeasure` states it with left limits and
  Mathlib's `BoundedVariationOn.vectorMeasure`.
* `IsCadlag.tendsto_setIntegral_stieltjesMeasure_of_tendsto_eVariationOn`: convergence of the
  integrals of the left values when the integrators converge in variation, on an index which may
  have gaps. On a densely ordered index,
  `IsCadlag.tendsto_setIntegral_leftLim_vectorMeasure_of_tendsto_eVariationOn` only needs the
  variation on `(a, b]`.
* `IsCadlag.tendsto_sum_left_sub_smul`: Riemann–Stieltjes sums against a monotone right-continuous
  real function, on an index which may have gaps.

## Conventions

On an order with gaps, such as `ℕ`, the left value of `f` at `s` is the value of `f` at the
predecessor of `s` when there is one, and the left limit of `f` at `s` otherwise. Both are the limit
of `f` along `atTop` on `Iio s`, and the statements take a function `f'` with
`Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))` for `s ∈ (a, b]`. On a densely ordered index, this
is `Function.leftLim f`. The grids become fine in the sense that every interval `[c, d)` with
`a ≤ c < d ≤ b` eventually contains a grid point. For the convergence of the sums, the grids are
indexed along a countably generated filter, for instance `atTop` on `ℕ`, because the proof uses
dominated convergence. The pointwise convergence of the step functions
(`TauCeti.tendsto_sum_indicator_Ioc`) holds along every filter.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*, North-Holland, 1982,
  Chapter VIII.
* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Chapter I,
  finite-variation integration.

## Provenance

The convergence of the sums, the integrability of the left values and the convergence of the
integrals when the integrators converge in variation follow the brownian-motion project
(<https://github.com/RemyDegenne/brownian-motion>), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/SecondOrder.lean`, declarations
`tendsto_sum_sub_leftStep_partitionIic_stieltjesIntegral`,
`integrable_sub_jump_stieltjesMeasureIic` and `tendsto_stieltjesIntegral_of_tendsto_eVariationOn`.
General vector measures and grids, and the proof of integrability by left-continuity, are new.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {κ X E F G : Type*} [LinearOrder X] {f f' : X → E} {a b : X}
  {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X}

variable [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]

namespace MeasureTheory

variable [OpensMeasurableSpace X] [NormedAddCommGroup F]

namespace VectorMeasure

variable {μ : VectorMeasure X F}

/-- On an index with a second-countable order topology, the left values `f'` of a function `f`
bounded on `[a, b)` are integrable on `(a, b]` against every vector measure of finite variation on
`(a, b]`. -/
theorem integrableOn_Ioc_of_tendsto_coe_Iio_atTop [OrderTopology X] [SecondCountableTopology X]
    {C : ℝ} (hμ : μ.variation (Ioc a b) ≠ ∞) (hC : ∀ s ∈ Ico a b, ‖f s‖ ≤ C)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    μ.IntegrableOn f' (Ioc a b) := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable, variation_restrict measurableSet_Ioc]
  refine MeasureTheory.IntegrableOn.of_bound hμ.lt_top ((aestronglyMeasurable_indicator_iff
    measurableSet_Ioc).1 (TauCeti.isLeftContinuous_indicator_Ioc
      hf').stronglyMeasurable.aestronglyMeasurable) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact TauCeti.norm_le_of_tendsto_coe_Iio_atTop hC hs (hf' s hs)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G]

/-- The integral on `(a, b]` of the step function equal to `f (u i)` on the cell
`(u i, u (i + 1)]` of a grid of `[a, b]`. -/
private theorem setIntegral_sum_indicator_Ioc [ClosedIicTopology X]
    [IsFiniteMeasure (μ.restrict (Ioc a b)).variation] (B : E →L[ℝ] F →L[ℝ] G)
    {n : ℕ} {v : ℕ → X} (hv : MonotoneOn v (Iic n)) (h0 : v 0 = a) (hn : v n = b) :
    ∫ᵛ s in Ioc a b, ∑ i ∈ Finset.range n,
      (Ioc (v i) (v (i + 1))).indicator (fun _ ↦ f (v i)) s ∂[B; μ] =
      ∑ i ∈ Finset.range n, B (f (v i)) (μ (Ioc (v i) (v (i + 1)))) := by
  rw [integral_finsetSum _ fun i _ ↦
    MeasureTheory.Integrable.indicator (integrable_const (f (v i))) measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin := Finset.mem_range.1 hi
  have hsub : Ioc (v i) (v (i + 1)) ⊆ Ioc a b := Ioc_subset_Ioc
    (hv.mem_Icc_of_map_zero_of_map_last h0 hn hin.le).1
    (hv.mem_Icc_of_map_zero_of_map_last h0 hn hin).2
  rw [integral_indicator_const _ measurableSet_Ioc,
    restrict_eq_self _ measurableSet_Ioc measurableSet_Ioc hsub]

/-- **Convergence of left-endpoint Riemann–Stieltjes sums.** Let `μ` be a vector measure of finite
variation on `(a, b]` and let `f` be bounded on `[a, b)`, with left values `f'` on `(a, b]`. If the
grids `u k` of `[a, b]` become fine along a countably generated filter, then the sums
`∑ i, B (f (u k i)) (μ (u k i, u k (i + 1)])` converge to the integral of `f'` on `(a, b]`. -/
theorem tendsto_sum_left_Ioc [ClosedIicTopology X] [l.IsCountablyGenerated] {C : ℝ}
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hC : ∀ s ∈ Ico a b, ‖f s‖ ≤ C)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), B (f (u k i)) (μ (Ioc (u k i) (u k (i + 1))))) l
      (𝓝 (∫ᵛ s in Ioc a b, f' s ∂[B; μ])) := by
  have hfin : IsFiniteMeasure (μ.restrict (Ioc a b)).variation := by
    rw [variation_restrict measurableSet_Ioc]
    exact isFiniteMeasure_restrict.2 hμ
  have hmem : ∀ᵐ s ∂(μ.restrict (Ioc a b)).variation, s ∈ Ioc a b := by
    rw [variation_restrict measurableSet_Ioc]
    exact ae_restrict_mem measurableSet_Ioc
  simp_rw [← fun k ↦ setIntegral_sum_indicator_Ioc (μ := μ) (f := f) B (hu k) (h0 k) (hN k)]
  refine tendsto_integral_filter_of_norm_le_const (.of_forall fun k ↦
    (Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
      stronglyMeasurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    ⟨C, .of_forall fun k ↦ ?_⟩ ?_
  · filter_upwards [hmem] with s hs
    obtain ⟨i, hiN, hi, hsum⟩ := (hu k).exists_mem_Ioc_sum_indicator_eq
      (fun i ↦ f (u k i)) (t := s) (by rwa [h0, hN])
    rw [hsum]
    exact hC _ ⟨((hu k).mem_Icc_of_map_zero_of_map_last (h0 k) (hN k) hiN.le).1, hi.1.trans_le hs.2⟩
  · filter_upwards [hmem] with s hs
    exact TauCeti.tendsto_sum_indicator_Ioc hu h0 hN hfine hs (hf' s hs)

end VectorMeasure

end MeasureTheory

namespace IsCadlag

variable [CompactIccSpace X]

section OpensMeasurableSpace

variable [OpensMeasurableSpace X]

/-- On an index with a second-countable order topology whose closed intervals are compact, the left
values `f'` of a càdlàg function are integrable on `(a, b]` against every vector measure of finite
variation on `(a, b]`. -/
theorem integrableOn_Ioc_of_tendsto_coe_Iio_atTop [OrderTopology X] [SecondCountableTopology X]
    [NormedAddCommGroup F] {μ : VectorMeasure X F} (hf : IsCadlag f)
    (hμ : μ.variation (Ioc a b) ≠ ∞)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    μ.IntegrableOn f' (Ioc a b) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le_of_isCompact (isCompact_Icc (a := a) (b := b))
  exact VectorMeasure.integrableOn_Ioc_of_tendsto_coe_Iio_atTop hμ
    (fun s hs ↦ hC s (Ico_subset_Icc_self hs)) hf'

variable [NormedSpace ℝ E]

/-- **Convergence of left-endpoint Riemann–Stieltjes sums of a càdlàg function.** Assume that closed
intervals are compact. Let `μ` be a vector measure of finite variation on `(a, b]` and let `f` be
càdlàg, with left values `f'` on `(a, b]`. If the grids `u k` of `[a, b]` become fine along a
countably generated filter, then the sums `∑ i, B (f (u k i)) (μ (u k i, u k (i + 1)])` converge to
the integral of `f'` on `(a, b]`. -/
theorem tendsto_sum_left_Ioc [ClosedIicTopology X] [l.IsCountablyGenerated]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {μ : VectorMeasure X F} (hf : IsCadlag f) (hμ : μ.variation (Ioc a b) ≠ ∞)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), B (f (u k i)) (μ (Ioc (u k i) (u k (i + 1))))) l
      (𝓝 (∫ᵛ s in Ioc a b, f' s ∂[B; μ])) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le_of_isCompact (isCompact_Icc (a := a) (b := b))
  exact VectorMeasure.tendsto_sum_left_Ioc hμ (fun s hs ↦ hC s (Ico_subset_Icc_self hs)) hf' hu h0
    hN hfine B

end OpensMeasurableSpace

variable [OrderTopology X] [SecondCountableTopology X] [BorelSpace X] [NormedSpace ℝ E]

/-- **Riemann–Stieltjes sums against a function of bounded variation.** Assume that the index has a
second-countable order topology and that closed intervals are compact. Let `f` be càdlàg, with left
values `f'` on `(a, b]`, and let `g` have bounded variation and be right-continuous on `[a, b]`. If
the grids `u k` of `[a, b]` become fine along a countably generated filter, then the sums
`∑ i, B (f (u k i)) (g (u k (i + 1)) - g (u k i))` converge to the integral of `f'` on `(a, b]`
against the Stieltjes measure of `g`. The index may have gaps. -/
theorem tendsto_sum_left_sub_stieltjesMeasure [l.IsCountablyGenerated]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {g : X → F}
    (hf : IsCadlag f) (hg : BoundedVariationOn g univ)
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Ici x) x)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), B (f (u k i)) (g (u k (i + 1)) - g (u k i))) l
      (𝓝 (∫ᵛ s in Ioc a b, f' s ∂[B; hg.stieltjesMeasure])) := by
  refine (hf.tendsto_sum_left_Ioc (measure_ne_top hg.stieltjesMeasure.variation _) hf' hu h0 hN
    hfine B).congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN := Finset.mem_range.1 hi
  have hmem {j : ℕ} (hj : j ≤ N k) : u k j ∈ Icc a b :=
    (hu k).mem_Icc_of_map_zero_of_map_last (h0 k) (hN k) hj
  rw [hg.stieltjesMeasure_Ioc (hu k (mem_Iic.2 hiN.le) (mem_Iic.2 hiN) i.le_succ),
    (hgr _ (hmem hiN)).rightLim_eq, (hgr _ (hmem hiN.le)).rightLim_eq]

/-- **Riemann–Stieltjes sums against a function of bounded variation, on a dense order.** On a
densely ordered index with a second-countable order topology whose closed intervals are compact, let
`f` be càdlàg and let `g` have bounded variation and be right-continuous on `[a, b]`. If the grids
`u k` of `[a, b]` become fine along a countably generated filter, then the sums
`∑ i, B (f (u k i)) (g (u k (i + 1)) - g (u k i))` converge to the integral on `(a, b]` of the left
limits of `f` against the derivative vector measure of `g`. -/
theorem tendsto_sum_left_sub_vectorMeasure [l.IsCountablyGenerated] [DenselyOrdered X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {g : X → F}
    (hf : IsCadlag f) (hg : BoundedVariationOn g univ)
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Ici x) x)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), B (f (u k i)) (g (u k (i + 1)) - g (u k i))) l
      (𝓝 (∫ᵛ s in Ioc a b, f.leftLim s ∂[B; hg.vectorMeasure])) := by
  rw [← hg.stieltjesMeasure_eq_vectorMeasure]
  exact hf.tendsto_sum_left_sub_stieltjesMeasure hg hgr
    (fun s _ ↦ hf.tendsto_coe_Iio_atTop_leftLim (.of_dense s)) hu h0 hN hfine B

/-- **Stieltjes integrals of a càdlàg function against integrators converging in variation.** Assume
that the index has a second-countable order topology and that closed intervals are compact. Let `f`
be càdlàg, with left values `f'` on `(a, b]`, and let `h k` and `g` have bounded variation, with
`h k - g` eventually right-continuous at `b`. If the variation of `h k - g` on `[a, b]` tends to
`0`, then the integrals of `f'` on `(a, b]` against the Stieltjes measures of `h k` converge to the
integral against the Stieltjes measure of `g`. The index may have gaps. -/
theorem tendsto_setIntegral_stieltjesMeasure_of_tendsto_eVariationOn
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : κ → X → F} {g : X → F}
    (hf : IsCadlag f) (hg : BoundedVariationOn g univ) (hh : ∀ k, BoundedVariationOn (h k) univ)
    (hb : ∀ᶠ k in l, ContinuousWithinAt (h k - g) (Ici b) b)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hlim : Tendsto (fun k ↦ eVariationOn (h k - g) (Icc a b)) l (𝓝 0))
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∫ᵛ s in Ioc a b, f' s ∂[B; (hh k).stieltjesMeasure]) l
      (𝓝 (∫ᵛ s in Ioc a b, f' s ∂[B; hg.stieltjesMeasure])) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le_of_isCompact (isCompact_Icc (a := a) (b := b))
  exact hg.tendsto_setIntegral_stieltjesMeasure_of_tendsto_eVariationOn hh hb
    (fun s hs ↦ TauCeti.norm_le_of_tendsto_coe_Iio_atTop
      (fun x hx ↦ hC x (Ico_subset_Icc_self hx)) hs (hf' s hs))
    (hf.integrableOn_Ioc_of_tendsto_coe_Iio_atTop (measure_ne_top _ _) hf')
    (.of_forall fun k ↦ hf.integrableOn_Ioc_of_tendsto_coe_Iio_atTop (measure_ne_top _ _) hf')
    hlim B

/-- **Stieltjes integrals of a càdlàg function against integrators converging in variation, on a
dense order.** On a densely ordered index with a second-countable order topology whose closed
intervals are compact, let `f` be càdlàg, and let `h k` and `g` have bounded variation, with
`h k - g` eventually right-continuous at `b`. If the variation of `h k - g` on `(a, b]` tends to
`0`, then the integrals on `(a, b]` of the left limits of `f` against the derivative vector measures
of `h k` converge to the integral against the derivative vector measure of `g`. -/
theorem tendsto_setIntegral_leftLim_vectorMeasure_of_tendsto_eVariationOn [DenselyOrdered X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : κ → X → F} {g : X → F}
    (hf : IsCadlag f) (hg : BoundedVariationOn g univ) (hh : ∀ k, BoundedVariationOn (h k) univ)
    (hb : ∀ᶠ k in l, ContinuousWithinAt (h k - g) (Ici b) b)
    (hlim : Tendsto (fun k ↦ eVariationOn (h k - g) (Ioc a b)) l (𝓝 0))
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∫ᵛ s in Ioc a b, f.leftLim s ∂[B; (hh k).vectorMeasure]) l
      (𝓝 (∫ᵛ s in Ioc a b, f.leftLim s ∂[B; hg.vectorMeasure])) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le_of_isCompact (isCompact_Icc (a := a) (b := b))
  have hf' := fun s (_ : s ∈ Ioc a b) ↦ hf.tendsto_coe_Iio_atTop_leftLim (.of_dense s)
  exact hg.tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn hh hb
    (fun s hs ↦ TauCeti.norm_le_of_tendsto_coe_Iio_atTop
      (fun x hx ↦ hC x (Ico_subset_Icc_self hx)) hs (hf' s hs))
    (hf.integrableOn_Ioc_of_tendsto_coe_Iio_atTop (measure_ne_top _ _) hf')
    (.of_forall fun k ↦ hf.integrableOn_Ioc_of_tendsto_coe_Iio_atTop (measure_ne_top _ _) hf')
    hlim B

/-- **Riemann–Stieltjes sums against a monotone function.** Assume that the index has a
second-countable order topology and that closed intervals are compact. Let `f` be càdlàg, with left
values `f'` on `(a, b]`, and let `g` be monotone and right-continuous. If the grids `u k` of
`[a, b]` become fine along a countably generated filter, then the sums
`∑ i, (g (u k (i + 1)) - g (u k i)) • f (u k i)` converge to the integral of `f'` on `(a, b]`
against the Stieltjes measure of `g`. The index may have gaps. -/
theorem tendsto_sum_left_sub_smul [l.IsCountablyGenerated] [CompleteSpace E] {g : X → ℝ}
    (hf : IsCadlag f) (hg : Monotone g) (hgr : IsRightContinuous g)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), (g (u k (i + 1)) - g (u k i)) • f (u k i)) l
      (𝓝 (∫ s in Ioc a b, f' s ∂TauCeti.stieltjesMeasureOfMono g)) := by
  set m := (TauCeti.stieltjesMeasureOfMono g).restrict (Ioc a b) with hm
  have hfin : IsFiniteMeasure m := isFiniteMeasure_restrict.2 <| by
    rw [hg.stieltjesMeasureOfMono_Ioc hgr]
    exact ENNReal.ofReal_ne_top
  have hlim := hf.tendsto_sum_left_Ioc (μ := m.toSignedMeasure)
    (by rw [Measure.variation_toSignedMeasure]; exact measure_ne_top _ _) hf' hu h0 hN
    hfine (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hmm : m.restrict (Ioc a b) = m := by
    rw [hm, Measure.restrict_restrict measurableSet_Ioc, inter_self]
  rw [VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc, hmm] at hlim
  refine hlim.congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN := Finset.mem_range.1 hi
  have hle : u k i ≤ u k (i + 1) := hu k (mem_Iic.2 hiN.le) (mem_Iic.2 hiN) i.le_succ
  have hsub : Ioc (u k i) (u k (i + 1)) ⊆ Ioc a b := Ioc_subset_Ioc
    ((hu k).mem_Icc_of_map_zero_of_map_last (h0 k) (hN k) hiN.le).1
    ((hu k).mem_Icc_of_map_zero_of_map_last (h0 k) (hN k) hiN).2
  have hmass : m.real (Ioc (u k i) (u k (i + 1))) = g (u k (i + 1)) - g (u k i) := by
    rw [measureReal_def, Measure.restrict_eq_self _ hsub, hg.stieltjesMeasureOfMono_Ioc hgr,
      ENNReal.toReal_ofReal (sub_nonneg.2 (hg hle))]
  simp [Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, hmass]

end IsCadlag
