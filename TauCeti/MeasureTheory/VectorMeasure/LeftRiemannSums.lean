/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Topology.Order.LeftStepFunction

/-!
# Riemann–Stieltjes sums of càdlàg integrands

Let `μ` be a vector measure of finite variation on an interval `(a, b]` of a linear order, `f` a
càdlàg function and `B` a continuous bilinear map. This file proves that the left-endpoint sums
`∑ i, B (f (u i)) (μ (u i, u (i + 1)])` over finer and finer grids `a = u 0 ≤ ⋯ ≤ u N = b` converge
to `∫ᵛ s in (a, b], f s⁻ ∂[B; μ]`, the integral of the left values of `f`. If `μ` is the Stieltjes
measure of a right-continuous function `g` of bounded variation, these are the sums
`∑ i, B (f (u i)) (g (u (i + 1)) - g (u i))`.

For a continuous integrand and arbitrary tags, see `BoundedVariationOn.tendsto_sum_tagged_sub`. If
`f` and `μ` have a common jump, then the limit can depend on the tags, and left endpoints give the
left value `f s⁻` in place of `f s`.

## Main results

* `MeasureTheory.VectorMeasure.integrableOn_Ioc_of_tendsto_coe_Iio_atTop`: the left values of a
  bounded function are integrable against `μ` on `(a, b]`.
* `MeasureTheory.VectorMeasure.tendsto_sum_left_Ioc`: convergence of the left-endpoint sums for a
  bounded integrand which has left values.
* `IsCadlag.integrableOn_Ioc_of_tendsto_coe_Iio_atTop`, `IsCadlag.tendsto_sum_left_Ioc`: the case
  of a càdlàg integrand.
* `IsCadlag.tendsto_sum_left_sub_vectorMeasure`: Riemann–Stieltjes sums against a right-continuous
  function of bounded variation on a densely ordered index.
* `IsCadlag.tendsto_setIntegral_leftLim_vectorMeasure_of_tendsto_eVariationOn`: convergence of the
  integrals of the left limits when the integrators converge in variation.
* `IsCadlag.tendsto_sum_left_sub_smul`: Riemann–Stieltjes sums against a monotone right-continuous
  real function, on an index which may have gaps.

## Conventions

On an order with gaps, such as `ℕ`, the left value of `f` at `s` is the value of `f` at the
predecessor of `s` when there is one, and the left limit of `f` at `s` otherwise. Both are the limit
of `f` along `atTop` on `Iio s`, and the statements take a function `f'` with
`Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))` for `s ∈ (a, b]`. On a densely ordered index, this
is `Function.leftLim f`. The grids become fine in the sense that every interval `[c, d)` with
`a ≤ c < d ≤ b` eventually contains a grid point.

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

/-- Left values obey the bounds of the function. -/
private theorem norm_leftValue_le [SeminormedAddCommGroup E] {y : E} {s : X} {C : ℝ}
    (hC : ∀ x ∈ Ico a b, ‖f x‖ ≤ C) (hs : s ∈ Ioc a b)
    (hy : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y)) : ‖y‖ ≤ C := by
  have : Nonempty (Iio s) := ⟨⟨a, hs.1⟩⟩
  refine le_of_tendsto hy.norm ?_
  filter_upwards [eventually_ge_atTop (⟨a, hs.1⟩ : Iio s)] with x hx
  exact hC x ⟨hx, x.property.trans_le hs.2⟩

/-- The points of a grid `a = v 0 ≤ ⋯ ≤ v n = b` belong to `[a, b]`. -/
private theorem grid_mem_Icc {v : ℕ → X} {n i : ℕ} (hv : MonotoneOn v (Iic n)) (h0 : v 0 = a)
    (hn : v n = b) (hi : i ≤ n) : v i ∈ Icc a b := by
  simpa only [h0, hn] using (hv.mono Icc_subset_Iic_self).mapsTo_Icc ⟨i.zero_le, hi⟩

variable [TopologicalSpace X] [OrderTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E]

/-- The step function equal to `f (u i)` on the cell `(u i, u (i + 1)]` is strongly measurable. -/
private theorem stronglyMeasurable_sum_indicator_Ioc (n : ℕ) (v : ℕ → X) (f : X → E) :
    StronglyMeasurable fun s ↦ ∑ i ∈ Finset.range n,
      (Ioc (v i) (v (i + 1))).indicator (fun _ ↦ f (v i)) s :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
    stronglyMeasurable_const.indicator measurableSet_Ioc

namespace MeasureTheory

variable [NormedAddCommGroup F]

namespace VectorMeasure

variable {μ : VectorMeasure X F}

/-- The left values `f'` of a function `f` bounded on `[a, b)` are integrable on `(a, b]` against
every vector measure of finite variation on `(a, b]`. -/
theorem integrableOn_Ioc_of_tendsto_coe_Iio_atTop [SecondCountableTopology X] {C : ℝ}
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hC : ∀ s ∈ Ico a b, ‖f s‖ ≤ C)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    μ.IntegrableOn f' (Ioc a b) := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable, variation_restrict measurableSet_Ioc]
  refine MeasureTheory.IntegrableOn.of_bound hμ.lt_top ((aestronglyMeasurable_indicator_iff
    measurableSet_Ioc).1 (TauCeti.isLeftContinuous_indicator_Ioc
      hf').stronglyMeasurable.aestronglyMeasurable) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact norm_leftValue_le hC hs (hf' s hs)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G]

/-- The integral on `(a, b]` of the step function equal to `f (u i)` on the cell
`(u i, u (i + 1)]` of a grid of `[a, b]`. -/
private theorem setIntegral_sum_indicator_Ioc (hμ : μ.variation (Ioc a b) ≠ ∞)
    (B : E →L[ℝ] F →L[ℝ] G) {n : ℕ} {v : ℕ → X} (hv : MonotoneOn v (Iic n)) (h0 : v 0 = a)
    (hn : v n = b) :
    ∫ᵛ s in Ioc a b, ∑ i ∈ Finset.range n,
      (Ioc (v i) (v (i + 1))).indicator (fun _ ↦ f (v i)) s ∂[B; μ] =
      ∑ i ∈ Finset.range n, B (f (v i)) (μ (Ioc (v i) (v (i + 1)))) := by
  have hfin : IsFiniteMeasure (μ.restrict (Ioc a b)).variation := by
    rw [variation_restrict measurableSet_Ioc]
    exact isFiniteMeasure_restrict.2 hμ
  rw [integral_finsetSum _ fun i _ ↦
    MeasureTheory.Integrable.indicator (integrable_const (f (v i))) measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin := Finset.mem_range.1 hi
  have hsub : Ioc (v i) (v (i + 1)) ⊆ Ioc a b := Ioc_subset_Ioc
    (grid_mem_Icc hv h0 hn hin.le).1
    (grid_mem_Icc hv h0 hn hin).2
  have : IsFiniteMeasure (μ.variation.restrict (Ioc (v i) (v (i + 1)))) :=
    isFiniteMeasure_restrict.2 (measure_ne_top_of_subset hsub hμ)
  rw [setIntegral_indicator measurableSet_Ioc measurableSet_Ioc, inter_eq_right.2 hsub,
    setIntegral_const]

/-- **Convergence of left-endpoint Riemann–Stieltjes sums.** Let `μ` be a vector measure of finite
variation on `(a, b]` and let `f` be bounded on `[a, b)`, with left values `f'` on `(a, b]`. If the
grids `u k` of `[a, b]` become fine, then the sums `∑ i, B (f (u k i)) (μ (u k i, u k (i + 1)])`
converge to the integral of `f'` on `(a, b]`. -/
theorem tendsto_sum_left_Ioc [l.IsCountablyGenerated] {C : ℝ}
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
  simp_rw [← fun k ↦ setIntegral_sum_indicator_Ioc (f := f) hμ B (hu k) (h0 k) (hN k)]
  refine tendsto_integral_filter_of_norm_le_const (.of_forall fun k ↦
    (stronglyMeasurable_sum_indicator_Ioc _ _ f).aestronglyMeasurable)
    ⟨C, .of_forall fun k ↦ ?_⟩ ?_
  · filter_upwards [hmem] with s hs
    obtain ⟨i, hiN, hi, hsum⟩ := TauCeti.exists_mem_Ioc_sum_indicator_eq (hu k)
      (fun i ↦ f (u k i)) (s := s) (by rwa [h0, hN])
    rw [hsum]
    exact hC _ ⟨(grid_mem_Icc (hu k) (h0 k) (hN k) hiN.le).1, hi.1.trans_le hs.2⟩
  · filter_upwards [hmem] with s hs
    exact TauCeti.tendsto_sum_indicator_Ioc hu h0 hN hfine hs (hf' s hs)

end VectorMeasure

end MeasureTheory

namespace IsCadlag

omit [OrderTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- A càdlàg function is bounded on `[a, b)` if `[a, b]` is compact. -/
private theorem exists_norm_le_Ico [CompactIccSpace X] (hf : IsCadlag f) (a b : X) :
    ∃ C, ∀ s ∈ Ico a b, ‖f s‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact hf (isCompact_Icc (a := a) (b := b))).exists_norm_le
  exact ⟨C, fun s hs ↦ hC _ (mem_image_of_mem f (Ico_subset_Icc_self hs))⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- On a densely ordered index, the left value of a càdlàg function is its left limit. -/
private theorem tendsto_coe_Iio_atTop_leftLim [DenselyOrdered X] (hf : IsCadlag f) (s : X) :
    Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f.leftLim s)) :=
  (tendsto_comp_coe_Iio_atTop (.of_dense s)).2 (hf.tendsto_nhdsLT_leftLim s)

variable [CompactIccSpace X]

/-- The left values `f'` of a càdlàg function are integrable on `(a, b]` against every vector
measure of finite variation on `(a, b]`. -/
theorem integrableOn_Ioc_of_tendsto_coe_Iio_atTop [SecondCountableTopology X] [NormedAddCommGroup F]
    {μ : VectorMeasure X F} (hf : IsCadlag f) (hμ : μ.variation (Ioc a b) ≠ ∞)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    μ.IntegrableOn f' (Ioc a b) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le_Ico a b
  exact VectorMeasure.integrableOn_Ioc_of_tendsto_coe_Iio_atTop hμ hC hf'

variable [NormedSpace ℝ E]

/-- **Convergence of left-endpoint Riemann–Stieltjes sums of a càdlàg function.** Let `μ` be a
vector measure of finite variation on `(a, b]` and let `f` be càdlàg, with left values `f'` on
`(a, b]`. If the grids `u k` of `[a, b]` become fine, then the sums
`∑ i, B (f (u k i)) (μ (u k i, u k (i + 1)])` converge to the integral of `f'` on `(a, b]`. -/
theorem tendsto_sum_left_Ioc [l.IsCountablyGenerated] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {μ : VectorMeasure X F}
    (hf : IsCadlag f) (hμ : μ.variation (Ioc a b) ≠ ∞)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), B (f (u k i)) (μ (Ioc (u k i) (u k (i + 1))))) l
      (𝓝 (∫ᵛ s in Ioc a b, f' s ∂[B; μ])) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le_Ico a b
  exact VectorMeasure.tendsto_sum_left_Ioc hμ hC hf' hu h0 hN hfine B

/-- **Riemann–Stieltjes sums against a function of bounded variation.** On a densely ordered index,
let `f` be càdlàg and let `g` have bounded variation and be right-continuous on `[a, b]`. If the
grids `u k` of `[a, b]` become fine, then the sums
`∑ i, B (f (u k i)) (g (u k (i + 1)) - g (u k i))` converge to the integral on `(a, b]` of the left
limits of `f` against the Stieltjes measure of `g`. -/
theorem tendsto_sum_left_sub_vectorMeasure [l.IsCountablyGenerated] [DenselyOrdered X]
    [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {g : X → F}
    (hf : IsCadlag f) (hg : BoundedVariationOn g univ)
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Ici x) x)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), B (f (u k i)) (g (u k (i + 1)) - g (u k i))) l
      (𝓝 (∫ᵛ s in Ioc a b, f.leftLim s ∂[B; hg.vectorMeasure])) := by
  refine (hf.tendsto_sum_left_Ioc (measure_ne_top hg.vectorMeasure.variation _)
    (fun s _ ↦ hf.tendsto_coe_Iio_atTop_leftLim s) hu h0 hN hfine B).congr
      fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN := Finset.mem_range.1 hi
  have hmem {j : ℕ} (hj : j ≤ N k) : u k j ∈ Icc a b :=
    grid_mem_Icc (hu k) (h0 k) (hN k) hj
  rw [hg.vectorMeasure_Ioc (hu k (mem_Iic.2 hiN.le) (mem_Iic.2 hiN) i.le_succ),
    (hgr _ (hmem hiN)).rightLim_eq, (hgr _ (hmem hiN.le)).rightLim_eq]

/-- **Stieltjes integrals of a càdlàg function against integrators converging in variation.** On a
densely ordered index, let `f` be càdlàg, and let `h i` and `g` have bounded variation and be
right-continuous on `(a, b]`. If the variation of `h i - g` on `(a, b]` tends to `0`, then the
integrals on `(a, b]` of the left limits of `f` against the Stieltjes measures of `h i` converge to
the integral against the Stieltjes measure of `g`. -/
theorem tendsto_setIntegral_leftLim_vectorMeasure_of_tendsto_eVariationOn [DenselyOrdered X]
    [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {h : κ → X → F} {g : X → F}
    (hf : IsCadlag f) (hg : BoundedVariationOn g univ) (hh : ∀ k, BoundedVariationOn (h k) univ)
    (hgr : ∀ x ∈ Ioc a b, ContinuousWithinAt g (Ici x) x)
    (hhr : ∀ k, ∀ x ∈ Ioc a b, ContinuousWithinAt (h k) (Ici x) x)
    (hlim : Tendsto (fun k ↦ eVariationOn (h k - g) (Ioc a b)) l (𝓝 0))
    (B : E →L[ℝ] F →L[ℝ] G) :
    Tendsto (fun k ↦ ∫ᵛ s in Ioc a b, f.leftLim s ∂[B; (hh k).vectorMeasure]) l
      (𝓝 (∫ᵛ s in Ioc a b, f.leftLim s ∂[B; hg.vectorMeasure])) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le_Ico a b
  have hf' := fun s (_ : s ∈ Ioc a b) ↦ hf.tendsto_coe_Iio_atTop_leftLim s
  exact hg.tendsto_setIntegral_vectorMeasure_of_tendsto_eVariationOn hh hgr hhr
    (fun s hs ↦ norm_leftValue_le hC hs (hf' s hs))
    (hf.integrableOn_Ioc_of_tendsto_coe_Iio_atTop (measure_ne_top _ _) hf')
    (fun k ↦ hf.integrableOn_Ioc_of_tendsto_coe_Iio_atTop (measure_ne_top _ _) hf') hlim B

/-- **Riemann–Stieltjes sums against a monotone function.** Let `f` be càdlàg, with left values `f'`
on `(a, b]`, and let `g` be monotone and right-continuous. If the grids `u k` of `[a, b]` become
fine, then the sums `∑ i, (g (u k (i + 1)) - g (u k i)) • f (u k i)` converge to the integral of
`f'` on `(a, b]` against the Stieltjes measure of `g`. The index may have gaps. -/
theorem tendsto_sum_left_sub_smul [l.IsCountablyGenerated] [SecondCountableTopology X]
    [CompleteSpace E] {g : X → ℝ} (hf : IsCadlag f) (hg : Monotone g) (hgr : IsRightContinuous g)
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
    (grid_mem_Icc (hu k) (h0 k) (hN k) hiN.le).1
    (grid_mem_Icc (hu k) (h0 k) (hN k) hiN).2
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    Measure.toSignedMeasure_apply_measurable measurableSet_Ioc, measureReal_def, hm,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 hsub,
    hg.stieltjesMeasureOfMono_Ioc hgr, ENNReal.toReal_ofReal (sub_nonneg.2 (hg hle))]

end IsCadlag
