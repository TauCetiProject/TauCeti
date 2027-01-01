/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Cadlag
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.FineGrid
import TauCeti.Topology.Order.LeftStep.Function

/-!
# Integrals of left limits against vector measures

A bounded function `f` on a linearly ordered time set has a left value `f'` at `s` if `f x → f' s`
as `x` increases through the times `x < s`. This file studies the integral of the function of left
values against a vector measure `μ` of finite variation on `(a, b]`. The time set is a
second-countable linear order with its order topology, and its open sets are measurable. Second
countability is not needed for the integrability of the left values of a càdlàg function, if the
closed intervals of the time set are compact.

* The left values are integrable against `μ` on `(a, b]`.
* The integral is the limit of the sums `∑ i, B (f (τ i)) (μ (τ i, τ (i + 1)])` over finer and
  finer grids `a = τ 0 ≤ τ 1 ≤ ⋯ ≤ τ n = b`, where `f` is evaluated at the left ends of the cells.
  The sums stopped at a time `t` converge uniformly in `t`.

For a path `g` which is right-continuous and of bounded variation, these are the
Riemann–Stieltjes sums `∑ i, B (f (τ i)) (g (τ (i + 1)) - g (τ i))`. When `f` and `g` jump at the
same time, the limit can depend on where `f` is evaluated: the left ends give the integral of the
left values, which is the one that appears in the integration by parts and change-of-variables
formulas of stochastic calculus. Sums for a continuous `f`, with arbitrary tags, are treated in
`TauCeti.MeasureTheory.VectorMeasure.RiemannSums`.

## Conventions

The time set may have gaps, as `ℕ` does. The left value at a time with a predecessor is the value at
the predecessor, while `Function.leftLim` is then the value at the time itself. To cover both cases,
the statements for general time sets take a function `f'` with
`Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))` on `(a, b]`. A càdlàg path has such left values by
`IsCadlag.exists_forall_tendsto_coe_Iio_atTop`, and in a densely ordered time set one can take
`f' = f.leftLim`, by `IsCadlag.tendsto_coe_Iio_atTop_leftLim`.

The statements in the namespace `BoundedVariationOn` are about the finite-horizon Stieltjes measure
`BoundedVariationOn.vectorMeasureIcc` of a path of bounded variation. As its definition does, they
assume that the closed intervals of the time set are compact and that the measurable sets are the
Borel sets. The time set may still have gaps. The integrand has to be bounded on `[a, b)`, which
holds for a càdlàg path by `isBounded_image_of_isCadlag_of_isCompact`.

A grid is a sequence `τ` of which only the terms `τ 0 ≤ ⋯ ≤ τ n` matter. The grids become fine in
the sense that every `[c, d)` with `a ≤ c < d ≤ b` eventually contains one of these points. On the
real line, this holds as soon as the mesh tends to `0`.

By `TauCeti.eventually_exists_mem_of_forall_mem_Ico`, the grids then become fine in `[a, b]` in the
sense of `TauCeti.Topology.Order.GridCell`, which is stated with right neighbourhoods. The file
`TauCeti.Topology.Order.Cadlag.PartitionSum`, on sums of a second-order remainder along the grids of
a càdlàg path, uses that form of the condition and the same description of left values.

## Main results

* `MeasureTheory.VectorMeasure.integrableOn_Ioc_of_tendsto_coe_Iio_atTop`: integrability of the
  left values of a bounded function.
* `IsCadlag.vectorMeasure_integrableOn_Ioc_of_tendsto_coe_Iio`: integrability of the left values of
  a càdlàg function. The closed intervals of the time set are assumed to be compact, but its
  topology need not be second countable.
* `MeasureTheory.VectorMeasure.tendstoUniformlyOn_sum_left_min_Ioc` and
  `MeasureTheory.VectorMeasure.tendsto_sum_left_Ioc`: convergence of the sums for a vector measure.
* `MeasureTheory.VectorMeasure.tendstoUniformlyOn_sum_left_min_sub`: convergence of the
  Riemann–Stieltjes sums for a vector measure with cumulative function `g`, on a time set which may
  have gaps.
* `BoundedVariationOn.integrable_vectorMeasureIcc_of_tendsto_coe_Iio_atTop`,
  `BoundedVariationOn.tendstoUniformlyOn_sum_left_min_sub` and
  `BoundedVariationOn.tendsto_sum_left_sub`: the case of the finite-horizon Stieltjes measure of a
  path of bounded variation.
* `BoundedVariationOn.tendstoUniformlyOn_setIntegral_of_tendsto_eVariationOn`: continuity of the
  integral of the left values for the convergence in variation of the integrator.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter I, Section 7 and Chapter II, Section 5.

## Provenance

The integrability of the left values of a càdlàg function follows the brownian-motion project
(<https://github.com/RemyDegenne/brownian-motion>), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/SecondOrder.lean`, declaration `integrable_sub_jump_stieltjesMeasureIic`.
General vector measures and the proof by uniform approximation with step functions are new.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

variable {κ X E F G : Type*} [LinearOrder X]

section Step

variable {a b s : X} {n : ℕ} {τ : ℕ → X}

/-- The step function equal to `f (τ i)` on the cell `(τ i, τ (i + 1)]` of a grid. -/
private noncomputable def leftStepSum [AddCommMonoid E] (f : X → E) (τ : ℕ → X) (n : ℕ) (s : X) :
    E :=
  ∑ i ∈ Finset.range n, (Ioc (τ i) (τ (i + 1))).indicator (fun _ ↦ f (τ i)) s

/-- The step function takes at `s` the value of `f` at the left end of the cell containing `s`. -/
private theorem exists_leftStepSum_eq [AddCommMonoid E] (f : X → E)
    (hτ : MonotoneOn τ (Iic n)) (hs : s ∈ Ioc (τ 0) (τ n)) :
    ∃ i < n, s ∈ Ioc (τ i) (τ (i + 1)) ∧ leftStepSum f τ n s = f (τ i) := by
  obtain ⟨i, hi, hsi⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hs
  exact ⟨i, hi, hsi, Finset.sum_indicator_apply_of_mem
    (fun j hj j' hj' hne ↦ disjoint_right.2 fun _ ↦ hτ.notMem_Ioc_of_mem_Ioc_of_ne
      (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') hne)
    (Finset.mem_range.2 hi) hsi fun j _ ↦ f (τ j)⟩

private theorem norm_leftStepSum_le [SeminormedAddCommGroup E] {f : X → E} {C : ℝ}
    (hC : ∀ x ∈ Ico a b, ‖f x‖ ≤ C) (hτ : MonotoneOn τ (Iic n)) (h₀ : τ 0 = a) (hn : τ n = b)
    (hs : s ∈ Ioc a b) : ‖leftStepSum f τ n s‖ ≤ C := by
  subst h₀ hn
  obtain ⟨i, hi, hsi, heq⟩ := exists_leftStepSum_eq f hτ hs
  rw [heq]
  exact hC _ ⟨hτ n.zero_le hi.le i.zero_le, hsi.1.trans_le hs.2⟩

private theorem stronglyMeasurable_leftStepSum [TopologicalSpace X] [OrderClosedTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SeminormedAddCommGroup E] (f : X → E)
    (τ : ℕ → X) (n : ℕ) : StronglyMeasurable (leftStepSum f τ n) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦ stronglyMeasurable_const.indicator measurableSet_Ioc

/-- Along finer and finer grids, the step functions converge to the left values in `L¹`, for every
finite measure carried by `(a, b]`. -/
private theorem tendsto_lintegral_leftStepSum_sub [TopologicalSpace X] [OrderTopology X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SeminormedAddCommGroup E] {m : Measure X} [IsFiniteMeasure m] (hm : ∀ᵐ s ∂m, s ∈ Ioc a b)
    {f f' : X → E} (hf'm : AEStronglyMeasurable f' m) {C : ℝ} (hC : ∀ x ∈ Ico a b, ‖f x‖ ≤ C)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    {l : Filter κ} {n : κ → ℕ} {τ : κ → ℕ → X}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a)
    (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ n k, τ k i ∈ Ico c d) :
    Tendsto (fun k ↦ ∫⁻ s, ‖leftStepSum f (τ k) (n k) s - f' s‖ₑ ∂m) l (𝓝 0) := by
  -- Dominated convergence needs a countably generated filter.
  obtain ⟨l', hl, _, hfine'⟩ :=
    TauCeti.exists_isCountablyGenerated_eventually_inter_Ico_nonempty
      (S := fun k ↦ τ k '' Iic (n k)) (by simpa [Set.Nonempty, and_assoc] using hfine)
  replace hfine' : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l', ∃ i ≤ n k, τ k i ∈ Ico c d := by
    simpa [Set.Nonempty, and_assoc] using hfine'
  have hmeas (k : κ) : AEStronglyMeasurable (leftStepSum f (τ k) (n k)) m :=
    (stronglyMeasurable_leftStepSum f (τ k) (n k)).aestronglyMeasurable
  have hL1 := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le (l := l') (q := 1)
    ENNReal.one_ne_top (.of_forall hmeas)
    (memLp_const_eNorm (c := ENNReal.ofReal C) (by simp)) (.of_forall fun k ↦ ?_)
    (hm.mono fun s hs ↦ TauCeti.tendsto_sum_indicator_Ioc hτ h₀ hn hfine' hs (hf' s hs))
  · refine (hL1.mono_left hl).congr fun k ↦ ?_
    simp only [eLpNorm_one_eq_lintegral_eNorm ((hmeas k).sub hf'm), Pi.sub_apply]
  · filter_upwards [hm] with s hs
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_leftStepSum_le hC (hτ k) (h₀ k) (hn k) hs)

end Step

namespace MeasureTheory.VectorMeasure

variable [TopologicalSpace X] [OrderTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : VectorMeasure X F} {f f' : X → E} {a b : X}

/-- **The left values of a bounded function are integrable** on `(a, b]` against every vector
measure with finite variation there. -/
theorem integrableOn_Ioc_of_tendsto_coe_Iio_atTop [SecondCountableTopology X]
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Ico a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    μ.IntegrableOn f' (Ioc a b) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf
  have hmeas : AEStronglyMeasurable f' (μ.variation.restrict (Ioc a b)) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).1
      (TauCeti.isLeftContinuous_indicator_Ioc_of_tendsto_coe_Iio_atTop
        hf').stronglyMeasurable.aestronglyMeasurable
  unfold VectorMeasure.IntegrableOn VectorMeasure.Integrable
  rw [variation_restrict measurableSet_Ioc]
  exact MeasureTheory.IntegrableOn.of_bound hμ.lt_top hmeas C <|
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      TauCeti.norm_le_of_tendsto_coe_Iio_atTop hs.1 (hf' s hs)
        fun x hx ↦ hC _ (mem_image_of_mem f ⟨hx.1, hx.2.trans_le hs.2⟩)

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G}

omit [OrderTopology X] in
/-- The integral of the step function over `(a, t]` is the sum over the grid clipped at `t`. -/
private theorem setIntegral_leftStepSum [OrderClosedTopology X] [CompleteSpace G]
    (hμ : μ.variation (Ioc a b) ≠ ∞) (f : X → E)
    {n : ℕ} {τ : ℕ → X} (hτ : MonotoneOn τ (Iic n)) (h₀ : τ 0 = a) {t : X} (ht : t ≤ b) :
    ∫ᵛ s in Ioc a t, leftStepSum f τ n s ∂[B; μ] =
      ∑ i ∈ Finset.range n, B (f (τ i)) (μ (Ioc (min (τ i) t) (min (τ (i + 1)) t))) := by
  have : IsFiniteMeasure (μ.restrict (Ioc a t)).variation := by
    rw [variation_restrict measurableSet_Ioc]
    exact isFiniteMeasure_restrict.2 (measure_ne_top_of_subset (Ioc_subset_Ioc_right ht) hμ)
  simp only [leftStepSum]
  rw [integral_finsetSum _ fun i _ ↦ (MeasureTheory.integrable_const _).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_indicator_const _ measurableSet_Ioc,
    restrict_apply _ measurableSet_Ioc measurableSet_Ioc]
  congr 2
  have := hτ n.zero_le (Finset.mem_range.1 hi).le i.zero_le
  ext s
  grind

variable [SecondCountableTopology X] [CompleteSpace G] {l : Filter κ} {n : κ → ℕ} {τ : κ → ℕ → X}

/-- **Left-endpoint sums converge to the integral of the left values, uniformly in time.** Let `f`
be bounded on `[a, b)`, with left values `f'` on `(a, b]`, and let `μ` be a vector measure of
finite variation on `(a, b]`. Consider grids `a = τ 0 ≤ ⋯ ≤ τ n = b` which become fine: every
`[c, d)` with `a ≤ c < d ≤ b` eventually contains a grid point. Then the sums of
`B (f (τ i)) (μ (τ i, τ (i + 1)])`, with the cells clipped at `t`, converge to the integral of `f'`
over `(a, t]`, uniformly in `t ≤ b`. -/
theorem tendstoUniformlyOn_sum_left_min_Ioc
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Ico a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a)
    (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ n k, τ k i ∈ Ico c d) :
    TendstoUniformlyOn (fun k t ↦ ∑ i ∈ Finset.range (n k),
      B (f (τ k i)) (μ (Ioc (min (τ k i) t) (min (τ k (i + 1)) t))))
      (fun t ↦ ∫ᵛ s in Ioc a t, f' s ∂[B; μ]) l (Iic b) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf
  replace hC (x : X) (hx : x ∈ Ico a b) : ‖f x‖ ≤ C := hC _ (mem_image_of_mem f hx)
  let ν := μ.restrict (Ioc a b)
  have hν : ν.variation = μ.variation.restrict (Ioc a b) := variation_restrict measurableSet_Ioc
  have : IsFiniteMeasure ν.variation := hν ▸ isFiniteMeasure_restrict.2 hμ
  have hmem : ∀ᵐ s ∂ν.variation, s ∈ Ioc a b := hν ▸ ae_restrict_mem measurableSet_Ioc
  have hint : ν.Integrable f' := integrableOn_Ioc_of_tendsto_coe_Iio_atTop hμ hf hf'
  have hstep (k : κ) : ν.Integrable (leftStepSum f (τ k) (n k)) :=
    ⟨(stronglyMeasurable_leftStepSum f (τ k) (n k)).aestronglyMeasurable, .of_bounded
      (hmem.mono fun s hs ↦ norm_leftStepSum_le hC (hτ k) (h₀ k) (hn k) hs)⟩
  have h := (tendstoUniformly_setIntegral_of_L1 (B := B) hint.aestronglyMeasurable
    (.of_forall hstep) (tendsto_lintegral_leftStepSum_sub hmem hint.aestronglyMeasurable hC hf'
      hτ h₀ hn hfine)).comp (Ioc a)
  have hrestrict {t : X} (ht : t ≤ b) : ν.restrict (Ioc a t) = μ.restrict (Ioc a t) := by
    rw [restrict_restrict _ measurableSet_Ioc measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioc_right ht)]
  refine (h.tendstoUniformlyOn.congr (.of_forall fun k t ht ↦ ?_)).congr_right fun t ht ↦ ?_
  · simp only [comp_apply, hrestrict ht]
    exact setIntegral_leftStepSum hμ f (hτ k) (h₀ k) ht
  · simp only [comp_apply, hrestrict ht]

/-- **Left-endpoint sums converge to the integral of the left values.** The version of
`tendstoUniformlyOn_sum_left_min_Ioc` at the final time. -/
theorem tendsto_sum_left_Ioc
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Ico a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a)
    (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ n k, τ k i ∈ Ico c d) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), B (f (τ k i)) (μ (Ioc (τ k i) (τ k (i + 1))))) l
      (𝓝 (∫ᵛ s in Ioc a b, f' s ∂[B; μ])) := by
  refine ((tendstoUniformlyOn_sum_left_min_Ioc (B := B) hμ hf hf' hτ h₀ hn hfine).tendsto_at
    (mem_Iic.2 le_rfl)).congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hle {j : ℕ} (hj : j ≤ n k) : τ k j ≤ b := hn k ▸ hτ k hj self_mem_Iic hj
  have hi := Finset.mem_range.1 hi
  rw [min_eq_left (hle hi.le), min_eq_left (hle hi)]

/-- **Riemann–Stieltjes sums with left endpoints.** Let `μ` be a vector measure of finite variation
on `(a, b]` with cumulative function `g`, that is, `μ (c, d] = g d - g c` in `[a, b]`. For a
bounded function `f` with left values `f'`, the sums of `B (f (τ i)) (g (τ (i + 1)) - g (τ i))`
over finer and finer grids, stopped at `t`, converge to the integral of `f'` over `(a, t]`,
uniformly in `t ∈ [a, b]`. -/
theorem tendstoUniformlyOn_sum_left_min_sub {g : X → F}
    (hg : ∀ c d, a ≤ c → c ≤ d → d ≤ b → μ (Ioc c d) = g d - g c)
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Ico a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a)
    (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ n k, τ k i ∈ Ico c d) :
    TendstoUniformlyOn (fun k t ↦ ∑ i ∈ Finset.range (n k),
      B (f (τ k i)) (g (min (τ k (i + 1)) t) - g (min (τ k i) t)))
      (fun t ↦ ∫ᵛ s in Ioc a t, f' s ∂[B; μ]) l (Icc a b) := by
  refine ((tendstoUniformlyOn_sum_left_min_Ioc (B := B) hμ hf hf' hτ h₀ hn hfine).mono
    Icc_subset_Iic_self).congr (.of_forall fun k t ht ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi := Finset.mem_range.1 hi
  rw [hg _ _ (le_min (h₀ k ▸ hτ k (n k).zero_le hi.le i.zero_le) ht.1)
    (min_le_min_right t (hτ k hi.le hi i.le_succ)) ((min_le_right _ _).trans ht.2)]

end MeasureTheory.VectorMeasure

/-- **The left values of a càdlàg function are integrable** on `(a, b]` against every vector measure
of finite variation on `(a, b]`. The closed intervals of the time set are assumed to be compact, but
its topology need not be second countable. This is
`IsCadlag.integrableOn_Ioc_of_tendsto_coe_Iio` for the variation of the vector measure. -/
theorem IsCadlag.vectorMeasure_integrableOn_Ioc_of_tendsto_coe_Iio [TopologicalSpace X]
    [OrderTopology X] [CompactIccSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : VectorMeasure X F} {f f' : X → E} {a b : X}
    (hf : IsCadlag f) (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hμ : μ.variation (Ioc a b) ≠ ∞) : μ.IntegrableOn f' (Ioc a b) := by
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_Ioc]
  exact hf.integrableOn_Ioc_of_tendsto_coe_Iio hf' hμ

namespace BoundedVariationOn

variable [TopologicalSpace X] [OrderTopology X] [SecondCountableTopology X] [CompactIccSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
  {g : X → F} {y y' : X → E} {a b : X}

/-- The left values of a path which is bounded on `[a, b)`, for instance a càdlàg path, are
integrable against the finite-horizon Stieltjes measure of a path of bounded variation on
`[a, b]`. -/
theorem integrable_vectorMeasureIcc_of_tendsto_coe_Iio_atTop (hg : BoundedVariationOn g (Icc a b))
    (hab : a ≤ b) (hy : Bornology.IsBounded (y '' Ico a b))
    (hy' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ y x) atTop (𝓝 (y' s))) :
    (hg.vectorMeasureIcc hab).Integrable y' := by
  rw [← hg.vectorMeasureIcc_restrict hab]
  exact VectorMeasure.integrableOn_Ioc_of_tendsto_coe_Iio_atTop (measure_ne_top _ _) hy hy'

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter κ}

/-- **Continuity in the integrator.** If the variation of `g k - h` on `[a, b]` tends to `0`, then
the integrals of the left values of a path which is bounded on `[a, b)`, against the Stieltjes
measures of `g k`, converge to the integral against the Stieltjes measure of `h`, uniformly over the
subsets of `(a, b]`. The paths `g k` and `h` need not be right-continuous. -/
theorem tendstoUniformlyOn_setIntegral_of_tendsto_eVariationOn
    {g : κ → X → F} {h : X → F} (hg : ∀ k, BoundedVariationOn (g k) (Icc a b))
    (hh : BoundedVariationOn h (Icc a b)) (hab : a ≤ b)
    (hlim : Tendsto (fun k ↦ eVariationOn (g k - h) (Icc a b)) l (𝓝 0))
    (hy : Bornology.IsBounded (y '' Ico a b))
    (hy' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ y x) atTop (𝓝 (y' s)))
    (B : E →L[ℝ] F →L[ℝ] G) :
    TendstoUniformlyOn (fun k S ↦ ∫ᵛ s in S, y' s ∂[B; (hg k).vectorMeasureIcc hab])
      (fun S ↦ ∫ᵛ s in S, y' s ∂[B; hh.vectorMeasureIcc hab]) l (𝒫 (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hy
  refine VectorMeasure.tendstoUniformlyOn_setIntegral_of_tendsto_variation_sub measurableSet_Ioc
    (.of_forall fun k ↦
      ((hg k).integrable_vectorMeasureIcc_of_tendsto_coe_Iio_atTop hab hy hy').integrableOn)
    (hh.integrable_vectorMeasureIcc_of_tendsto_coe_Iio_atTop hab hy hy').integrableOn
    (isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_image.2 fun s hs ↦
      TauCeti.norm_le_of_tendsto_coe_Iio_atTop hs.1 (hy' s hs)
        fun x hx ↦ hC _ (mem_image_of_mem y ⟨hx.1, hx.2.trans_le hs.2⟩)⟩)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun k ↦ ?_)
  rw [← (hg k).vectorMeasureIcc_sub hh hab]
  exact (measure_mono (subset_univ _)).trans
    (((hg k).sub hh).variation_vectorMeasureIcc_univ_le hab)

variable [CompleteSpace G]

/-- **Riemann–Stieltjes sums of a path with left values.** Let `y` be bounded on `[a, b)` with left
values `y'` on `(a, b]`, for instance a càdlàg path, and let `g` be right-continuous and of bounded
variation on `[a, b]`. Over finer and finer grids, the sums of
`B (y (τ i)) (g (τ (i + 1)) - g (τ i))` stopped at `t` converge to the integral of `y'` over
`(a, t]`, uniformly in `t ∈ [a, b]`. -/
theorem tendstoUniformlyOn_sum_left_min_sub (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b)
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Icc x b) x)
    (hy : Bornology.IsBounded (y '' Ico a b))
    (hy' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ y x) atTop (𝓝 (y' s)))
    (B : E →L[ℝ] F →L[ℝ] G) {n : κ → ℕ} {τ : κ → ℕ → X}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a)
    (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ n k, τ k i ∈ Ico c d) :
    TendstoUniformlyOn (fun k t ↦ ∑ i ∈ Finset.range (n k),
      B (y (τ k i)) (g (min (τ k (i + 1)) t) - g (min (τ k i) t)))
      (fun t ↦ ∫ᵛ s in Ioc a t, y' s ∂[B; hg.vectorMeasureIcc hab]) l (Icc a b) := by
  refine VectorMeasure.tendstoUniformlyOn_sum_left_min_sub (fun c d hac hcd hdb ↦ ?_)
    (measure_ne_top _ _) hy hy' hτ h₀ hn hfine
  have hc : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
  have hd : d ∈ Icc a b := ⟨hac.trans hcd, hdb⟩
  exact hg.vectorMeasureIcc_Ioc hab (hgr c hc) (hgr d hd) hc hd hcd

/-- **Riemann–Stieltjes sums of a path with left values**, at the final time. Let `y` be bounded on
`[a, b)`, for instance a càdlàg path, and let `g` be right-continuous and of bounded variation on
`[a, b]`. The sums of `B (y (τ i)) (g (τ (i + 1)) - g (τ i))` over finer and finer grids of `[a, b]`
converge to the integral of the left values `y'` of `y` over `(a, b]`. -/
theorem tendsto_sum_left_sub (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b)
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Icc x b) x)
    (hy : Bornology.IsBounded (y '' Ico a b))
    (hy' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ y x) atTop (𝓝 (y' s)))
    (B : E →L[ℝ] F →L[ℝ] G) {n : κ → ℕ} {τ : κ → ℕ → X}
    (hτ : ∀ k, MonotoneOn (τ k) (Iic (n k))) (h₀ : ∀ k, τ k 0 = a)
    (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ n k, τ k i ∈ Ico c d) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), B (y (τ k i)) (g (τ k (i + 1)) - g (τ k i))) l
      (𝓝 (∫ᵛ s in Ioc a b, y' s ∂[B; hg.vectorMeasureIcc hab])) := by
  refine ((hg.tendstoUniformlyOn_sum_left_min_sub hab hgr hy hy' B hτ h₀ hn hfine).tendsto_at
    (right_mem_Icc.2 hab)).congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hle {j : ℕ} (hj : j ≤ n k) : τ k j ≤ b := hn k ▸ hτ k hj self_mem_Iic hj
  have hi := Finset.mem_range.1 hi
  rw [min_eq_left (hle hi.le), min_eq_left (hle hi)]

end BoundedVariationOn
