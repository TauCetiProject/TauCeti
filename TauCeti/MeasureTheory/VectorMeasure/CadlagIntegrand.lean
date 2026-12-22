/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.MeasureTheory.VectorMeasure.Integral

/-!
# Integrals of left limits against vector measures

A bounded function `f` on a linearly ordered time set has a left value `f'` at `s` if `f x → f' s`
as `x` increases through the times `x < s`. This file studies the integral of the function of left
values against a vector measure `μ` of finite variation on `(a, b]`.

* The left values are integrable against `μ` on `(a, b]`.
* The integral is the limit of the sums `∑ i, B (f (τ i)) (μ (τ i, τ (i + 1)])` over finer and
  finer grids `a = τ 0 ≤ τ 1 ≤ ⋯ ≤ τ n = b`, where `f` is evaluated at the left ends of the cells.
  The sums stopped at a time `t` converge uniformly in `t`.

For a path `g` which is right-continuous and of bounded variation, these are the
Riemann–Stieltjes sums `∑ i, B (f (τ i)) (g (τ (i + 1)) - g (τ i))`. When `f` and `g` jump at the
same time, the limit depends on where `f` is evaluated: the left ends give the integral of the left
values, which is the one that appears in the integration by parts and change-of-variables formulas
of stochastic calculus. Sums for a continuous `f`, with arbitrary tags, are treated in
`TauCeti.MeasureTheory.VectorMeasure.RiemannSums`.

## Conventions

The time set may have gaps, as `ℕ` does. The left value at a time with a predecessor is the value at
the predecessor, while `Function.leftLim` is then the value at the time itself. To cover both cases,
the statements for general time sets take a function `f'` with
`Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))` on `(a, b]`. In a densely ordered time set one can
take `f' = f.leftLim` for a càdlàg path `f`, and the statements in the namespace
`BoundedVariationOn` are for that case.

The grids become fine in the sense that every `[c, d)` with `a ≤ c < d ≤ b` eventually contains a
grid point. On the real line, this holds as soon as the mesh tends to `0`.

## Main results

* `MeasureTheory.VectorMeasure.integrableOn_Ioc_of_tendsto_atTop_Iio`: integrability of the left
  values.
* `MeasureTheory.VectorMeasure.tendstoUniformlyOn_sum_left_min_Ioc` and
  `MeasureTheory.VectorMeasure.tendsto_sum_left_Ioc`: convergence of the sums for a vector measure.
* `MeasureTheory.VectorMeasure.tendstoUniformlyOn_sum_left_min_sub`: convergence of the
  Riemann–Stieltjes sums for a vector measure with cumulative function `g`, on any time set.
* `BoundedVariationOn.integrable_leftLim_vectorMeasureIcc`,
  `BoundedVariationOn.tendstoUniformlyOn_sum_left_min_sub` and
  `BoundedVariationOn.tendsto_sum_left_sub`: the case of a càdlàg path and the Stieltjes measure of
  a path of bounded variation, on a densely ordered time set.
* `BoundedVariationOn.tendstoUniformlyOn_setIntegral_leftLim_of_tendsto_eVariationOn`: continuity
  of the integral of the left limits for the convergence in variation of the integrator.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter I, Section 7 and Chapter II, Section 5.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

variable {κ X E F G : Type*} [LinearOrder X]

section LeftValues

variable [TopologicalSpace X] [OrderTopology X] {a b : X}

/-- If `f'` is the function of left values of `f` on `(a, b]`, then `f'`, extended by zero, is
left-continuous. -/
private theorem isLeftContinuous_indicator_leftValue [TopologicalSpace E] [RegularSpace E]
    [Zero E] {f f' : X → E}
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    IsLeftContinuous ((Ioc a b).indicator f') := by
  intro s
  have hzero {x : X} (hx : x ∉ Ioc a b) : (Ioc a b).indicator f' x = 0 := indicator_of_notMem hx _
  obtain hsa | has := le_or_gt s a
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hzero fun h ↦ h.1.not_ge hsa)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hzero fun h ↦ (h.1.trans hx).not_ge hsa
  obtain hbs | hsb := lt_or_ge b s
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (hzero fun h ↦ h.2.not_gt hbs)
    filter_upwards [Ioo_mem_nhdsLT hbs] with x hx
    exact hzero fun h ↦ h.2.not_gt hx.1
  have hs : s ∈ Ioc a b := ⟨has, hsb⟩
  have : Nonempty (Iio s) := ⟨⟨a, has⟩⟩
  rw [ContinuousWithinAt, indicator_of_mem hs]
  refine (closed_nhds_basis (f' s)).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ ↦ ?_
  -- On `(c, s)` the path stays in the closed set `V`, hence so do its left values.
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hf' s hs hV)
  filter_upwards [Ioo_mem_nhdsLT (max_lt has c.property)] with x hx
  have hax : a < x := (le_max_left _ _).trans_lt hx.1
  have hcx : (c : X) < x := (le_max_right _ _).trans_lt hx.1
  have : Nonempty (Iio x) := ⟨⟨a, hax⟩⟩
  have hxab : x ∈ Ioc a b := ⟨hax, hx.2.le.trans hsb⟩
  rw [indicator_of_mem hxab]
  refine IsClosed.mem_of_tendsto hVc (hf' x hxab) ?_
  filter_upwards [eventually_ge_atTop (⟨c, hcx⟩ : Iio x)] with y hy
  exact hc ⟨y, y.property.trans hx.2⟩ hy

omit [TopologicalSpace X] [OrderTopology X] in
/-- The left values of a function on `(a, b]` satisfy every bound of the function on `[a, b]`. -/
private theorem norm_leftValue_le [SeminormedAddCommGroup E] {f f' : X → E}
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) {C : ℝ}
    (hC : ∀ s ∈ Icc a b, ‖f s‖ ≤ C) {s : X} (hs : s ∈ Ioc a b) : ‖f' s‖ ≤ C := by
  have : Nonempty (Iio s) := ⟨⟨a, hs.1⟩⟩
  refine le_of_tendsto (hf' s hs).norm ?_
  filter_upwards [eventually_ge_atTop (⟨a, hs.1⟩ : Iio s)] with x hx
  exact hC x ⟨hx, (le_of_lt x.property).trans hs.2⟩

/-- In a second-countable order, the grids which become fine along a filter `l` become fine along
a coarser, countably generated filter. This gives access to dominated convergence for arbitrary
families of grids. -/
private theorem exists_isCountablyGenerated_fine [SecondCountableTopology X] {l : Filter κ}
    {τ : κ → ℕ → X} (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d) :
    ∃ l' : Filter κ, l ≤ l' ∧ l'.IsCountablyGenerated ∧
      ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l', ∃ i, τ k i ∈ Ico c d := by
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set X)
  obtain ⟨D', -, hDc', hD'⟩ := exists_countable_subset_mem_closure_inter_Iic (univ : Set X)
  let S : Set (X × X) := {p ∈ D ×ˢ D' | a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b}
  have : Countable S := ((hDc.prod hDc').mono (sep_subset _ _)).to_subtype
  refine ⟨⨅ p : S, 𝓟 {k | ∃ i, τ k i ∈ Ico p.val.1 p.val.2}, ?_, inferInstance, ?_⟩
  · refine le_iInf fun ⟨p, _, hap, hp, hpb⟩ ↦ le_principal_iff.2 (hfine _ _ hap hp hpb)
  intro c d hac hcd hdb
  obtain ⟨x, hxd, hxD, hcx⟩ := mem_closure_iff.1 (hD c (mem_univ c)) _ isOpen_Iio hcd
  obtain ⟨y, hxy, hyD, hyd⟩ := mem_closure_iff.1 (hD' d (mem_univ d)) _ isOpen_Ioi hxd
  filter_upwards [mem_iInf_of_mem (⟨(x, y), ⟨hxD, hyD⟩, hac.trans hcx, hxy, hyd.trans hdb⟩ : S)
    (mem_principal_self _)] with k ⟨i, hi⟩
  exact ⟨i, Ico_subset_Ico hcx hyd hi⟩

end LeftValues

section Step

variable {a b s : X} {n : ℕ} {τ : ℕ → X}

/-- The step function equal to `f (τ i)` on the cell `(τ i, τ (i + 1)]` of a grid. -/
private noncomputable def leftStepSum [AddCommMonoid E] (f : X → E) (τ : ℕ → X) (n : ℕ) (s : X) :
    E :=
  ∑ i ∈ Finset.range n, (Ioc (τ i) (τ (i + 1))).indicator (fun _ ↦ f (τ i)) s

/-- The step function takes the value of `f` at a grid point `τ i < s`, and `τ i` is the last
one. -/
private theorem exists_leftStepSum_eq [AddCommMonoid E] (f : X → E) (hτ : Monotone τ)
    (hs : s ∈ Ioc (τ 0) (τ n)) :
    ∃ i < n, τ i < s ∧ (∀ j, τ j < s → τ j ≤ τ i) ∧ leftStepSum f τ n s = f (τ i) := by
  rw [← hτ.biUnion_Ico_Ioc_map_succ 0 n] at hs
  simp only [mem_iUnion, mem_Ico, zero_le, true_and, Nat.succ_eq_succ, Nat.succ_eq_add_one] at hs
  obtain ⟨i, hi, hsi⟩ := hs
  refine ⟨i, hi, hsi.1, fun j hj ↦ hτ (not_lt.1 fun h ↦ (hsi.2.trans (hτ h)).not_gt hj), ?_⟩
  rw [leftStepSum, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi), indicator_of_mem hsi]
  exact fun j _ hji ↦ indicator_of_notMem
    (disjoint_left.1 (hτ.pairwise_disjoint_on_Ioc_succ hji.symm) hsi) _

private theorem norm_leftStepSum_le [SeminormedAddCommGroup E] {f : X → E} {C : ℝ}
    (hC : ∀ x ∈ Icc a b, ‖f x‖ ≤ C) (hτ : Monotone τ) (h₀ : τ 0 = a) (hn : τ n = b)
    (hs : s ∈ Ioc a b) : ‖leftStepSum f τ n s‖ ≤ C := by
  subst h₀ hn
  obtain ⟨i, hi, -, -, heq⟩ := exists_leftStepSum_eq f hτ hs
  rw [heq]
  exact hC _ ⟨hτ i.zero_le, hτ hi.le⟩

private theorem stronglyMeasurable_leftStepSum [TopologicalSpace X] [OrderClosedTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SeminormedAddCommGroup E] (f : X → E)
    (τ : ℕ → X) (n : ℕ) : StronglyMeasurable (leftStepSum f τ n) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦ stronglyMeasurable_const.indicator measurableSet_Ioc

/-- Along finer and finer grids, the step functions converge to the left value. -/
private theorem tendsto_leftStepSum [AddCommMonoid E] [TopologicalSpace E] {f : X → E} {y : E}
    {l : Filter κ} {n : κ → ℕ} {τ : κ → ℕ → X}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d)
    (hs : s ∈ Ioc a b) (hy : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y)) :
    Tendsto (fun k ↦ leftStepSum f (τ k) (n k) s) l (𝓝 y) := by
  refine fun U hU ↦ mem_map.2 ?_
  have : Nonempty (Iio s) := ⟨⟨a, hs.1⟩⟩
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hy hU)
  filter_upwards [hfine (max a c) s (le_max_left _ _) (max_lt hs.1 c.property) hs.2]
    with k ⟨j, hj⟩
  obtain ⟨i, -, his, hi, heq⟩ := exists_leftStepSum_eq f (hτ k) (s := s) (n := n k)
    (by rwa [h₀, hn])
  rw [mem_preimage, heq]
  exact hc ⟨_, his⟩ (((le_max_right _ _).trans hj.1).trans (hi j hj.2))

/-- Along finer and finer grids, the step functions converge to the left values in `L¹`, for every
finite measure carried by `(a, b]`. -/
private theorem tendsto_lintegral_leftStepSum_sub [TopologicalSpace X] [OrderTopology X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SeminormedAddCommGroup E] {m : Measure X} [IsFiniteMeasure m] (hm : ∀ᵐ s ∂m, s ∈ Ioc a b)
    {f f' : X → E} (hf'm : AEStronglyMeasurable f' m) {C : ℝ} (hC : ∀ x ∈ Icc a b, ‖f x‖ ≤ C)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    {l : Filter κ} {n : κ → ℕ} {τ : κ → ℕ → X}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d) :
    Tendsto (fun k ↦ ∫⁻ s, ‖leftStepSum f (τ k) (n k) s - f' s‖ₑ ∂m) l (𝓝 0) := by
  obtain ⟨l', hl, _, hfine'⟩ := exists_isCountablyGenerated_fine hfine
  have hfin : ∫⁻ _, ENNReal.ofReal (C + C) ∂m ≠ ∞ := by
    simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top m univ)
  have hdom := tendsto_lintegral_filter_of_dominated_convergence' (l := l') (μ := m)
    (F := fun k s ↦ ‖leftStepSum f (τ k) (n k) s - f' s‖ₑ) (f := fun _ ↦ 0)
    (fun _ ↦ ENNReal.ofReal (C + C))
    (.of_forall fun k ↦
      ((stronglyMeasurable_leftStepSum f (τ k) (n k)).aestronglyMeasurable.sub hf'm).eNorm)
    (.of_forall fun k ↦ ?_) hfin ?_
  · simpa using hdom.mono_left hl
  · filter_upwards [hm] with s hs
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
      (add_le_add (norm_leftStepSum_le hC (hτ k) (h₀ k) (hn k) hs) (norm_leftValue_le hf' hC hs)))
  · filter_upwards [hm] with s hs
    simpa using ((tendsto_leftStepSum hτ h₀ hn hfine' hs (hf' s hs)).sub_const (f' s)).eNorm

end Step

namespace MeasureTheory.VectorMeasure

variable [TopologicalSpace X] [OrderTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : VectorMeasure X F} {f f' : X → E} {a b : X}

/-- **The left values of a bounded function are integrable** on `(a, b]` against every vector
measure with finite variation there. -/
theorem integrableOn_Ioc_of_tendsto_atTop_Iio [SecondCountableTopology X]
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Icc a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) :
    μ.IntegrableOn f' (Ioc a b) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf
  have hmeas : AEStronglyMeasurable f' (μ.variation.restrict (Ioc a b)) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).1
      (isLeftContinuous_indicator_leftValue hf').stronglyMeasurable.aestronglyMeasurable
  change Integrable f' (μ.restrict (Ioc a b)).variation
  rw [variation_restrict measurableSet_Ioc]
  exact MeasureTheory.IntegrableOn.of_bound hμ.lt_top hmeas C <|
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      norm_leftValue_le hf' (fun x hx ↦ hC _ (mem_image_of_mem f hx)) hs

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G}

omit [OrderTopology X] in
/-- The integral of the step function over `(a, t]` is the sum over the grid clipped at `t`. -/
private theorem setIntegral_leftStepSum [OrderClosedTopology X] [CompleteSpace G]
    (hμ : μ.variation (Ioc a b) ≠ ∞) (f : X → E)
    {n : ℕ} {τ : ℕ → X} (hτ : Monotone τ) (h₀ : τ 0 = a) {t : X} (ht : t ≤ b) :
    ∫ᵛ s in Ioc a t, leftStepSum f τ n s ∂[B; μ] =
      ∑ i ∈ Finset.range n, B (f (τ i)) (μ (Ioc (min (τ i) t) (min (τ (i + 1)) t))) := by
  have : IsFiniteMeasure (μ.restrict (Ioc a t)).variation := by
    rw [variation_restrict measurableSet_Ioc]
    exact ⟨by simpa using (measure_mono (Ioc_subset_Ioc_right ht)).trans_lt hμ.lt_top⟩
  simp only [leftStepSum]
  rw [integral_finsetSum _ fun i _ ↦ (MeasureTheory.integrable_const _).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ measurableSet_Ioc,
    restrict_apply _ measurableSet_Ioc measurableSet_Ioc]
  congr 2
  have := hτ (Nat.zero_le i)
  ext s
  grind

variable [SecondCountableTopology X] [CompleteSpace G] {l : Filter κ} {n : κ → ℕ} {τ : κ → ℕ → X}

/-- **Left-endpoint sums converge to the integral of the left values, uniformly in time.** Let `f`
be bounded on `[a, b]`, with left values `f'` on `(a, b]`, and let `μ` be a vector measure of
finite variation on `(a, b]`. Consider grids `a = τ 0 ≤ ⋯ ≤ τ n = b` which become fine: every
`[c, d)` with `a ≤ c < d ≤ b` eventually contains a grid point. Then the sums of
`B (f (τ i)) (μ (τ i, τ (i + 1)])`, with the cells clipped at `t`, converge to the integral of `f'`
over `(a, t]`, uniformly in `t ≤ b`. -/
theorem tendstoUniformlyOn_sum_left_min_Ioc
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Icc a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d) :
    TendstoUniformlyOn (fun k t ↦ ∑ i ∈ Finset.range (n k),
      B (f (τ k i)) (μ (Ioc (min (τ k i) t) (min (τ k (i + 1)) t))))
      (fun t ↦ ∫ᵛ s in Ioc a t, f' s ∂[B; μ]) l (Iic b) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf
  replace hC (x : X) (hx : x ∈ Icc a b) : ‖f x‖ ≤ C := hC _ (mem_image_of_mem f hx)
  let ν := μ.restrict (Ioc a b)
  have hν : ν.variation = μ.variation.restrict (Ioc a b) := variation_restrict measurableSet_Ioc
  have : IsFiniteMeasure ν.variation := ⟨by simpa [hν] using hμ.lt_top⟩
  have hmem : ∀ᵐ s ∂ν.variation, s ∈ Ioc a b := hν ▸ ae_restrict_mem measurableSet_Ioc
  have hint : ν.Integrable f' := integrableOn_Ioc_of_tendsto_atTop_Iio hμ hf hf'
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
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Icc a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), B (f (τ k i)) (μ (Ioc (τ k i) (τ k (i + 1))))) l
      (𝓝 (∫ᵛ s in Ioc a b, f' s ∂[B; μ])) := by
  refine ((tendstoUniformlyOn_sum_left_min_Ioc (B := B) hμ hf hf' hτ h₀ hn hfine).tendsto_at
    (mem_Iic.2 le_rfl)).congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hle {j : ℕ} (hj : j ≤ n k) : τ k j ≤ b := hn k ▸ hτ k hj
  have hi := Finset.mem_range.1 hi
  rw [min_eq_left (hle hi.le), min_eq_left (hle hi)]

/-- **Riemann–Stieltjes sums with left endpoints.** Let `μ` be a vector measure of finite variation
on `(a, b]` with cumulative function `g`, that is, `μ (c, d] = g d - g c` in `[a, b]`. For a
bounded function `f` with left values `f'`, the sums of `B (f (τ i)) (g (τ (i + 1)) - g (τ i))`
over finer and finer grids, stopped at `t`, converge to the integral of `f'` over `(a, t]`,
uniformly in `t ∈ [a, b]`. -/
theorem tendstoUniformlyOn_sum_left_min_sub {g : X → F}
    (hg : ∀ c d, a ≤ c → c ≤ d → d ≤ b → μ (Ioc c d) = g d - g c)
    (hμ : μ.variation (Ioc a b) ≠ ∞) (hf : Bornology.IsBounded (f '' Icc a b))
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d) :
    TendstoUniformlyOn (fun k t ↦ ∑ i ∈ Finset.range (n k),
      B (f (τ k i)) (g (min (τ k (i + 1)) t) - g (min (τ k i) t)))
      (fun t ↦ ∫ᵛ s in Ioc a t, f' s ∂[B; μ]) l (Icc a b) := by
  refine ((tendstoUniformlyOn_sum_left_min_Ioc (B := B) hμ hf hf' hτ h₀ hn hfine).mono
    Icc_subset_Iic_self).congr (.of_forall fun k t ht ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hg _ _ (le_min (h₀ k ▸ hτ k i.zero_le) ht.1) (min_le_min_right t (hτ k i.le_succ))
    ((min_le_right _ _).trans ht.2)]

end MeasureTheory.VectorMeasure

namespace BoundedVariationOn

variable [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SecondCountableTopology X]
  [CompactIccSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
  {g : X → F} {y : X → E} {a b : X}

omit [SecondCountableTopology X] [CompactIccSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- In a densely ordered space, the left value of a càdlàg path is its left limit. -/
private theorem tendsto_atTop_Iio_leftLim (hy : IsCadlag y) (s : X) :
    Tendsto (fun x : Iio s ↦ y x) atTop (𝓝 (y.leftLim s)) :=
  (tendsto_comp_coe_Iio_atTop (.of_dense s)).2 (hy.tendsto_nhdsLT_leftLim s)

/-- The left limit of a càdlàg path is integrable against the Stieltjes measure of a path of
bounded variation on `[a, b]`. -/
theorem integrable_leftLim_vectorMeasureIcc (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b)
    (hy : IsCadlag y) : (hg.vectorMeasureIcc hab).Integrable y.leftLim := by
  rw [← hg.vectorMeasureIcc_restrict hab]
  exact VectorMeasure.integrableOn_Ioc_of_tendsto_atTop_Iio (measure_ne_top _ _)
    (isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc)
    fun s _ ↦ tendsto_atTop_Iio_leftLim hy s

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter κ}

/-- **Continuity in the integrator.** If the variation of `g k - h` on `[a, b]` tends to `0`, then
the integrals of the left limit of a càdlàg path against the Stieltjes measures of `g k` converge
to the integral against the Stieltjes measure of `h`, uniformly over the subsets of `(a, b]`. The
paths `g k` and `h` need not be right-continuous. -/
theorem tendstoUniformlyOn_setIntegral_leftLim_of_tendsto_eVariationOn
    {g : κ → X → F} {h : X → F} (hg : ∀ k, BoundedVariationOn (g k) (Icc a b))
    (hh : BoundedVariationOn h (Icc a b)) (hab : a ≤ b)
    (hlim : Tendsto (fun k ↦ eVariationOn (g k - h) (Icc a b)) l (𝓝 0))
    (hy : IsCadlag y) (B : E →L[ℝ] F →L[ℝ] G) :
    TendstoUniformlyOn (fun k S ↦ ∫ᵛ s in S, y.leftLim s ∂[B; (hg k).vectorMeasureIcc hab])
      (fun S ↦ ∫ᵛ s in S, y.leftLim s ∂[B; hh.vectorMeasureIcc hab]) l (𝒫 (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := a) (b := b)))
  refine VectorMeasure.tendstoUniformlyOn_setIntegral_of_tendsto_variation_sub measurableSet_Ioc
    (.of_forall fun k ↦ ((hg k).integrable_leftLim_vectorMeasureIcc hab hy).integrableOn)
    (hh.integrable_leftLim_vectorMeasureIcc hab hy).integrableOn
    (isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_image.2 fun s hs ↦
      norm_leftValue_le (fun s _ ↦ tendsto_atTop_Iio_leftLim hy s)
        (fun x hx ↦ hC _ (mem_image_of_mem y hx)) hs⟩)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun k ↦ ?_)
  rw [← (hg k).vectorMeasureIcc_sub hh hab]
  exact (measure_mono (subset_univ _)).trans
    (((hg k).sub hh).variation_vectorMeasureIcc_univ_le hab)

variable [CompleteSpace G]

/-- **Riemann–Stieltjes sums of a càdlàg path** `y` against a right-continuous path `g` of bounded
variation on `[a, b]`. Over finer and finer grids, the sums of
`B (y (τ i)) (g (τ (i + 1)) - g (τ i))` stopped at `t` converge to the integral of the left limit
`y.leftLim` over `(a, t]`, uniformly in `t ∈ [a, b]`. -/
theorem tendstoUniformlyOn_sum_left_min_sub (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b)
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Icc x b) x) (hy : IsCadlag y)
    (B : E →L[ℝ] F →L[ℝ] G) {n : κ → ℕ} {τ : κ → ℕ → X}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d) :
    TendstoUniformlyOn (fun k t ↦ ∑ i ∈ Finset.range (n k),
      B (y (τ k i)) (g (min (τ k (i + 1)) t) - g (min (τ k i) t)))
      (fun t ↦ ∫ᵛ s in Ioc a t, y.leftLim s ∂[B; hg.vectorMeasureIcc hab]) l (Icc a b) := by
  refine VectorMeasure.tendstoUniformlyOn_sum_left_min_sub (fun c d hac hcd hdb ↦ ?_)
    (measure_ne_top _ _) (isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc)
    (fun s _ ↦ tendsto_atTop_Iio_leftLim hy s) hτ h₀ hn hfine
  have hc : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
  have hd : d ∈ Icc a b := ⟨hac.trans hcd, hdb⟩
  exact hg.vectorMeasureIcc_Ioc hab (hgr c hc) (hgr d hd) hc hd hcd

/-- **Riemann–Stieltjes sums of a càdlàg path** against a right-continuous path of bounded
variation, at the final time: the sums of `B (y (τ i)) (g (τ (i + 1)) - g (τ i))` over finer and
finer grids of `[a, b]` converge to the integral of `y.leftLim` over `(a, b]`. -/
theorem tendsto_sum_left_sub (hg : BoundedVariationOn g (Icc a b)) (hab : a ≤ b)
    (hgr : ∀ x ∈ Icc a b, ContinuousWithinAt g (Icc x b) x) (hy : IsCadlag y)
    (B : E →L[ℝ] F →L[ℝ] G) {n : κ → ℕ} {τ : κ → ℕ → X}
    (hτ : ∀ k, Monotone (τ k)) (h₀ : ∀ k, τ k 0 = a) (hn : ∀ k, τ k (n k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i, τ k i ∈ Ico c d) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (n k), B (y (τ k i)) (g (τ k (i + 1)) - g (τ k i))) l
      (𝓝 (∫ᵛ s in Ioc a b, y.leftLim s ∂[B; hg.vectorMeasureIcc hab])) := by
  refine ((hg.tendstoUniformlyOn_sum_left_min_sub hab hgr hy B hτ h₀ hn hfine).tendsto_at
    (right_mem_Icc.2 hab)).congr fun k ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hle {j : ℕ} (hj : j ≤ n k) : τ k j ≤ b := hn k ▸ hτ k hj
  have hi := Finset.mem_range.1 hi
  rw [min_eq_left (hle hi.le), min_eq_left (hle hi)]

end BoundedVariationOn
