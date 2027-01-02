/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Convergence to zero of `Lᵖ` seminorms from pointwise smallness

If a family `f i` is eventually bounded almost everywhere by `δ ‖b‖ₑ` for every `δ > 0`, where `b`
has finite `Lᵖ` seminorm, then `eLpNorm (f i) p μ → 0`
(`TauCeti.tendsto_eLpNorm_zero_of_eventually_le_mul`). Taking `b = 1` on a finite measure space,
a family that eventually becomes uniformly small almost everywhere tends to `0` in every `Lᵖ`
(`TauCeti.tendsto_eLpNorm_zero_of_eventually_ae_le`). For a single function this says that a small
enough uniform bound gives a small `Lᵖ` seminorm
(`MeasureTheory.exists_pos_forall_eLpNorm_lt_of_ae_eNorm_le`). This is how uniform convergence on a
set of finite measure, or uniform convergence of a coefficient multiplying a fixed `Lᵖ` function,
is turned into convergence in `Lᵖ`. No lower bound on `p` is needed.
Conversely, a family tending to `0` in `L^∞` is eventually small almost everywhere
(`TauCeti.eventually_ae_norm_le_of_tendsto_eLpNorm_top`).

In particular, uniform convergence on a measurable set `K` is convergence in `L^∞` of the
restricted measure (`TauCeti.tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn`).

For `p ≠ 0`, if `a i • W i` converges in `Lᵖ` to an `Lᵖ` function and `a i` is eventually nonzero,
then `W i` eventually belongs to `Lᵖ`
(`MeasureTheory.MemLp.eventually_memLp_of_tendsto_eLpNorm_smul_sub`).

Convergence to zero of the `Lᵖ` seminorms passes to smaller measures, for instance to the
restriction to a smaller set (`TauCeti.tendsto_eLpNorm_zero_of_measure_le`).

The case `p = ∞` needs no finiteness of the measure. A family of fields `M ν`, depending on a
parameter `ν` in a topological space `X`, which is jointly continuous at every point of `{ν₀} × K`
for a compact set `K` and, for `ν` near `ν₀`, agrees with `M ν₀` off `K`, converges uniformly on
`K` as `ν → ν₀`
(`IsCompact.tendstoUniformlyOn_of_continuousAt`), so `M ν → M ν₀` in `L^∞`
(`TauCeti.tendsto_eLpNorm_top_sub_of_continuousAt_of_eq`). This is how a family of coefficient
fields that is only modified on a compact part of a noncompact domain is seen to depend continuously
on its parameter in `L^∞`. More generally it suffices that `M ν` becomes uniformly close to `M ν₀`
off `K` as `ν → ν₀` within a set of parameters
(`TauCeti.tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le`), as for coefficient fields that
also move on the noncompact part of the domain, but uniformly, and the compact set may even depend
on how close `M ν` is required to be to `M ν₀`
(`TauCeti.tendsto_eLpNorm_top_sub_of_forall_exists_isCompact`).

A function whose norm tends to `+∞` at a point of the closure of an open set `D` is not
essentially bounded on `D` for a measure that charges every nonempty open set
(`TauCeti.not_memLp_top_of_tendsto_norm_nhdsWithin_atTop`). In particular, a function whose norm
tends to `+∞` at a non-isolated point is not essentially bounded on any neighbourhood of it
(`TauCeti.not_memLp_top_of_tendsto_norm_nhdsNE_atTop`).

Finally, if eventually along `l` the `Lᵖ` seminorms of `f i` are at most `C g i` for every
`1 ≤ p ≤ ∞`, with one constant `C` and `g i ≥ 0`, then eventually every `f i` lies in each such
`Lᵖ`, with real `Lᵖ` norm at most `C' g i` for a constant `C'`
(`TauCeti.exists_eventually_memLp_and_toReal_eLpNorm_le`). This is how an error estimate in
`Lᵖ` that decays along a parameter, such as the pre-gluing error of Floer cylinders, is put in the
form that a Newton iteration in a Sobolev space consumes.

For a fixed function `f ∈ Lᵖ(μ)` with `p < ∞` and any `ContinuousENorm` codomain, the `Lᵖ`
seminorm of `f` restricted to sets whose measure tends to `0` tends to `0`
(`MeasureTheory.MemLp.tendsto_eLpNorm_restrict_of_tendsto_measure`).

If `ν ≤ c • μ` with `c` finite, then convergence to zero of the `Lᵖ(μ)` seminorms of a family
implies that of its `Lᵖ(ν)` seminorms (`TauCeti.tendsto_eLpNorm_zero_of_measure_le_smul`).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α ι ε ε' : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε]
  [ContinuousENorm ε] [TopologicalSpace ε'] [ContinuousENorm ε'] {p : ℝ≥0∞} {l : Filter ι}
  {f : ι → α → ε}

/-- If the `Lᵖ` seminorms of `f i` tend to `0` for a measure `μ`, then they do so for every smaller
measure, for instance for the restriction to a smaller set. -/
theorem tendsto_eLpNorm_zero_of_measure_le {ν : Measure α} (hν : ν ≤ μ)
    (h : Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) p ν) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ eLpNorm_mono_measure (f i) hν

/-- If `f i` is eventually bounded by `δ ‖b‖ₑ` for every `δ > 0`, and `b` has finite `Lᵖ` norm, then
the `Lᵖ` norm of `f i` tends to `0`. -/
theorem tendsto_eLpNorm_zero_of_eventually_le_mul {b : α → ε'} (hb : eLpNorm b p μ ≠ ∞)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ₑ ≤ δ * ‖b x‖ₑ) :
    Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hb hε.ne'
  filter_upwards [hf, h δ hδ] with i hfi hi
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hfi hi p).trans hδε.le

/-- If `ν ≤ c • μ` with `c` finite and the `Lᵖ(μ)` seminorm of `f i` tends to `0`, then so does its
`Lᵖ(ν)` seminorm. -/
theorem tendsto_eLpNorm_zero_of_measure_le_smul {ν : Measure α} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hν : ν ≤ c • μ) (h : Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) p ν) l (𝓝 0) := by
  have h' := ENNReal.Tendsto.const_mul h
    (.inr (ENNReal.rpow_ne_top_of_nonneg (y := (1 / p).toReal) ENNReal.toReal_nonneg hc))
  rw [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ ↦ zero_le)
    fun _ ↦ eLpNorm_le_of_measure_le_smul hν

/-- On a finite measure space, if for every `δ > 0` eventually `‖f i‖ₑ ≤ δ` almost everywhere, then
the `Lᵖ` norm of `f i` tends to `0`. -/
theorem tendsto_eLpNorm_zero_of_eventually_ae_le [IsFiniteMeasure μ]
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ₑ ≤ δ) :
    Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_eventually_le_mul (b := fun _ => (1 : ℝ))
    (memLp_const 1).eLpNorm_ne_top hf fun δ hδ => ?_
  filter_upwards [h δ hδ] with i hi
  filter_upwards [hi] with x hx
  simpa using hx

/-- On a finite measure space, for every `ε > 0` there is a `δ > 0` such that every function bounded
by `δ` almost everywhere has `Lᵖ` seminorm less than `ε`. -/
theorem _root_.MeasureTheory.exists_pos_forall_eLpNorm_lt_of_ae_eNorm_le {α E : Type*}
    [MeasurableSpace α] [TopologicalSpace E] [ContinuousENorm E] (μ : Measure α)
    [IsFiniteMeasure μ] (p : ℝ≥0∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ f : α → E, AEStronglyMeasurable f μ → (∀ᵐ x ∂μ, ‖f x‖ₑ ≤ δ) →
      eLpNorm f p μ < ε := by
  have hC : μ Set.univ ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε
  exact ⟨δ, hδ, fun f hf hfδ ↦ (eLpNorm_le_of_ae_eNorm_bound hf hfδ).trans_lt hδε⟩

/-- **Convergence to zero in `L^∞` gives eventual smallness almost everywhere.** If
`eLpNorm (f i) ∞ μ → 0`, then for every `δ > 0`, eventually `‖f i x‖ ≤ δ` for almost every `x`.
This is the converse of `TauCeti.tendsto_eLpNorm_zero_of_eventually_ae_le` for `p = ∞`, where no
finiteness of the measure is needed. -/
theorem eventually_ae_norm_le_of_tendsto_eLpNorm_top {G : Type*} [NormedAddCommGroup G]
    {f : ι → α → G} (hf : Tendsto (fun i ↦ eLpNorm (f i) ∞ μ) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ δ := by
  filter_upwards [hf.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with i hi
  filter_upwards [ae_le_eLpNormEssSup (f := f i)] with x hx
  rw [← ENNReal.ofReal_le_ofReal_iff hδ.le, ofReal_norm]
  exact hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hi.le)

/-- Uniform convergence on a measurable set `K` gives convergence in `L^∞(μ|_K)`. -/
theorem tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn {G : Type*} [NormedAddCommGroup G]
    {f : ι → α → G} {f₀ : α → G} {K : Set α} (hK : MeasurableSet K)
    (hf : ∀ᶠ j in l, AEStronglyMeasurable (f j) (μ.restrict K))
    (hf₀ : AEStronglyMeasurable f₀ (μ.restrict K)) (h : TendstoUniformlyOn f f₀ l K) :
    Tendsto (fun j ↦ eLpNorm (f j - f₀) ∞ (μ.restrict K)) l (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_eventually_le_mul (b := fun _ => (1 : ℝ))
    (memLp_top_const 1).eLpNorm_ne_top (hf.mono fun j hj => hj.sub hf₀) fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ (NNReal.coe_pos.2 hδ)] with j hj
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [eNorm_one, mul_one, Pi.sub_apply, ← eDist_eq_eNorm_sub, edist_comm]
  exact (edist_lt_coe.2 (hj x hx)).le

/-- **`L^∞` continuity of a family, uniformly close off compact sets.** Let `M ν` be fields on a
measurable set `S`, depending on a parameter `ν` in a topological space `X`, and suppose that for
`ν` near `ν₀` within a set `s` of parameters the field `M ν` is almost everywhere strongly
measurable on `S`. If for every `ε > 0` there is a compact set `K` at every point of `{ν₀} × K` of
which the family is jointly continuous in `(ν, z)`, and off which `M ν` is eventually within `ε` of
`M ν₀` at the points of `S`, then `M ν → M ν₀` in `L^∞(S)` as `ν → ν₀` within `s`. The compact set
may grow as `ε` shrinks, as for fields on a domain with an end along which the family converges
uniformly only far out. -/
theorem tendsto_eLpNorm_top_sub_of_forall_exists_isCompact {X α E : Type*}
    [TopologicalSpace X] [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {M : X → α → E} {S : Set α} (hS : MeasurableSet S)
    {s : Set X} {ν₀ : X} (h₀ : ν₀ ∈ s)
    (hmeas : ∀ᶠ ν in 𝓝[s] ν₀, AEStronglyMeasurable (M ν) (μ.restrict S))
    (hK : ∀ ε > (0 : ℝ), ∃ K : Set α, IsCompact K ∧
      (∀ z ∈ K, ContinuousAt (Function.uncurry M) (ν₀, z)) ∧
        ∀ᶠ ν in 𝓝[s] ν₀, ∀ z ∈ S, z ∉ K → ‖M ν z - M ν₀ z‖ ≤ ε) :
    Tendsto (fun ν => eLpNorm (M ν - M ν₀) ∞ (μ.restrict S)) (𝓝[s] ν₀) (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_eventually_le_mul (b := fun _ => (1 : ℝ))
    (memLp_top_const 1).eLpNorm_ne_top
    (hmeas.mono fun ν hν => hν.sub (hmeas.self_of_nhdsWithin h₀)) fun δ hδ => ?_
  obtain ⟨K, hKc, hM, hout⟩ := hK δ (NNReal.coe_pos.2 hδ)
  -- On the compact set `K` the family converges uniformly.
  filter_upwards [nhdsWithin_le_nhds (hKc.tendstoUniformlyOn_of_continuousAt hM _
    (Metric.dist_mem_uniformity (NNReal.coe_pos.2 hδ))), hout] with ν hν hνK
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [eNorm_one, mul_one, Pi.sub_apply, ← eDist_eq_eNorm_sub]
  by_cases hzK : z ∈ K
  · exact (edist_lt_coe.2 (by simpa [nnDist_comm] using hν z hzK)).le
  · refine edist_le_coe.2 ?_
    rw [← NNReal.coe_le_coe, coe_nnDist, dist_eq_norm]
    exact hνK z hz hzK

/-- **`L^∞` continuity of a family, uniformly close off a compact set.** Let `M ν` be fields on a
measurable set `S`, depending on a parameter `ν` in a topological space `X`, which are jointly
continuous in `(ν, z)` at every point of `{ν₀} × K` for a compact set `K`. Suppose that for `ν`
near `ν₀` within a set `s` of parameters the field `M ν` is almost everywhere strongly measurable on
`S`, and that for every `ε > 0` it is eventually within `ε` of `M ν₀` at the points of `S` outside
`K`. Then `M ν → M ν₀` in `L^∞(S)` as `ν → ν₀` within `s`. -/
theorem tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le {X α E : Type*}
    [TopologicalSpace X] [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {M : X → α → E} {S K : Set α} (hS : MeasurableSet S) (hK : IsCompact K)
    {s : Set X} {ν₀ : X} (h₀ : ν₀ ∈ s)
    (hmeas : ∀ᶠ ν in 𝓝[s] ν₀, AEStronglyMeasurable (M ν) (μ.restrict S))
    (hM : ∀ z ∈ K, ContinuousAt (Function.uncurry M) (ν₀, z))
    (hout : ∀ ε > (0 : ℝ), ∀ᶠ ν in 𝓝[s] ν₀, ∀ z ∈ S, z ∉ K → ‖M ν z - M ν₀ z‖ ≤ ε) :
    Tendsto (fun ν => eLpNorm (M ν - M ν₀) ∞ (μ.restrict S)) (𝓝[s] ν₀) (𝓝 0) :=
  tendsto_eLpNorm_top_sub_of_forall_exists_isCompact hS h₀ hmeas fun ε hε =>
    ⟨K, hK, hM, hout ε hε⟩

/-- **`L^∞` continuity of a family modified on a compact set.** Let `M ν` be fields on a
measurable set `S`, depending on a parameter `ν` in a topological space `X`, which are jointly
continuous in `(ν, z)` at every point of `{ν₀} × K` for a compact set `K`. Suppose that for `ν`
near `ν₀` the field `M ν` is almost everywhere strongly measurable on `S` and agrees with `M ν₀` at
the points of `S` outside `K`. Then `M ν → M ν₀` in `L^∞(S)` as `ν → ν₀`. -/
theorem tendsto_eLpNorm_top_sub_of_continuousAt_of_eq {X α E : Type*} [TopologicalSpace X]
    [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {M : X → α → E} {S K : Set α} (hS : MeasurableSet S) (hK : IsCompact K)
    {ν₀ : X} (hmeas : ∀ᶠ ν in 𝓝 ν₀, AEStronglyMeasurable (M ν) (μ.restrict S))
    (hM : ∀ z ∈ K, ContinuousAt (Function.uncurry M) (ν₀, z))
    (heq : ∀ᶠ ν in 𝓝 ν₀, ∀ z ∈ S, z ∉ K → M ν z = M ν₀ z) :
    Tendsto (fun ν => eLpNorm (M ν - M ν₀) ∞ (μ.restrict S)) (𝓝 ν₀) (𝓝 0) := by
  rw [← nhdsWithin_univ] at hmeas heq ⊢
  exact tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le hS hK (Set.mem_univ ν₀) hmeas hM
    fun ε hε =>
      heq.mono fun ν hν z hz hzK => by rw [hν z hz hzK, sub_self, norm_zero]; exact hε.le

/-- A function whose norm tends to `+∞` at a point of the closure of an open set `D` is not
essentially bounded on `D`, for a measure positive on nonempty open sets. -/
theorem not_memLp_top_of_tendsto_norm_nhdsWithin_atTop {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [NormedAddCommGroup E] {D : Set X} (hD : IsOpen D) {b : X} (hb : b ∈ closure D) {f : X → E}
    (hf : Tendsto (fun x ↦ ‖f x‖) (𝓝[D] b) atTop) :
    ¬ MemLp f ∞ (μ.restrict D) := by
  intro h
  let M := eLpNormEssSup f (μ.restrict D)
  have hM : M < (⊤ : ℝ≥0∞) := by
    have htop := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at htop
    · exact htop
    · exact h.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂μ, z ∈ D → ‖f z‖ₑ ≤ M :=
    (ae_restrict_iff' hD.measurableSet).1 ae_le_eLpNormEssSup
  obtain ⟨U, hU, hbU, hsub⟩ := mem_nhdsWithin.1 (hf (eventually_gt_atTop M.toReal))
  have hne := mem_closure_iff.1 hb U hU hbU
  refine ((hU.inter hD).measure_pos μ hne).ne'
    (measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hbound))
  intro hle
  have hreal := ENNReal.toReal_mono hM.ne (hle hz.2)
  rw [toReal_eNorm] at hreal
  exact (not_lt_of_ge hreal) (hsub hz)

/-- A function whose norm tends to `+∞` at a non-isolated point `b` is not essentially bounded on
any neighbourhood of `b`, for a measure positive on nonempty open sets. -/
theorem not_memLp_top_of_tendsto_norm_nhdsNE_atTop {X E : Type*} [TopologicalSpace X]
    [T1Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] [NormedAddCommGroup E] {b : X} [(𝓝[≠] b).NeBot] {s : Set X}
    (hs : s ∈ 𝓝 b) {f : X → E} (hf : Tendsto (fun x ↦ ‖f x‖) (𝓝[≠] b) atTop) :
    ¬ MemLp f ∞ (μ.restrict s) := by
  -- Apply `not_memLp_top_of_tendsto_norm_nhdsWithin_atTop` to the punctured interior of `s`,
  -- along which the filter at `b` is the punctured neighbourhood filter.
  have hD : 𝓝[interior s \ {b}] b = 𝓝[≠] b := by
    rw [sdiff_eq]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hs))
  refine fun h ↦ not_memLp_top_of_tendsto_norm_nhdsWithin_atTop (μ := μ)
    (isOpen_interior.sdiff isClosed_singleton)
    (mem_closure_iff_nhdsWithin_neBot.2 (hD ▸ inferInstance)) (hD ▸ hf) ?_
  exact h.mono_measure (Measure.restrict_mono (Set.sdiff_subset.trans interior_subset) le_rfl)

/-- If, eventually along `l`, the `Lᵖ` seminorms of `f i` are at most `C g i` for every
`1 ≤ p ≤ ∞`, with the same constant `C` and with `g i ≥ 0`, then eventually every `f i` lies in
each such `Lᵖ`, with real `Lᵖ` norm at most `C' g i` for some constant `C'`. -/
theorem exists_eventually_memLp_and_toReal_eLpNorm_le {g : ι → ℝ} {C : ℝ}
    (hf : ∀ᶠ i in l, ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm (f i) p μ ≤ ENNReal.ofReal (C * g i))
    (hg : ∀ᶠ i in l, 0 ≤ g i) :
    ∃ C', ∀ᶠ i in l, ∀ p : ℝ≥0∞, 1 ≤ p →
      MemLp (f i) p μ ∧ (eLpNorm (f i) p μ).toReal ≤ C' * g i := by
  refine ⟨max C 0, (hf.and hg).mono fun i ⟨hi, hgi⟩ p hp ↦ ?_⟩
  have hle := (hi p hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hgi))
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hle.trans_lt ENNReal.ofReal_lt_top), ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩

end TauCeti

/-- The `Lᵖ` seminorm of a fixed `Lᵖ` function on sets whose measure tends to zero tends to zero,
for `p < ∞`. -/
theorem MeasureTheory.MemLp.tendsto_eLpNorm_restrict_of_tendsto_measure {α E ι : Type*}
    {_ : MeasurableSpace α} [TopologicalSpace E] [ContinuousENorm E] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → E} (hf : MemLp f p μ) (hp_top : p ≠ ∞) {l : Filter ι} {s : ι → Set α}
    (h : Tendsto (fun i ↦ μ (s i)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm f p (μ.restrict (s i))) l (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp_rw [eLpNorm_exponent_zero hf.aestronglyMeasurable.restrict]
    exact tendsto_const_nhds
  · have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≠ ∞ :=
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hf.eLpNorm_lt_top).ne
    simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable.restrict]
    simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hp')] using
      (tendsto_setLIntegral_zero hfin h).ennrpow_const (1 / p.toReal)

/-- For `p ≠ 0`, if `a i • W i` converges in `Lᵖ` to `g ∈ Lᵖ` and the scalars are eventually
nonzero, then `W i` eventually belongs to `Lᵖ`. -/
theorem MeasureTheory.MemLp.eventually_memLp_of_tendsto_eLpNorm_smul_sub
    {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {a : ι → 𝕜} {W : ι → α → E} {g : α → E} (hg : MemLp g p μ)
    (hp : p ≠ 0) (ha : ∀ᶠ i in l, a i ≠ 0)
    (hlim : Tendsto (fun i ↦ eLpNorm (a i • W i - g) p μ) l (𝓝 0)) :
    ∀ᶠ i in l, MemLp (W i) p μ := by
  filter_upwards [hlim.eventually_lt_const ENNReal.zero_lt_top, ha] with i hi hi'
  have hr : MemLp (a i • W i - g) p μ := (memLp_iff_eLpNorm_of_ne_zero hp).2 hi
  simpa only [sub_add_cancel, inv_smul_smul₀ hi'] using (hr.add hg).const_smul (a i)⁻¹
