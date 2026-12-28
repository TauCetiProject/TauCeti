/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.MeasureTheory.Measure.Tight.Completion
import TauCeti.Topology.ContinuousMap.Bounded.Lipschitz.Basic

/-!
# Uniform bounded-Lipschitz characterization of outer weak convergence

When a Borel probability measure `L` on a pseudometric space `E` is concentrated on a separable
set (in particular, when `L` is tight), Hoffmann-Jørgensen weak convergence
`TauCeti.TendstoInOuterDistribution X l L μ` is equivalent to uniform convergence of the outer
integrals over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`:
```text
⨆ f ∈ BL₁, |outerIntegral (μ i) (f ∘ X i) - ∫ x, f x ∂L| → 0.
```
Since `BL₁` is closed under negation, uniform convergence over `BL₁` already implies convergence
of both outer and inner integrals and hence asymptotic measurability
(`TauCeti.TendstoInOuterDistribution.tendsto_outerIntegral_sub_innerIntegral`).

For the forward direction, `E` is mapped isometrically into its completion `Completion E`, where
the pushforward of `L` is concentrated on a closed separable (hence Polish) subspace and is
therefore tight (`TopologicalSpace.IsSeparable.isTightMeasureSet_singleton_map_completion`).
Extending each `f ∈ BL₁` to `Completion E` and applying the Arzelà–Ascoli theorem on a compact
set of large mass produces a finite uniform approximation of `BL₁`
(`IsCompact.exists_finset_approx_completion_extension`), and the closed-set portmanteau theorem
controls the remaining tail.

## Main results

* `TauCeti.bddAbove_range_abs_outerIntegral_sub_integral_boundedLipschitz`: the `BL₁`
  discrepancies are bounded above (by `2`).
* `TauCeti.abs_outerIntegral_sub_integral_le_iSup_boundedLipschitz`: each admissible `f ∈ BL₁`
  has discrepancy bounded by the `BL₁` supremum.
* `Filter.Tendsto.tendstoInOuterDistribution_of_iSup_boundedLipschitz`: uniform convergence of
  outer integrals over `BL₁` implies weak convergence on any extended pseudometric space (without
  any separability assumption on `L`).
* `TauCeti.TendstoInOuterDistribution.tendsto_iSup_boundedLipschitz`: weak convergence to a limit
  concentrated on a separable set implies uniform convergence over `BL₁`.
* `TauCeti.tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz`: the equivalence for a
  limit concentrated on a separable set.
* `MeasureTheory.IsTightMeasureSet.tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz`:
  the equivalence for a tight limit.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.12, Theorem 1.12.2, p. 73.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

section PseudoEMetric

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The discrepancies `|outerIntegral ν (f ∘ Y) - ∫ f dL|` over the unit ball `BL₁` of
`1`-Lipschitz functions bounded by `1` are bounded above (by `2`). -/
theorem bddAbove_range_abs_outerIntegral_sub_integral_boundedLipschitz {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν] {L : Measure E}
    [IsProbabilityMeasure L] (Y : Ω₀ → E) :
    BddAbove (range fun u : {u : E →ᵇ ℝ // ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} ↦
      |outerIntegral ν (fun ω ↦ u.val (Y ω)) - ∫ x, u.val x ∂L|) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 : |outerIntegral ν (fun ω ↦ u.val (Y ω))| ≤ 1 :=
    (u.val.abs_outerIntegral_comp_le_norm Y).trans u.property.1
  have h2 : |∫ x, u.val x ∂L| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (u.val.norm_integral_le_norm L).trans u.property.1
  linarith [abs_sub (outerIntegral ν (fun ω ↦ u.val (Y ω))) (∫ x, u.val x ∂L)]

/-- Each admissible `f ∈ BL₁` has discrepancy `|outerIntegral ν (f ∘ Y) - ∫ f dL|` bounded by
the `BL₁` supremum. -/
theorem abs_outerIntegral_sub_integral_le_iSup_boundedLipschitz {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsProbabilityMeasure ν] {L : Measure E}
    [IsProbabilityMeasure L] (Y : Ω₀ → E) {f : E →ᵇ ℝ} (hf_norm : ‖f‖ ≤ 1)
    (hf_lip : LipschitzWith 1 f) :
    |outerIntegral ν (fun ω ↦ f (Y ω)) - ∫ x, f x ∂L| ≤
      ⨆ u : {u : E →ᵇ ℝ // ‖u‖ ≤ 1 ∧ LipschitzWith 1 u},
        |outerIntegral ν (fun ω ↦ u.val (Y ω)) - ∫ x, u.val x ∂L| :=
  le_ciSup (bddAbove_range_abs_outerIntegral_sub_integral_boundedLipschitz Y)
    ⟨f, hf_norm, hf_lip⟩

/-- **Bounded-Lipschitz criterion (sufficiency)**: if the outer integrals of `f ∘ X i` converge
to `∫ f dL` uniformly over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`, then
`X i` converges weakly to `L` in the sense of Hoffmann-Jørgensen. No separability assumption on
`L` is needed for this direction, and `E` may be any extended pseudometric space. -/
theorem _root_.Filter.Tendsto.tendstoInOuterDistribution_of_iSup_boundedLipschitz
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} [IsProbabilityMeasure L]
    (h : Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0)) :
    TendstoInOuterDistribution X l L μ := by
  refine tendstoInOuterDistribution_iff_forall_lipschitz.2 fun g ⟨K, hK⟩ ↦ ?_
  obtain ⟨c, f, hcpos, hf_norm, hf_lip, hcf⟩ :=
    hK.exists_pos_smul_norm_le_one_lipschitzWith_one
  have hf_lim :
      Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 (∫ x, f x ∂L)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi
    rw [Real.dist_eq]
    have hle := abs_outerIntegral_sub_integral_le_iSup_boundedLipschitz (ν := μ i) (L := L)
      (X i) hf_norm hf_lip
    have hi' : abs (⨆ u : {u : E →ᵇ ℝ // ‖u‖ ≤ 1 ∧ LipschitzWith 1 u},
        |outerIntegral (μ i) (fun ω ↦ u.val (X i ω)) - ∫ x, u.val x ∂L|) < ε := by
      simpa [Real.dist_eq] using hi
    exact hle.trans_lt ((le_abs_self _).trans_lt hi')
  have hmul := hf_lim.const_mul c
  have hleft : (fun i ↦ c * outerIntegral (μ i) (fun ω ↦ f (X i ω))) =
      fun i ↦ outerIntegral (μ i) (fun ω ↦ g (X i ω)) := by
    ext i
    rw [← outerIntegral_const_mul (μ i) hcpos.le, ← hcf]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hright : c * ∫ x, f x ∂L = ∫ x, g x ∂L := by
    rw [← integral_const_mul, ← hcf]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rwa [hleft, hright] at hmul

end PseudoEMetric

section Helpers

variable {E : Type*} [PseudoMetricSpace E]

/-- A Borel probability measure `L` on `E` concentrated on a separable set pushes forward to a tight
measure on `UniformSpace.Completion E`, so for every `δ > 0` there is a nonempty compact
`K ⊆ Completion E` whose preimage complement has `L`-measure `< δ`. -/
private theorem exists_compact_completion_measure_compl_lt [MeasurableSpace E]
    [OpensMeasurableSpace E] {L : Measure E} [IsProbabilityMeasure L]
    (hsep : ∃ S : Set E, TopologicalSpace.IsSeparable S ∧ L S = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set (UniformSpace.Completion E), IsCompact K ∧ K.Nonempty ∧
      L (((↑) : E → UniformSpace.Completion E) ⁻¹' Kᶜ) < ENNReal.ofReal δ := by
  obtain ⟨S, hS_sep, hSL⟩ := hsep
  let : MeasurableSpace (UniformSpace.Completion E) := borel _
  have : BorelSpace (UniformSpace.Completion E) := ⟨rfl⟩
  let ι : E → UniformSpace.Completion E := (↑)
  have hι_cont : Continuous ι := UniformSpace.Completion.continuous_coe E
  have htight := hS_sep.isTightMeasureSet_singleton_map_completion (hSL.trans measure_univ.symm)
  let δ' : ℝ≥0∞ := min (ENNReal.ofReal δ) (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min (ENNReal.ofReal_pos.2 hδ) (by simp)
  obtain ⟨K, hK_comp, hK_le⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    htight (δ' / 2) (ENNReal.div_pos hδ'_pos.ne' (by norm_num))
  have hK_compl_lt : (L.map ι) Kᶜ < δ' :=
    (hK_le _ rfl).trans_lt <| ENNReal.half_lt_self hδ'_pos.ne'
      (lt_of_le_of_lt (min_le_right _ _) (by simp)).ne
  have hK_ne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, compl_empty, measure_univ] at hK_compl_lt
    exact (hK_compl_lt.trans_le (min_le_right _ _)).not_ge (by norm_num)
  refine ⟨K, hK_comp, hK_ne, ?_⟩
  rw [← Measure.map_apply hι_cont.measurable hK_comp.isClosed.measurableSet.compl]
  exact hK_compl_lt.trans_le (min_le_left _ _)

/-- Pointwise bound on `|f x - g x|` when the extensions of `f, g ∈ BL₁` differ by `< η` on a
nonempty compact set `K ⊆ Completion E`. -/
private theorem abs_sub_le_of_completion_approx {K : Set (UniformSpace.Completion E)}
    (hKne : K.Nonempty) {f g : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}} {η : ℝ}
    (hη : 0 < η)
    (hfg : ∀ y ∈ K, dist (UniformSpace.Completion.extension f.val y)
      (UniformSpace.Completion.extension g.val y) < η) (x : E) :
    |f.val x - g.val x| ≤ 3 * η +
      2 * {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}.indicator 1 x := by
  by_cases hx : η ≤ Metric.infDist (x : UniformSpace.Completion E) K
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    have hf : |f.val x| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (f.val.norm_coe_le_norm x).trans f.property.1
    have hg : |g.val x| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (g.val.norm_coe_le_norm x).trans g.property.1
    linarith [abs_sub (f.val x) (g.val x)]
  · rw [indicator_of_notMem hx, mul_zero, add_zero, ← Real.dist_eq]
    obtain ⟨y, hyK, hy⟩ := (Metric.infDist_lt_iff hKne).1 (not_le.1 hx)
    have hfl := f.property.2.completion_extension.dist_le_mul (x : UniformSpace.Completion E) y
    have hgl := g.property.2.completion_extension.dist_le_mul y (x : UniformSpace.Completion E)
    rw [UniformSpace.Completion.extension_coe f.property.2.uniformContinuous,
      NNReal.coe_one, one_mul] at hfl
    rw [UniformSpace.Completion.extension_coe g.property.2.uniformContinuous,
      NNReal.coe_one, one_mul, dist_comm y] at hgl
    have htri := dist_triangle4 (f.val x) (UniformSpace.Completion.extension f.val y)
      (UniformSpace.Completion.extension g.val y) (g.val x)
    linarith [hfl.trans_lt hy, hgl.trans_lt hy, hfg y hyK]

/-- Outer-integral difference bound for `f, g ∈ BL₁` approximated on a nonempty compact
`K ⊆ Completion E`. -/
private theorem abs_outerIntegral_sub_le_of_completion_approx {Ω' : Type*} [MeasurableSpace Ω']
    {ρ : Measure Ω'} [IsProbabilityMeasure ρ] {Z : Ω' → E} {K : Set (UniformSpace.Completion E)}
    (hKne : K.Nonempty) {η δ : ℝ} (hη : 0 < η)
    {f g : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}}
    (hfg : ∀ y ∈ K, dist (UniformSpace.Completion.extension f.val y)
      (UniformSpace.Completion.extension g.val y) < η)
    (hρC : ρ.real (Z ⁻¹' {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}) ≤ δ) :
    |outerIntegral ρ (fun ω ↦ f.val (Z ω)) - outerIntegral ρ (fun ω ↦ g.val (Z ω))| ≤
      3 * η + 2 * δ := by
  have hpt := abs_sub_le_of_completion_approx hKne hη hfg
  have hb := abs_outerIntegral_sub_le_of_abs_sub_le_add_indicator
    (f.val.exists_comp_le ρ Z) (f.val.exists_le_comp ρ Z)
    (a := 3 * η) (b := 2) zero_le_two
    (S := Z ⁻¹' {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}) fun ω ↦
      (hpt (Z ω)).trans_eq (by
        by_cases hω : η ≤ Metric.infDist (Z ω : UniformSpace.Completion E) K <;> simp [hω])
  simp only [probReal_univ, mul_one] at hb
  linarith

/-- Transferring a closeness estimate on `g ∈ BL₁` to any `f ∈ BL₁` approximated by `g` on `K`. -/
private theorem abs_outerIntegral_sub_integral_le_of_approx {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure Ω₀} [IsProbabilityMeasure ν]
    {L : Measure E} [IsProbabilityMeasure L] {Y : Ω₀ → E} {K : Set (UniformSpace.Completion E)}
    (hKne : K.Nonempty) {η δ : ℝ} (hη : 0 < η)
    {f g : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}}
    (hfg : ∀ y ∈ K, dist (UniformSpace.Completion.extension f.val y)
      (UniformSpace.Completion.extension g.val y) < η)
    (hνC : ν.real (Y ⁻¹' {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}) ≤ δ)
    (hLC : L.real {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K} ≤ δ)
    (hg : |outerIntegral ν (fun ω ↦ g.val (Y ω)) - ∫ x, g.val x ∂L| < η) :
    |outerIntegral ν (fun ω ↦ f.val (Y ω)) - ∫ x, f.val x ∂L| ≤ 7 * η + 4 * δ := by
  have hout := abs_outerIntegral_sub_le_of_completion_approx hKne hη hfg hνC
  have hint : |∫ x, f.val x ∂L - ∫ x, g.val x ∂L| ≤ 3 * η + 2 * δ := by
    rw [← outerIntegral_eq_integral_of_measurable f.val.continuous.measurable (f.val.integrable L),
      ← outerIntegral_eq_integral_of_measurable g.val.continuous.measurable (g.val.integrable L)]
    exact abs_outerIntegral_sub_le_of_completion_approx (Z := id) hKne hη hfg hLC
  have htri := dist_triangle4_right (outerIntegral ν (fun ω ↦ f.val (Y ω))) (∫ x, f.val x ∂L)
    (outerIntegral ν (fun ω ↦ g.val (Y ω))) (∫ x, g.val x ∂L)
  simp only [Real.dist_eq] at htri
  linarith

end Helpers

section BoundedLipschitz

variable {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} [IsProbabilityMeasure L]

/-- **Bounded-Lipschitz criterion (necessity)**: if `X i` converges weakly to a Borel probability
measure `L` concentrated on a separable set, then the outer integrals of `f ∘ X i` converge to
`∫ f dL` uniformly over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`. -/
theorem TendstoInOuterDistribution.tendsto_iSup_boundedLipschitz
    (h : TendstoInOuterDistribution X l L μ)
    (hsep : ∃ S : Set E, TopologicalSpace.IsSeparable S ∧ L S = 1) :
    Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 15
  let δ : ℝ := ε / 9
  have hη : 0 < η := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK_comp, hK_ne, hKL⟩ := exists_compact_completion_measure_compl_lt hsep hδ
  obtain ⟨F, hF⟩ := hK_comp.exists_finset_approx_completion_extension (F := ℝ) 1 1 hη
  let C : Set E := {x : E | η ≤ Metric.infDist (x : UniformSpace.Completion E) K}
  have hC_closed : IsClosed C :=
    isClosed_le continuous_const
      ((Metric.continuous_infDist_pt K).comp (UniformSpace.Completion.continuous_coe E))
  have hC_sub : C ⊆ ((↑) : E → UniformSpace.Completion E) ⁻¹' Kᶜ := fun x hx hmem ↦
    (Metric.infDist_zero_of_mem hmem ▸ hx : η ≤ 0).not_gt hη
  have hLC_lt : L C < ENNReal.ofReal δ := (measure_mono hC_sub).trans_lt hKL
  have hLC_real : L.real C ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le hLC_lt.le
  have hev_C : ∀ᶠ i in l, (μ i).real (X i ⁻¹' C) ≤ δ := by
    filter_upwards [eventually_lt_of_limsup_lt
      ((h.limsup_measure_preimage_le hC_closed).trans_lt hLC_lt)] with i hi
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hi.le
  have hev_F : ∀ᶠ i in l, ∀ g ∈ F,
      |outerIntegral (μ i) (fun ω ↦ g.val (X i ω)) - ∫ x, g.val x ∂L| < η :=
    (Filter.eventually_all_finset F).2 fun g _ ↦ by
      simpa [Real.dist_eq] using
        Metric.tendsto_nhds.1 (tendstoInOuterDistribution_iff.1 h g.val) η hη
  have h0_norm : ‖(0 : E →ᵇ ℝ)‖ ≤ 1 := by simp
  have h0_lip : LipschitzWith 1 (0 : E →ᵇ ℝ) := by
    simpa only [FunLike.coe_zero, Pi.zero_def] using
      (LipschitzWith.const (0 : ℝ)).weaken zero_le_one
  have : Nonempty {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f} := ⟨⟨0, h0_norm, h0_lip⟩⟩
  filter_upwards [hev_C, hev_F] with i hiC hiF
  have hsup_nonneg : 0 ≤ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L| :=
    (abs_nonneg _).trans
      (abs_outerIntegral_sub_integral_le_iSup_boundedLipschitz (ν := μ i) (L := L)
        (X i) h0_norm h0_lip)
  have hsup_le : (⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) ≤ 7 * η + 4 * δ :=
    ciSup_le fun f ↦
      let ⟨g, hgF, hfgK⟩ := hF f
      abs_outerIntegral_sub_integral_le_of_approx hK_ne hη hfgK hiC hLC_real (hiF g hgF)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  exact hsup_le.trans_lt (by dsimp only [η, δ]; linarith)

/-- **Bounded-Lipschitz characterization of outer weak convergence** (van der Vaart–Wellner,
Theorem 1.12.2): when the Borel probability limit `L` is concentrated on a separable set,
`TendstoInOuterDistribution X l L μ` is equivalent to uniform convergence of outer integrals
over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`. -/
theorem tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz
    (hsep : ∃ S : Set E, TopologicalSpace.IsSeparable S ∧ L S = 1) :
    TendstoInOuterDistribution X l L μ ↔
      Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
        |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_iSup_boundedLipschitz hsep,
    Filter.Tendsto.tendstoInOuterDistribution_of_iSup_boundedLipschitz⟩

end BoundedLipschitz

end TauCeti

namespace MeasureTheory.IsTightMeasureSet

open TauCeti

/-- **Bounded-Lipschitz characterization for a tight limit**: if `L` is a tight Borel probability
measure on `E`, then `TendstoInOuterDistribution X l L μ` is equivalent to uniform convergence of
outer integrals over the unit ball `BL₁`. -/
theorem tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz
    {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} [IsProbabilityMeasure L]
    (hL : IsTightMeasureSet {L}) :
    TendstoInOuterDistribution X l L μ ↔
      Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
        |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0) := by
  obtain ⟨K, hKc, -, hKL⟩ := hL.exists_seq_isCompact_measure_compl_le
  refine TauCeti.tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz
    ⟨⋃ j, closure (K j), .iUnion fun j ↦ (hKc j).isSeparable.closure, ?_⟩
  have hcompl : L (⋃ j, closure (K j))ᶜ = 0 := le_antisymm
    ((measure_mono (compl_subset_compl.2 (iUnion_mono fun _ ↦ subset_closure))).trans
      (hKL L rfl).le) zero_le
  exact (prob_compl_eq_zero_iff (.iUnion fun _ ↦ isClosed_closure.measurableSet)).1 hcompl

end MeasureTheory.IsTightMeasureSet
