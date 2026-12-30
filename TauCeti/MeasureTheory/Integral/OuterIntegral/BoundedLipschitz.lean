/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Measure.Tight.Law
import TauCeti.Topology.ContinuousMap.Bounded.Lipschitz.Basic

/-!
# Uniform bounded-Lipschitz characterization of outer weak convergence

When a finite Borel measure `L` on a pseudometric space `E` is concentrated on a separable set
(`L S = L univ`; in particular, when `L` is tight), Hoffmann-Jørgensen weak convergence
`TauCeti.TendstoInOuterDistribution X l L μ` is equivalent to uniform convergence of the outer
integrals over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`:
```text
⨆ f ∈ BL₁, |outerIntegral (μ i) (f ∘ X i) - ∫ x, f x ∂L| → 0.
```
Since `BL₁` is closed under negation, uniform convergence over `BL₁` already implies convergence
of both outer and inner integrals and hence asymptotic measurability
(`TauCeti.TendstoInOuterDistribution.tendsto_outerIntegral_sub_innerIntegral`).

For the forward direction, `E` is mapped isometrically into its completion `Completion E`, where
`TauCeti.TendstoInOuterDistribution.comp`,
`MeasureTheory.AEStronglyMeasurable.isTightMeasureSet_map`, and
`TauCeti.TendstoInOuterDistribution.isAsymptoticallyTight` produce nonempty compact subsets of
`Completion E` with asymptotically small tails, while
`TauCeti.TendstoInOuterDistribution.measure_le_of_eventually_measureReal_le` controls the limit
tail. Extending each `f ∈ BL₁` to `Completion E` and applying the Arzelà–Ascoli theorem on such a
compact set produces a finite uniform approximation of `BL₁`
(`IsCompact.exists_finset_approx_completion_extension`), and
`LipschitzWith.dist_le_of_completion_extension` combines the compact and tail estimates.

## Main results

* `TauCeti.bddAbove_range_abs_outerIntegral_sub_integral_boundedLipschitz`: the `BL₁`
  discrepancies are bounded above (by `ν.real univ + L.real univ`).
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

variable {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]

/-- The discrepancies `|outerIntegral ν (f ∘ Y) - ∫ f dL|` over the unit ball `BL₁` of
`1`-Lipschitz functions bounded by `1` are bounded above (by `ν.real univ + L.real univ`). -/
theorem bddAbove_range_abs_outerIntegral_sub_integral_boundedLipschitz {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsFiniteMeasure ν] {L : Measure E}
    [IsFiniteMeasure L] (Y : Ω₀ → E) :
    BddAbove (range fun u : {u : E →ᵇ ℝ // ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} ↦
      |outerIntegral ν (fun ω ↦ u.val (Y ω)) - ∫ x, u.val x ∂L|) := by
  refine ⟨ν.real univ + L.real univ, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 : |outerIntegral ν (fun ω ↦ u.val (Y ω))| ≤ ν.real univ := by
    simpa only [mul_one] using (u.val.abs_outerIntegral_comp_le_mul_norm Y).trans
      (mul_le_mul_of_nonneg_left u.property.1 measureReal_nonneg)
  have h2 : |∫ x, u.val x ∂L| ≤ L.real univ := by
    simpa only [Real.norm_eq_abs, one_mul] using
      norm_integral_le_of_norm_le_const (μ := L)
        (ae_of_all _ fun x ↦ (u.val.norm_coe_le_norm x).trans u.property.1)
  linarith [abs_sub (outerIntegral ν (fun ω ↦ u.val (Y ω))) (∫ x, u.val x ∂L)]

/-- Each admissible `f ∈ BL₁` has discrepancy `|outerIntegral ν (f ∘ Y) - ∫ f dL|` bounded by
the `BL₁` supremum. -/
theorem abs_outerIntegral_sub_integral_le_iSup_boundedLipschitz {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsFiniteMeasure ν] {L : Measure E}
    [IsFiniteMeasure L] (Y : Ω₀ → E) {f : E →ᵇ ℝ} (hf_norm : ‖f‖ ≤ 1)
    (hf_lip : LipschitzWith 1 f) :
    |outerIntegral ν (fun ω ↦ f (Y ω)) - ∫ x, f x ∂L| ≤
      ⨆ u : {u : E →ᵇ ℝ // ‖u‖ ≤ 1 ∧ LipschitzWith 1 u},
        |outerIntegral ν (fun ω ↦ u.val (Y ω)) - ∫ x, u.val x ∂L| :=
  le_ciSup (bddAbove_range_abs_outerIntegral_sub_integral_boundedLipschitz Y)
    ⟨f, hf_norm, hf_lip⟩

/-- **Bounded-Lipschitz criterion (sufficiency)**: if `L` is a finite measure and the outer
integrals of `f ∘ X i` converge to `∫ f dL` uniformly over the unit ball `BL₁` of `1`-Lipschitz
functions bounded by `1`, then `X i` converges weakly to `L` in the sense of Hoffmann-Jørgensen.
No separability or normalization assumption on `L` is needed for this direction, and `E` may be
any extended pseudometric space. -/
theorem _root_.Filter.Tendsto.tendstoInOuterDistribution_of_iSup_boundedLipschitz
    [OpensMeasurableSpace E] {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} [IsFiniteMeasure L]
    (h : Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0)) :
    TendstoInOuterDistribution X l L μ := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendstoInOuterDistribution_iff.2 fun _ ↦ tendsto_bot
  have hLprob : IsProbabilityMeasure L := by
    have h1_lip : LipschitzWith 1 (BoundedContinuousFunction.const E (1 : ℝ)) := by
      rw [BoundedContinuousFunction.const_apply]
      exact (LipschitzWith.const (1 : ℝ)).weaken zero_le_one
    have h1 : Tendsto (fun _ : ι ↦ |1 - L.real univ|) l (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ by
        have hle := abs_outerIntegral_sub_integral_le_iSup_boundedLipschitz (ν := μ i) (L := L)
          (X i) (f := BoundedContinuousFunction.const E 1)
          ((BoundedContinuousFunction.norm_const_le 1).trans_eq norm_one) h1_lip
        simpa only [BoundedContinuousFunction.const_apply, outerIntegral_const, probReal_univ,
          integral_const, smul_eq_mul, mul_one] using hle) h
    have hreal : L.real univ = 1 := by
      have habs : |1 - L.real univ| = 0 := tendsto_nhds_unique tendsto_const_nhds h1
      linarith [abs_eq_zero.1 habs]
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 hreal⟩
  refine tendstoInOuterDistribution_iff_forall_lipschitz.2 fun g ⟨K, hK⟩ ↦ ?_
  obtain ⟨c, f, hcpos, hf_norm, hf_lip, hcf⟩ :=
    hK.exists_pos_smul_norm_le_one_lipschitzWith_one
  have hf_lim :
      Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f (X i ω))) l (𝓝 (∫ x, f x ∂L)) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun i ↦ by
        rw [Real.dist_eq]
        exact abs_outerIntegral_sub_integral_le_iSup_boundedLipschitz (ν := μ i) (L := L)
          (X i) hf_norm hf_lip)
      h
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

/-- Outer-integral difference bound for `f, g ∈ BL₁` approximated on a nonempty subset
`K ⊆ Completion E`. -/
private theorem abs_outerIntegral_sub_le_of_completion_approx {Ω' : Type*} [MeasurableSpace Ω']
    {ρ : Measure Ω'} [IsProbabilityMeasure ρ] {Z : Ω' → E} {K : Set (UniformSpace.Completion E)}
    (hKne : K.Nonempty) {η δ : ℝ}
    {f g : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}}
    (hfg : ∀ y ∈ K, dist (UniformSpace.Completion.extension f.val y)
      (UniformSpace.Completion.extension g.val y) < η)
    (hρC : ρ.real {ω | η ≤ Metric.infDist (Z ω : UniformSpace.Completion E) K} ≤ δ) :
    |outerIntegral ρ (fun ω ↦ f.val (Z ω)) - outerIntegral ρ (fun ω ↦ g.val (Z ω))| ≤
      3 * η + 2 * δ := by
  have hnorm : ‖f.val - g.val‖ ≤ 2 :=
    (norm_sub_le f.val g.val).trans (by linarith [f.property.1, g.property.1])
  have hpt (x : E) : |f.val x - g.val x| ≤ 3 * η +
      ‖f.val - g.val‖ * {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}.indicator 1
        x := by
    simpa only [Real.dist_eq, NNReal.coe_one, show ((1 : ℝ) + 1 + 1) = 3 by norm_num] using
      f.property.2.dist_le_of_completion_extension g.property.2 hKne (fun y hy ↦ (hfg y hy).le) x
  have hb := abs_outerIntegral_sub_le_of_abs_sub_le_add_indicator
    (f.val.exists_comp_le ρ Z) (f.val.exists_le_comp ρ Z)
    (a := 3 * η) (b := ‖f.val - g.val‖) (norm_nonneg _)
    (S := Z ⁻¹' {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}) fun ω ↦ by
      simpa only [← Set.indicator_comp_right, Function.comp_apply, Pi.one_comp] using hpt (Z ω)
  simp only [probReal_univ, mul_one, Set.preimage_ofPred_eq] at hb
  have hmul : ‖f.val - g.val‖ *
      ρ.real {ω | η ≤ Metric.infDist (Z ω : UniformSpace.Completion E) K} ≤ 2 * δ :=
    mul_le_mul hnorm hρC measureReal_nonneg zero_le_two
  linarith

/-- Transferring a closeness estimate on `g ∈ BL₁` to any `f ∈ BL₁` approximated by `g` on `K`. -/
private theorem abs_outerIntegral_sub_integral_le_of_approx {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure Ω₀} [IsProbabilityMeasure ν]
    {L : Measure E} [IsProbabilityMeasure L] {Y : Ω₀ → E} {K : Set (UniformSpace.Completion E)}
    (hKne : K.Nonempty) {η δ : ℝ}
    {f g : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}}
    (hfg : ∀ y ∈ K, dist (UniformSpace.Completion.extension f.val y)
      (UniformSpace.Completion.extension g.val y) < η)
    (hνC : ν.real {ω | η ≤ Metric.infDist (Y ω : UniformSpace.Completion E) K} ≤ δ)
    (hLC : L.real {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K} ≤ δ)
    (hg : |outerIntegral ν (fun ω ↦ g.val (Y ω)) - ∫ x, g.val x ∂L| < η) :
    |outerIntegral ν (fun ω ↦ f.val (Y ω)) - ∫ x, f.val x ∂L| ≤ 7 * η + 4 * δ := by
  have hout := abs_outerIntegral_sub_le_of_completion_approx hKne hfg hνC
  have hint : |∫ x, f.val x ∂L - ∫ x, g.val x ∂L| ≤ 3 * η + 2 * δ := by
    rw [← outerIntegral_eq_integral_of_measurable f.val.continuous.measurable (f.val.integrable L),
      ← outerIntegral_eq_integral_of_measurable g.val.continuous.measurable (g.val.integrable L)]
    exact abs_outerIntegral_sub_le_of_completion_approx (Z := id) hKne hfg
      (by simpa only [id_eq] using hLC)
  have htri := dist_triangle4_right (outerIntegral ν (fun ω ↦ f.val (Y ω))) (∫ x, f.val x ∂L)
    (outerIntegral ν (fun ω ↦ g.val (Y ω))) (∫ x, g.val x ∂L)
  simp only [Real.dist_eq] at htri
  linarith

end Helpers

section BoundedLipschitz

variable {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E}

/-- **Bounded-Lipschitz criterion (necessity)**: if `X i` converges weakly to a measure `L`
concentrated on a separable set (`L S = L univ`), then the outer integrals of `f ∘ X i` converge
to `∫ f dL` uniformly over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`. -/
theorem TendstoInOuterDistribution.tendsto_iSup_boundedLipschitz
    (h : TendstoInOuterDistribution X l L μ)
    (hsep : ∃ S : Set E, TopologicalSpace.IsSeparable S ∧ L S = L univ) :
    Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have := h.isProbabilityMeasure
  have : Nonempty (UniformSpace.Completion E) := (nonempty_of_isProbabilityMeasure L).map (↑)
  borelize (UniformSpace.Completion E)
  obtain ⟨S, hS_sep, hSL⟩ := hsep
  have hμcl : L (closure S)ᶜ = 0 :=
    (prob_compl_eq_zero_iff isClosed_closure.measurableSet).2 <| le_antisymm prob_le_one
      (by rw [← measure_univ (μ := L), ← hSL]; exact measure_mono subset_closure)
  have htight : IsTightMeasureSet {L.map ((↑) : E → UniformSpace.Completion E)} :=
    ((UniformSpace.Completion.continuous_coe E).comp_aestronglyMeasurable
      (aestronglyMeasurable_id_of_isSeparable hS_sep.closure hμcl)).isTightMeasureSet_map
  have hat := (h.comp (UniformSpace.Completion.continuous_coe E)).isAsymptoticallyTight htight
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 15
  let δ : ℝ := ε / 9
  have hη : 0 < η := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK_comp, hK_ne, hK_tail⟩ := isAsymptoticallyTight_iff.1 hat δ hδ
  obtain ⟨F, hF⟩ := hK_comp.exists_finset_approx_completion_extension (F := ℝ) 1 1 hη
  have hLC_real : L.real {x : E | η ≤ Metric.infDist (x : UniformSpace.Completion E) K} ≤ δ := by
    have hG_open : IsOpen {x : E | η / 2 < Metric.infDist (x : UniformSpace.Completion E) K} :=
      isOpen_lt continuous_const
        ((Metric.continuous_infDist_pt K).comp (UniformSpace.Completion.continuous_coe E))
    have hLG : L {x : E | η / 2 < Metric.infDist (x : UniformSpace.Completion E) K} ≤
        ENNReal.ofReal δ :=
      h.measure_le_of_eventually_measureReal_le hG_open <| by
        filter_upwards [hK_tail (η / 2) (half_pos hη)] with i hi
        have hsub : X i ⁻¹' {x : E | η / 2 < Metric.infDist (x : UniformSpace.Completion E) K} ⊆
            {ω | η / 2 ≤ Metric.infDist (X i ω : UniformSpace.Completion E) K} :=
          fun _ hω ↦ Set.mem_ofPred.2 (le_of_lt (Set.mem_ofPred.1 (Set.mem_preimage.1 hω)))
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans hi
    exact ENNReal.toReal_le_of_le_ofReal hδ.le <|
      (measure_mono fun x hx ↦ (half_lt_self hη).trans_le hx).trans hLG
  have hev_F : ∀ᶠ i in l, ∀ g ∈ F,
      |outerIntegral (μ i) (fun ω ↦ g.val (X i ω)) - ∫ x, g.val x ∂L| < η :=
    (Filter.eventually_all_finset F).2 fun g _ ↦ by
      simpa [Real.dist_eq] using
        Metric.tendsto_nhds.1 (tendstoInOuterDistribution_iff.1 h g.val) η hη
  filter_upwards [hK_tail η hη, hev_F] with i hiC hiF
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  refine (Real.iSup_le (a := 7 * η + 4 * δ) (fun f ↦ ?_) (by positivity)).trans_lt
    (by dsimp only [η, δ]; linarith)
  obtain ⟨g, hgF, hfgK⟩ := hF f
  exact abs_outerIntegral_sub_integral_le_of_approx hK_ne hfgK hiC hLC_real (hiF g hgF)

/-- **Bounded-Lipschitz characterization of outer weak convergence** (van der Vaart–Wellner,
Theorem 1.12.2): when the finite Borel measure `L` is concentrated on a separable set
(`L S = L univ`), `TendstoInOuterDistribution X l L μ` is equivalent to uniform convergence of
outer integrals over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`. -/
theorem tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz [IsFiniteMeasure L]
    (hsep : ∃ S : Set E, TopologicalSpace.IsSeparable S ∧ L S = L univ) :
    TendstoInOuterDistribution X l L μ ↔
      Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
        |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_iSup_boundedLipschitz hsep,
    Filter.Tendsto.tendstoInOuterDistribution_of_iSup_boundedLipschitz⟩

end BoundedLipschitz

end TauCeti

namespace MeasureTheory.IsTightMeasureSet

open TauCeti

/-- **Bounded-Lipschitz characterization for a tight limit**: if `L` is a tight finite Borel
measure on `E`, then `TendstoInOuterDistribution X l L μ` is equivalent to uniform convergence of
outer integrals over the unit ball `BL₁`. -/
theorem tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz
    {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} [IsFiniteMeasure L]
    (hL : IsTightMeasureSet {L}) :
    TendstoInOuterDistribution X l L μ ↔
      Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
        |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0) := by
  obtain ⟨S, hS, hmem⟩ := hL.aestronglyMeasurable_id.isSeparable_ae_range
  exact TauCeti.tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz
    ⟨S, hS, measure_of_measure_compl_eq_zero (mem_ae_iff.1 hmem)⟩

end MeasureTheory.IsTightMeasureSet
