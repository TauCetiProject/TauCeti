/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Measure.Tight.Basic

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
therefore tight. Extending each `f ∈ BL₁` to `Completion E` and applying the Arzelà–Ascoli theorem
on a compact set of large mass produces a finite uniform approximation of `BL₁`, and the
closed-set portmanteau theorem controls the remaining tail.

## Main results

* `TauCeti.tendstoInOuterDistribution_of_tendsto_iSup_boundedLipschitz`: uniform convergence of
  outer integrals over `BL₁` implies weak convergence (without any separability assumption on `L`).
* `TauCeti.TendstoInOuterDistribution.tendsto_iSup_boundedLipschitz`: weak convergence to a limit
  concentrated on a separable set implies uniform convergence over `BL₁`.
* `TauCeti.tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz`: the equivalence for a
  limit concentrated on a separable set.
* `TauCeti.tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz_of_isTight`: the
  equivalence for a tight limit.

## References

* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §1.12, Theorem 1.12.2, p. 73.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

section Helpers

variable {E : Type*} [PseudoMetricSpace E]

/-- Pointwise bound `|outerIntegral ν (f ∘ Y) - ∫ f dL| ≤ 2` for `‖f‖ ≤ 1`. -/
private theorem abs_outerIntegral_sub_integral_le_two {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure Ω₀} [IsProbabilityMeasure ν]
    {L : Measure E} [IsProbabilityMeasure L] (Y : Ω₀ → E) {f : E →ᵇ ℝ} (hf : ‖f‖ ≤ 1) :
    |outerIntegral ν (fun ω ↦ f (Y ω)) - ∫ x, f x ∂L| ≤ 2 := by
  have h1 : |outerIntegral ν (fun ω ↦ f (Y ω))| ≤ 1 := by
    refine (abs_outerIntegral_le_outerIntegral_abs (f.exists_le_comp ν Y)).trans ?_
    have hle := outerIntegral_le_integral (μ := ν) (f := fun ω ↦ |f (Y ω)|) (g := fun _ ↦ (1 : ℝ))
      measurable_const (integrable_const _) (fun ω ↦ (f.norm_coe_le_norm (Y ω)).trans hf)
      ⟨0, integrable_zero _ _ _, ae_of_all _ fun _ ↦ abs_nonneg _⟩
    simpa using hle
  have h2 : |∫ x, f x ∂L| ≤ 1 := by
    calc |∫ x, f x ∂L| ≤ ∫ x, |f x| ∂L := abs_integral_le_integral_abs
      _ ≤ ∫ _ : E, (1 : ℝ) ∂L := integral_mono (f.integrable L).abs (integrable_const 1)
            fun x ↦ (f.norm_coe_le_norm x).trans hf
      _ = 1 := by simp
  linarith [abs_sub (outerIntegral ν (fun ω ↦ f (Y ω))) (∫ x, f x ∂L)]

private theorem bddAbove_abs_outerIntegral_sub_integral {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure Ω₀} [IsProbabilityMeasure ν]
    {L : Measure E} [IsProbabilityMeasure L] (Y : Ω₀ → E) :
    BddAbove (range fun u : {u : E →ᵇ ℝ // ‖u‖ ≤ 1 ∧ LipschitzWith 1 u} ↦
      |outerIntegral ν (fun ω ↦ u.val (Y ω)) - ∫ x, u.val x ∂L|) :=
  ⟨2, by rintro _ ⟨u, rfl⟩; exact abs_outerIntegral_sub_integral_le_two Y u.property.1⟩

/-- A Borel probability measure on a complete metric space concentrated on a closed separable set
`T` is tight. -/
private theorem isTightMeasureSet_of_isClosed_isSeparable {F : Type*} [MetricSpace F]
    [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [IsProbabilityMeasure ρ]
    {T : Set F} (hT_closed : IsClosed T) (hT_sep : TopologicalSpace.IsSeparable T)
    (hρTc : ρ Tᶜ = 0) : IsTightMeasureSet {ρ} := by
  have : CompleteSpace T := hT_closed.completeSpace_coe
  have : TopologicalSpace.SeparableSpace T := hT_sep.separableSpace
  have hemb : MeasurableEmbedding (Subtype.val : T → F) :=
    MeasurableEmbedding.subtypeVal hT_closed.measurableSet
  let ν : Measure T := ρ.comap Subtype.val
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.comap_apply _ hemb.injective (fun _ hs ↦ hemb.measurableSet_image.2 hs) _
      MeasurableSet.univ]
    exact measure_lt_top ρ _⟩
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
  obtain ⟨KT, hKT_comp, hKT_le⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := ν)) ε hε
  refine ⟨Subtype.val '' KT, hKT_comp.image continuous_subtypeVal, fun σ hσ ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hσ]
  have hsub : (Subtype.val '' KT)ᶜ ⊆ Tᶜ ∪ Subtype.val '' KTᶜ := by
    intro y hy
    by_cases hyT : y ∈ T
    · exact Or.inr ⟨⟨y, hyT⟩, fun hmem ↦ hy ⟨⟨y, hyT⟩, hmem, rfl⟩, rfl⟩
    · exact Or.inl hyT
  have hν_KTc : ρ (Subtype.val '' KTᶜ) = ν KTᶜ :=
    (Measure.comap_apply _ hemb.injective (fun _ hs ↦ hemb.measurableSet_image.2 hs) _
      hKT_comp.isClosed.measurableSet.compl).symm
  calc ρ (Subtype.val '' KT)ᶜ ≤ ρ Tᶜ + ρ (Subtype.val '' KTᶜ) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ν KTᶜ := by rw [hρTc, zero_add, hν_KTc]
    _ ≤ ε := hKT_le ν rfl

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
  let T : Set (UniformSpace.Completion E) := closure (ι '' S)
  have hLι_T : (L.map ι) T = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [Measure.map_apply hι_cont.measurable isClosed_closure.measurableSet, ← hSL]
    exact measure_mono fun x hx ↦ subset_closure (mem_image_of_mem ι hx)
  have hLι_Tc : (L.map ι) Tᶜ = 0 := by
    have h := prob_add_prob_compl (μ := L.map ι) (s := T) isClosed_closure.measurableSet
    rw [hLι_T] at h
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (by simpa using h)
  have htight := isTightMeasureSet_of_isClosed_isSeparable isClosed_closure
    (hS_sep.image hι_cont).closure hLι_Tc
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

/-- Finite uniform approximation of `BL₁` on a compact subset `K ⊆ Completion E`, via the
Arzelà–Ascoli theorem. -/
private theorem exists_finset_approx_boundedLipschitz {K : Set (UniformSpace.Completion E)}
    (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      ∀ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}, ∃ g ∈ F, ∀ y ∈ K,
        |UniformSpace.Completion.extension f.val y -
          UniformSpace.Completion.extension g.val y| < η := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let extK : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f} → (K →ᵇ ℝ) := fun f ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y : K ↦ UniformSpace.Completion.extension f.val y.val,
        (UniformSpace.Completion.continuous_extension (f := f.val)).comp continuous_subtypeVal⟩
  have hmem_Icc (f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}) (y : UniformSpace.Completion E) :
      UniformSpace.Completion.extension f.val y ∈ Set.Icc (-1 : ℝ) 1 := by
    refine UniformSpace.Completion.induction_on y
      (isClosed_Icc.preimage (UniformSpace.Completion.continuous_extension (f := f.val))) fun x ↦ ?_
    rw [UniformSpace.Completion.extension_coe f.property.2.uniformContinuous]
    exact abs_le.1 ((f.val.norm_coe_le_norm x).trans f.property.1)
  have heqcont : Equicontinuous ((↑) : (range extK) → K → ℝ) := fun y ↦
    Metric.equicontinuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, fun z hz ⟨_, f, rfl⟩ ↦ by
      have hlip : LipschitzWith 1 (UniformSpace.Completion.extension f.val) :=
        f.property.2.completion_extension
      have hlt : dist y.val z.val < ε := by simpa [Subtype.dist_eq, dist_comm] using hz
      have hle := hlip.dist_le_mul y.val z.val
      simp only [NNReal.coe_one, one_mul] at hle
      exact hle.trans_lt hlt⟩
  have htot : TotallyBounded (range extK) :=
    (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 : ℝ) 1) isCompact_Icc (range extK)
      (by rintro _ y ⟨f, rfl⟩; exact hmem_Icc f y.val) heqcont).totallyBounded.subset subset_closure
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded htot η hη
  choose inv hinv using fun u : t ↦ ht_sub u.property
  let : Fintype t := ht_fin.fintype
  refine ⟨Finset.univ.image inv, fun f ↦ ?_⟩
  obtain ⟨u, hut, hdist⟩ := mem_iUnion₂.1 (ht_cov (mem_range_self f))
  refine ⟨inv ⟨u, hut⟩, Finset.mem_image_of_mem inv (Finset.mem_univ _), fun y hy ↦ ?_⟩
  have hdist' : dist (extK f) (extK (inv ⟨u, hut⟩)) < η := by rwa [hinv ⟨u, hut⟩]
  rw [← Real.dist_eq]
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨y, hy⟩).trans_lt hdist'

/-- Pointwise bound on `|f x - g x|` when the extensions of `f, g ∈ BL₁` differ by `< η` on a
nonempty compact set `K ⊆ Completion E`. -/
private theorem abs_sub_le_of_completion_approx {K : Set (UniformSpace.Completion E)}
    (hKne : K.Nonempty) {f g : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}} {η : ℝ}
    (hη : 0 < η)
    (hfg : ∀ y ∈ K, |UniformSpace.Completion.extension f.val y -
      UniformSpace.Completion.extension g.val y| < η) (x : E) :
    |f.val x - g.val x| ≤ 3 * η +
      2 * {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}.indicator 1 x := by
  by_cases hx : η ≤ Metric.infDist (x : UniformSpace.Completion E) K
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    have hf : |f.val x| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (f.val.norm_coe_le_norm x).trans f.property.1
    have hg : |g.val x| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (g.val.norm_coe_le_norm x).trans g.property.1
    linarith [abs_sub (f.val x) (g.val x)]
  · rw [indicator_of_notMem hx, mul_zero, add_zero]
    obtain ⟨y, hyK, hy⟩ := (Metric.infDist_lt_iff hKne).1 (not_le.1 hx)
    have hfl := f.property.2.completion_extension.dist_le_mul (x : UniformSpace.Completion E) y
    have hgl := g.property.2.completion_extension.dist_le_mul y (x : UniformSpace.Completion E)
    rw [UniformSpace.Completion.extension_coe f.property.2.uniformContinuous,
      NNReal.coe_one, one_mul] at hfl
    rw [UniformSpace.Completion.extension_coe g.property.2.uniformContinuous,
      NNReal.coe_one, one_mul, dist_comm y] at hgl
    have h1 : |f.val x - UniformSpace.Completion.extension f.val y| < η := by
      rw [← Real.dist_eq]; exact hfl.trans_lt hy
    have h2 : |UniformSpace.Completion.extension g.val y - g.val x| < η := by
      rw [← Real.dist_eq]; exact hgl.trans_lt hy
    have h3 : |UniformSpace.Completion.extension f.val y -
        UniformSpace.Completion.extension g.val y| < η := hfg y hyK
    have htri := abs_sub_le (f.val x) (UniformSpace.Completion.extension f.val y) (g.val x)
    have htri2 := abs_sub_le (UniformSpace.Completion.extension f.val y)
      (UniformSpace.Completion.extension g.val y) (g.val x)
    linarith

/-- Transferring a closeness estimate on `g ∈ BL₁` to any `f ∈ BL₁` approximated by `g` on `K`. -/
private theorem abs_outerIntegral_sub_integral_le_of_approx {Ω₀ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [OpensMeasurableSpace E] {ν : Measure Ω₀} [IsProbabilityMeasure ν]
    {L : Measure E} [IsProbabilityMeasure L] {Y : Ω₀ → E} {K : Set (UniformSpace.Completion E)}
    (hKne : K.Nonempty) {η δ : ℝ} (hη : 0 < η)
    {f g : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}}
    (hfg : ∀ y ∈ K, |UniformSpace.Completion.extension f.val y -
      UniformSpace.Completion.extension g.val y| < η)
    (hνC : ν.real (Y ⁻¹' {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}) ≤ δ)
    (hLC : L.real {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K} ≤ δ)
    (hg : |outerIntegral ν (fun ω ↦ g.val (Y ω)) - ∫ x, g.val x ∂L| < η) :
    |outerIntegral ν (fun ω ↦ f.val (Y ω)) - ∫ x, f.val x ∂L| ≤ 7 * η + 4 * δ := by
  let C : Set E := {z : E | η ≤ Metric.infDist (z : UniformSpace.Completion E) K}
  have hC_closed : IsClosed C :=
    isClosed_le continuous_const
      ((Metric.continuous_infDist_pt K).comp (UniformSpace.Completion.continuous_coe E))
  have hpt := abs_sub_le_of_completion_approx hKne hη hfg
  have hout : |outerIntegral ν (fun ω ↦ f.val (Y ω)) - outerIntegral ν (fun ω ↦ g.val (Y ω))| ≤
      3 * η + 2 * δ := by
    refine (abs_outerIntegral_sub_le (f.val.exists_comp_le ν Y) (f.val.exists_le_comp ν Y)
      (g.val.exists_comp_le ν Y) (g.val.exists_le_comp ν Y)).trans ?_
    have hb := outerIntegral_le_of_le_add_sum_indicator (μ := ν)
      (f := fun ω ↦ |f.val (Y ω) - g.val (Y ω)|)
      ⟨0, integrable_zero _ _ _, ae_of_all _ fun _ ↦ abs_nonneg _⟩ (3 * η) {()}
      (a := fun _ ↦ 2) (fun _ _ ↦ zero_le_two) (fun _ ↦ Y ⁻¹' C) fun ω ↦ by
        rw [Finset.sum_singleton]
        exact (hpt (Y ω)).trans_eq (by
          by_cases hω : η ≤ Metric.infDist (Y ω : UniformSpace.Completion E) K <;> simp [C, hω])
    simp only [probReal_univ, mul_one, Finset.sum_singleton] at hb
    linarith
  have hint : |∫ x, f.val x ∂L - ∫ x, g.val x ∂L| ≤ 3 * η + 2 * δ := by
    rw [← integral_sub (f.val.integrable L) (g.val.integrable L)]
    calc |∫ x, (f.val x - g.val x) ∂L| ≤ ∫ x, |f.val x - g.val x| ∂L :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (3 * η + 2 * C.indicator (fun _ ↦ (1 : ℝ)) x) ∂L :=
          integral_mono (f.val.integrable L |>.sub (g.val.integrable L)).abs
            ((integrable_const _).add (((integrable_const (1 : ℝ)).indicator
              hC_closed.measurableSet).const_mul 2)) fun x ↦ by
                simpa only [Pi.one_def] using hpt x
      _ = 3 * η + 2 * L.real C := by
          rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator
            hC_closed.measurableSet).const_mul 2), integral_const_mul 2,
            integral_indicator_const _ hC_closed.measurableSet]
          simp
      _ ≤ 3 * η + 2 * δ := by linarith
  have htri := abs_sub_le (outerIntegral ν (fun ω ↦ f.val (Y ω)))
    (outerIntegral ν (fun ω ↦ g.val (Y ω))) (∫ x, f.val x ∂L)
  have htri2 := abs_sub_le (outerIntegral ν (fun ω ↦ g.val (Y ω)))
    (∫ x, g.val x ∂L) (∫ x, f.val x ∂L)
  rw [abs_sub_comm (∫ x, g.val x ∂L)] at htri2
  linarith

/-- Rescaling a nonzero bounded `K`-Lipschitz function into the unit ball `BL₁`. -/
private theorem exists_pos_smul_mem_boundedLipschitz {g : E →ᵇ ℝ} {K : ℝ≥0} (hK : LipschitzWith K g)
    (hg : g ≠ 0) :
    ∃ (c : ℝ) (f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}), 0 < c ∧ c • f.val = g := by
  set c : ℝ := max ‖g‖ (K : ℝ)
  have hcpos : 0 < c := lt_of_lt_of_le (norm_pos_iff.2 hg) (le_max_left _ _)
  let f : E →ᵇ ℝ := c⁻¹ • g
  have hfx (x : E) : f x = c⁻¹ * g x := rfl
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcpos.le), inv_mul_le_iff₀ hcpos, mul_one]
    exact le_max_left _ _
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hdist : dist (f x) (f y) = c⁻¹ * dist (g x) (g y) := by
      rw [hfx, hfx, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hcpos.le)]
    rw [hdist, NNReal.coe_one, one_mul]
    calc c⁻¹ * dist (g x) (g y) ≤ c⁻¹ * ((K : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (inv_nonneg.2 hcpos.le)
      _ = (c⁻¹ * (K : ℝ)) * dist x y := (mul_assoc _ _ _).symm
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right
          ((inv_mul_le_iff₀ hcpos).2 (by rw [mul_one]; exact le_max_right _ _)) dist_nonneg
      _ = dist x y := one_mul _
  exact ⟨c, ⟨f, hf_norm, hf_lip⟩, hcpos, by ext x; rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    hfx, mul_inv_cancel_left₀ hcpos.ne']⟩

end Helpers

section BoundedLipschitz

variable {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {X : ∀ i, Ω i → E} {l : Filter ι} {L : Measure E} [IsProbabilityMeasure L]

/-- **Bounded-Lipschitz criterion (sufficiency)**: if the outer integrals of `f ∘ X i` converge
to `∫ f dL` uniformly over the unit ball `BL₁` of `1`-Lipschitz functions bounded by `1`, then
`X i` converges weakly to `L` in the sense of Hoffmann-Jørgensen. No separability assumption on
`L` is needed for this direction. -/
theorem tendstoInOuterDistribution_of_tendsto_iSup_boundedLipschitz
    (h : Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0)) :
    TendstoInOuterDistribution X l L μ := by
  refine tendstoInOuterDistribution_iff_forall_lipschitz.2 fun g ⟨K, hK⟩ ↦ ?_
  by_cases hg0 : g = 0
  · simp only [hg0, FunLike.coe_zero, Pi.zero_apply, outerIntegral_zero, integral_zero]
    exact tendsto_const_nhds
  · obtain ⟨c, f, hcpos, hcf⟩ := exists_pos_smul_mem_boundedLipschitz hK hg0
    have hf_lim :
        Tendsto (fun i ↦ outerIntegral (μ i) (fun ω ↦ f.val (X i ω))) l (𝓝 (∫ x, f.val x ∂L)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi
      rw [Real.dist_eq]
      have hle := le_ciSup (bddAbove_abs_outerIntegral_sub_integral (ν := μ i) (L := L) (X i)) f
      have hi' : abs (⨆ u : {u : E →ᵇ ℝ // ‖u‖ ≤ 1 ∧ LipschitzWith 1 u},
          |outerIntegral (μ i) (fun ω ↦ u.val (X i ω)) - ∫ x, u.val x ∂L|) < ε := by
        simpa [Real.dist_eq] using hi
      exact hle.trans_lt ((le_abs_self _).trans_lt hi')
    have hmul := hf_lim.const_mul c
    have hleft : (fun i ↦ c * outerIntegral (μ i) (fun ω ↦ f.val (X i ω))) =
        fun i ↦ outerIntegral (μ i) (fun ω ↦ g (X i ω)) := by
      ext i
      rw [← outerIntegral_const_mul (μ i) hcpos.le, ← hcf]
      rfl
    have hright : c * ∫ x, f.val x ∂L = ∫ x, g x ∂L := by
      rw [← integral_const_mul, ← hcf]
      rfl
    rwa [hleft, hright] at hmul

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
  obtain ⟨F, hF⟩ := exists_finset_approx_boundedLipschitz hK_comp hη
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
  have h0BL : (0 : E →ᵇ ℝ) ∈ {f : E →ᵇ ℝ | ‖f‖ ≤ 1 ∧ LipschitzWith 1 f} :=
    ⟨by simp, by simpa only [FunLike.coe_zero, Pi.zero_def] using
      (LipschitzWith.const (0 : ℝ)).weaken zero_le_one⟩
  have : Nonempty {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f} := ⟨⟨0, h0BL⟩⟩
  filter_upwards [hev_C, hev_F] with i hiC hiF
  have hsup_nonneg : 0 ≤ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
      |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L| :=
    (abs_nonneg _).trans
      (le_ciSup (bddAbove_abs_outerIntegral_sub_integral (ν := μ i) (L := L) (X i)) ⟨0, h0BL⟩)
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
    tendstoInOuterDistribution_of_tendsto_iSup_boundedLipschitz⟩

/-- **Bounded-Lipschitz characterization for a tight limit**: if `L` is a tight Borel probability
measure on `E`, then `TendstoInOuterDistribution X l L μ` is equivalent to uniform convergence of
outer integrals over the unit ball `BL₁`. -/
theorem tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz_of_isTight
    (hL : IsTightMeasureSet {L}) :
    TendstoInOuterDistribution X l L μ ↔
      Tendsto (fun i ↦ ⨆ f : {f : E →ᵇ ℝ // ‖f‖ ≤ 1 ∧ LipschitzWith 1 f},
        |outerIntegral (μ i) (fun ω ↦ f.val (X i ω)) - ∫ x, f.val x ∂L|) l (𝓝 0) := by
  obtain ⟨K, hKc, -, hKL⟩ := hL.exists_seq_isCompact_measure_compl_le
  refine tendstoInOuterDistribution_iff_tendsto_iSup_boundedLipschitz
    ⟨⋃ j, closure (K j), .iUnion fun j ↦ (hKc j).isSeparable.closure, ?_⟩
  have hcompl : L (⋃ j, closure (K j))ᶜ = 0 := le_antisymm
    ((measure_mono (compl_subset_compl.2 (iUnion_mono fun _ ↦ subset_closure))).trans
      (hKL L rfl).le) zero_le
  have hsum := prob_add_prob_compl (μ := L) (s := ⋃ j, closure (K j))
    (MeasurableSet.iUnion fun _ ↦ isClosed_closure.measurableSet)
  rwa [hcompl, add_zero] at hsum

end BoundedLipschitz

end TauCeti
