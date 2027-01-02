/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.MeasureTheory.Measure.FiniteMeasuredSets
public import TauCeti.MeasureTheory.Measure.MeasureAlgebra.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.Topology.MetricSpace.Dilation
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Measure.SeparableMeasure

/-!
# Separability of Bochner spaces

A measure `μ` is separable (`MeasureTheory.IsSeparable μ`) when a countable family of measurable
sets approximates every measurable set of finite measure, in the measure of the symmetric
difference. For `1 ≤ p < ∞`, Mathlib shows that `Lᵖ(μ; E)` is second countable when `μ` and `E`
are separable (`MeasureTheory.Lp.SecondCountableTopology`). This file proves the converse: a
nonzero Bochner space `Lᵖ(μ; E)` with `1 ≤ p < ∞` is separable exactly when `E` and `μ` are
separable. For a nonzero separable space `E`, such as the scalars, separability of `Lᵖ(μ; E)` is
therefore a property of the measure alone: it is separability of `μ`, and also separability of the
metric space of finite-measure sets modulo null sets, or for finite `μ` of the measure algebra
`TauCeti.MeasureAlgebra μ`. The exponent `p = ∞` is excluded: Lebesgue measure on `[0, 1]` has a
separable measure algebra but a nonseparable `L∞`.

Both necessary conditions come from indicator classes. For a measurable set `s` of finite positive
measure, `c ↦ [𝟙_s c]` multiplies distances by `μ(s) ^ (1 / p)`
(`TauCeti.dist_indicatorConstLp_eq_dist_mul`), so it embeds `E` into `Lᵖ(μ; E)`; for `p = ∞` and
`μ ≠ 0` the constant classes `c ↦ [c]` embed `E` isometrically, whatever the measure of the
measurable sets. For a fixed `x ≠ 0`, finite `p` and measurable sets `s`, `t` of finite measure,
the distance between `[𝟙_s x]` and `[𝟙_t x]` is `‖x‖ μ(s ∆ t) ^ (1 / p)`; for `p = ∞` it is `0`
when `s ∆ t` is null and `‖x‖` otherwise. Either way, closeness of these classes forces `μ(s ∆ t)`
to be small (`TauCeti.exists_measure_symmDiff_lt_of_dist_indicatorConstLp_lt`), so a countable
dense subset of them yields a countable dense subset of the measurable sets of finite measure with
the pseudo-distance `μ(s ∆ t)`, that is, separability of `μ`
(`TauCeti.isSeparable_iff_separableSpace_measuredSets_measure_ne_top`). These two arguments work
for every `1 ≤ p ≤ ∞`.

The approach follows Mathlib's `MeasureTheory.completeSpace_of_completeSpace_Lp`, and the scalar
space `Lᵖ(μ; ℝ)` is nonzero as soon as `Lᵖ(μ; E)` is, by Mathlib's
`MeasureTheory.nontrivial_Lp_real_of_nontrivial_Lp`. The nontriviality criterion
`TauCeti.nontrivial_Lp_iff`, which locates the set of finite positive measure for finite `p`, is in
`TauCeti.MeasureTheory.Function.Lp.Basic`.

## Main results

* `TauCeti.separableSpace_of_separableSpace_Lp`: if `Lᵖ(μ; E)` is separable and `Lᵖ(μ; ℝ)` is
  nonzero, then `E` is separable.
* `TauCeti.isSeparable_of_separableSpace_Lp`: if `Lᵖ(μ; E)` is separable and `E` is nonzero, then
  `μ` is separable.
* `TauCeti.separableSpace_Lp_iff`: for `1 ≤ p < ∞` and nonzero `Lᵖ(μ; E)`, separability of
  `Lᵖ(μ; E)` is equivalent to separability of `E` and of `μ`.
* `TauCeti.isSeparable_iff_separableSpace_Lp`,
  `TauCeti.FiniteMeasuredSets.separableSpace_separationQuotient_iff_separableSpace_Lp` and
  `TauCeti.MeasureAlgebra.separableSpace_iff_separableSpace_Lp`: for `1 ≤ p < ∞` and nonzero
  separable `E`, separability of `Lᵖ(μ; E)` is equivalent to separability of `μ`, to that of the
  metric space of finite-measure sets modulo null sets, and for finite `μ` to that of the measure
  algebra.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Definition 1.2.27 and Proposition 1.2.29.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal symmDiff

namespace TauCeti

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]

variable (μ p) in
/-- For `1 ≤ p ≤ ∞`, separability of a Bochner space `Lᵖ(μ; E)` forces separability of `E`, as
soon as the scalar space `Lᵖ(μ; ℝ)` is nonzero. -/
theorem separableSpace_of_separableSpace_Lp [Fact (1 ≤ p)] [SeparableSpace (Lp E p μ)]
    [Nontrivial (Lp ℝ p μ)] : SeparableSpace E := by
  rcases eq_or_ne p ∞ with rfl | hp
  · have hμ : μ ≠ 0 := by
      rintro rfl
      exact not_nontrivial (Lp ℝ ∞ (0 : Measure α)) inferInstance
    let f : E →ᵈ Lp E ∞ μ := Dilation.mkOfDistEq (fun c ↦ (memLp_top_const c).toLp _)
      ⟨1, one_ne_zero, fun a b ↦ by
        simp only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, NNReal.coe_one, one_mul,
          Pi.sub_def]
        simp [eLpNorm_const _ ENNReal.top_ne_zero hμ]⟩
    rw [← isSeparable_univ_iff, ← preimage_univ (f := f)]
    exact (Dilation.isUniformInducing f).isInducing.isSeparable_preimage (.of_separableSpace univ)
  · obtain ⟨-, s, hs, hμs0, hμs⟩ := (nontrivial_Lp_iff (E := ℝ) (μ := μ) hp).1 inferInstance
    rw [← isSeparable_univ_iff, ← preimage_univ (f := indicatorConstLp (μ := μ) p hs hμs)]
    exact (isUniformEmbedding_indicatorConstLp hs hμs0
      hμs).isUniformInducing.isInducing.isSeparable_preimage (.of_separableSpace univ)

variable (E p) in
/-- For `1 ≤ p ≤ ∞`, separability of a Bochner space `Lᵖ(μ; E)` with nonzero `E` forces
separability of the measure `μ`. -/
theorem isSeparable_of_separableSpace_Lp [Fact (1 ≤ p)] [Nontrivial E]
    [SeparableSpace (Lp E p μ)] : IsSeparable μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let F : {s : MeasuredSets μ // μ s ≠ ∞} → Lp E p μ :=
    fun s ↦ indicatorConstLp p s.val.property s.property x
  obtain ⟨D, hDF, hDc, hFD⟩ :=
    (IsSeparable.of_separableSpace (range F)).exists_countable_dense_subset
  obtain ⟨U, -, hUi, hUD⟩ :=
    (show SurjOn F univ D from fun d hd ↦ by simpa using hDF hd).exists_subset_injOn_image_eq
  refine isSeparable_iff_separableSpace_measuredSets_measure_ne_top.2
    ⟨U, (mapsTo_image F U).countable_of_injOn hUi (hUD ▸ hDc), fun s ↦ ?_⟩
  refine mem_closure_iff_measure_symmDiff_lt.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_measure_symmDiff_lt_of_dist_indicatorConstLp_lt (μ := μ) hp0 hx hε
  obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.1 (hFD ⟨s, rfl⟩) δ hδ
  rw [← hUD] at hdD
  obtain ⟨t, htU, rfl⟩ := hdD
  exact ⟨t, htU, hδε _ _ _ _ hd⟩

/-- For `1 ≤ p < ∞` and a nonzero separable normed space `E`, a measure `μ` is separable exactly
when `Lᵖ(μ; E)` is. -/
theorem isSeparable_iff_separableSpace_Lp [Fact (1 ≤ p)] (hp : p ≠ ∞) [Nontrivial E]
    [SeparableSpace E] : IsSeparable μ ↔ SeparableSpace (Lp E p μ) := by
  -- Mathlib's `MeasureTheory.Lp.SecondCountableTopology` gives the forward direction.
  have : Fact (p ≠ ∞) := ⟨hp⟩
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ isSeparable_of_separableSpace_Lp E p⟩

/-- For `1 ≤ p < ∞` and a nonzero separable normed space `E`, the metric space of finite-measure
sets modulo null sets, with the distance `μ (s ∆ t)`, is separable exactly when `Lᵖ(μ; E)` is. In
particular this holds for scalar `L²`. -/
theorem FiniteMeasuredSets.separableSpace_separationQuotient_iff_separableSpace_Lp [Fact (1 ≤ p)]
    (hp : p ≠ ∞) [Nontrivial E] [SeparableSpace E] :
    SeparableSpace (SeparationQuotient (FiniteMeasuredSets μ)) ↔ SeparableSpace (Lp E p μ) :=
  separableSpace_separationQuotient_iff.trans (isSeparable_iff_separableSpace_Lp hp)

/-- For a finite measure `μ`, `1 ≤ p < ∞` and a nonzero separable normed space `E`, the measure
algebra of `μ` is separable exactly when `Lᵖ(μ; E)` is. In particular this holds for scalar
`L²`. -/
theorem MeasureAlgebra.separableSpace_iff_separableSpace_Lp [IsFiniteMeasure μ] [Fact (1 ≤ p)]
    (hp : p ≠ ∞) [Nontrivial E] [SeparableSpace E] :
    SeparableSpace (MeasureAlgebra μ) ↔ SeparableSpace (Lp E p μ) :=
  isSeparable_iff_separableSpace.symm.trans (isSeparable_iff_separableSpace_Lp hp)

/-- **Separability of Bochner spaces.** For `1 ≤ p < ∞`, a nonzero Bochner space `Lᵖ(μ; E)` is
separable exactly when `E` is separable and the measure `μ` is separable. -/
theorem separableSpace_Lp_iff [Fact (1 ≤ p)] (hp : p ≠ ∞) [Nontrivial (Lp E p μ)] :
    SeparableSpace (Lp E p μ) ↔ SeparableSpace E ∧ IsSeparable μ := by
  have := ((nontrivial_Lp_iff (E := E) (μ := μ) hp).1 inferInstance).1
  have := nontrivial_Lp_real_of_nontrivial_Lp E p μ
  constructor
  · intro _
    exact ⟨separableSpace_of_separableSpace_Lp μ p, isSeparable_of_separableSpace_Lp E p⟩
  · rintro ⟨_, _⟩
    exact (isSeparable_iff_separableSpace_Lp hp).1 ‹_›

end TauCeti
