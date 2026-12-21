/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Worked check: orbitwise measurability is weaker than operator-norm measurability

An operator field `A : S → (X →L[𝕜] Y)` is *orbitwise* strongly measurable when
`s ↦ A s x` is strongly measurable for every fixed `x`. If `A` is strongly measurable for the
operator norm then it is orbitwise strongly measurable, by continuity of evaluation. This file
shows that the converse fails, even for fields with continuous orbits, so orbitwise hypotheses
(as in `MeasureTheory.StronglyMeasurable.clm_apply_of_forall`) are genuinely weaker than
operator-norm ones (as in `MeasureTheory.StronglyMeasurable.clm_apply`).

The example is the field of cut-offs to half-lines on `Lᵖ(ℝ; E)`, `1 ≤ p ≤ ∞`: the parameter
`a : ℝ` acts by multiplication with the indicator of `Iic a`,
`P a = MeasureTheory.Lp.indicatorMultiplication`.

* For `p < ∞` every orbit `a ↦ P a f` is continuous
  (`TauCeti.Examples.OperatorField.continuous_indicatorMultiplication_Iic_apply`). The symmetric
  difference of `Iic a` and `Iic b` has Lebesgue measure `|a - b|`
  (`TauCeti.volume_Iic_symmDiff_Iic`), and cut-offs of a fixed `Lᵖ` class along sets converging in
  symmetric-difference measure converge (`MeasureTheory.MemLp.tendsto_toLp_indicator`).
* For nontrivial `E`, distinct parameters give operators at distance exactly `1`
  (`TauCeti.Examples.OperatorField.dist_indicatorMultiplication_Iic_eq_one`): `P b - P a` is the
  identity on functions supported in `Ioc a b`, so the two operators differ, and any two distinct
  indicator multiplications are at distance `1` (`TauCeti.norm_indicatorMultiplication_sub_eq_one`).
  An almost everywhere strongly measurable map takes almost all its values in a separable set,
  which meets a `1`-separated family in a countable set
  (`TauCeti.not_aestronglyMeasurable_restrict_of_pairwise_le_dist`). Hence `P` is not almost
  everywhere strongly measurable for any nonzero measure on `ℝ` vanishing on singletons
  (`TauCeti.Examples.OperatorField.not_aestronglyMeasurable_indicatorMultiplication_Iic`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 1.1 (strong measurability and the Pettis measurability theorem).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.Examples.OperatorField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `p < ∞`, every orbit of the field of cut-offs to half-lines on `Lᵖ(ℝ; E)` is continuous. -/
theorem continuous_indicatorMultiplication_Iic_apply (hp : p ≠ ∞)
    (f : Lp E p (volume : Measure ℝ)) :
    Continuous fun a : ℝ ↦ Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := a)) f := by
  simp_rw [Lp.indicatorMultiplication_apply, linftyIndicator_smul_eq_toLp]
  refine continuous_iff_continuousAt.2 fun a ↦ (Lp.memLp f).tendsto_toLp_indicator hp
    (fun _ ↦ nullMeasurableSet_Iic) nullMeasurableSet_Iic ?_
  simp_rw [volume_Iic_symmDiff_Iic]
  have h : Tendsto (fun b : ℝ ↦ |a - b|) (𝓝 a) (𝓝 0) := by
    simpa using ((continuous_const.sub continuous_id).abs.tendsto a : Tendsto _ _ (𝓝 |a - a|))
  simpa using ENNReal.tendsto_ofReal h

/-- On a nontrivial `E`, the cut-offs to two distinct half-lines are distinct operators on
`Lᵖ(ℝ; E)`: for `a < b`, the second fixes the indicator classes of `Ioc a b` and the first
annihilates them. -/
theorem indicatorMultiplication_Iic_ne [Nontrivial E] {a b : ℝ} (hab : a ≠ b) :
    Lp.indicatorMultiplication (E := E) (μ := volume) 𝕜 p (measurableSet_Iic (a := a)) ≠
      Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := b)) := by
  wlog h : a < b generalizing a b
  · exact (this hab.symm ((Ne.symm hab).lt_of_le (not_lt.1 h))).symm
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set f : Lp E p (volume : Measure ℝ) :=
    indicatorConstLp p (measurableSet_Ioc (a := a) (b := b)).nullMeasurableSet
      measure_Ioc_lt_top.ne v
  have ha : Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := a)) f = 0 := by
    rw [Lp.indicatorMultiplication_indicatorConstLp _ measurableSet_Ioc,
      indicatorConstLp_eq_zero_iff, (Iic_disjoint_Ioc le_rfl).inter_eq, measure_empty]
    exact Or.inl rfl
  have hb : Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := b)) f = f := by
    rw [Lp.indicatorMultiplication_indicatorConstLp _ measurableSet_Ioc]
    exact indicatorConstLp_congr_ae (measurableSet_Iic.inter measurableSet_Ioc) measurableSet_Ioc
      _ _ (.of_eq (inter_eq_right.mpr Ioc_subset_Iic_self)) v
  intro heq
  have hf : f ≠ 0 := by simp [f, h, hv]
  exact hf (hb.symm.trans (heq ▸ ha))

/-- On a nontrivial `E`, the cut-offs to two distinct half-lines are at operator-norm distance
exactly `1`, for every exponent `1 ≤ p ≤ ∞`. -/
theorem dist_indicatorMultiplication_Iic_eq_one [Nontrivial E] {a b : ℝ} (hab : a ≠ b) :
    dist (Lp.indicatorMultiplication (E := E) (μ := volume) 𝕜 p (measurableSet_Iic (a := a)))
      (Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := b))) = 1 := by
  rw [dist_eq_norm]
  exact norm_indicatorMultiplication_sub_eq_one _ _ (indicatorMultiplication_Iic_ne hab)

/-- **Orbitwise measurability does not imply operator-norm measurability.** On a nontrivial `E`
and for every exponent `1 ≤ p ≤ ∞`, the field of cut-offs to half-lines on `Lᵖ(ℝ; E)` is not
almost everywhere strongly measurable for the operator norm, for any nonzero measure on `ℝ`
vanishing on singletons. Its orbits are continuous for `p < ∞`
(`continuous_indicatorMultiplication_Iic_apply`). -/
theorem not_aestronglyMeasurable_indicatorMultiplication_Iic [Nontrivial E] (μ : Measure ℝ)
    [NullSingletonClass μ] (hμ : μ ≠ 0) :
    ¬ AEStronglyMeasurable (fun a : ℝ ↦
      Lp.indicatorMultiplication (E := E) (μ := volume) 𝕜 p (measurableSet_Iic (a := a))) μ := by
  rw [← Measure.restrict_univ (μ := μ)]
  exact not_aestronglyMeasurable_restrict_of_pairwise_le_dist (by simpa using hμ) one_pos
    fun a _ b _ hab ↦ (dist_indicatorMultiplication_Iic_eq_one hab).ge

/-- For nontrivial `E` and `1 ≤ p < ∞`, there is an operator field on `Lᵖ(ℝ; E)` whose orbits are
all continuous, hence strongly measurable, but which is not almost everywhere strongly measurable
for the operator norm with respect to Lebesgue measure. -/
theorem exists_continuous_apply_not_aestronglyMeasurable [Nontrivial E] (hp : p ≠ ∞) :
    ∃ A : ℝ → Lp E p (volume : Measure ℝ) →L[𝕜] Lp E p (volume : Measure ℝ),
      (∀ f, Continuous fun a ↦ A a f) ∧ ¬ AEStronglyMeasurable A volume :=
  ⟨fun a ↦ Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := a)),
    continuous_indicatorMultiplication_Iic_apply hp,
    not_aestronglyMeasurable_indicatorMultiplication_Iic volume (NeZero.ne volume)⟩

end TauCeti.Examples.OperatorField
