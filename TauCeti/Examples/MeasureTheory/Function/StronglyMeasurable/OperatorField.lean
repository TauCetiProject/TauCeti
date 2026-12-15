/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Worked check: orbitwise measurability is weaker than operator-norm measurability

An operator field `A : S → (X →L[𝕜] Y)` is *orbitwise* strongly measurable when
`s ↦ A s x` is strongly measurable for every fixed `x`. If `A` is strongly measurable for the
operator norm then it is orbitwise strongly measurable, by continuity of evaluation. This file
shows that the converse fails, even for fields with continuous orbits, so orbitwise hypotheses
(as in `MeasureTheory.StronglyMeasurable.clm_apply_of_forall`) are genuinely weaker than
operator-norm ones (as in `MeasureTheory.StronglyMeasurable.clm_apply`).

The example is the field of cut-offs to half-lines on `Lᵖ(ℝ; E)`: the parameter `a : ℝ` acts by
multiplication with the indicator of `Iic a`, `P a = MeasureTheory.Lp.indicatorMultiplication`.

* For `p < ∞` every orbit `a ↦ P a f` is continuous, because the symmetric difference of `Iic a`
  and `Iic b` has Lebesgue measure `|a - b|`
  (`TauCeti.Examples.OperatorField.continuous_indicatorMultiplication_Iic_apply`).
* For every exponent and nontrivial `E`, distinct parameters give operators at distance at least
  `1`: `P b - P a` is the identity on functions supported in `Ioc a b`
  (`TauCeti.Examples.OperatorField.one_le_dist_indicatorMultiplication_Iic`). An almost everywhere
  strongly measurable map takes almost all its values in a separable set, which meets a
  `1`-separated family in a countable set. Hence `P` is not almost everywhere strongly measurable
  for any nonzero measure on `ℝ` vanishing on singletons
  (`TauCeti.Examples.OperatorField.not_aestronglyMeasurable_indicatorMultiplication_Iic`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 1.1 (strong measurability and the Pettis measurability theorem).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal symmDiff

namespace TauCeti.Examples.OperatorField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `p < ∞`, every orbit of the field of cut-offs to half-lines on `Lᵖ(ℝ; E)` is continuous. -/
theorem continuous_indicatorMultiplication_Iic_apply (hp : p ≠ ∞) (f : Lp E p volume) :
    Continuous fun a : ℝ ↦ Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := a)) f := by
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  refine Lp.tendsto_indicatorMultiplication_of_tendsto_measure_symmDiff hp _ _ ?_ f
  -- The symmetric difference of `Iic b` and `Iic a` is `Ioc (min b a) (max b a)`.
  have hvol (b : ℝ) : volume (Iic b ∆ Iic a) = ENNReal.ofReal |b - a| := by
    have h : Iic b ∆ Iic a = Ioc (min b a) (max b a) := by
      ext x
      simp only [mem_symmDiff, mem_Iic, mem_Ioc, le_max_iff, not_le]
      grind
    rw [h, Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]
  simp_rw [hvol]
  have h : Tendsto (fun b : ℝ ↦ |b - a|) (𝓝 a) (𝓝 0) := by
    simpa using ((continuous_id.sub continuous_const).abs.tendsto a : Tendsto _ _ (𝓝 |a - a|))
  simpa using ENNReal.tendsto_ofReal h

/-- On a nontrivial `E`, the cut-offs to two distinct half-lines are at operator-norm distance at
least `1`, for every exponent `p`. -/
theorem one_le_dist_indicatorMultiplication_Iic [Nontrivial E] {a b : ℝ} (hab : a ≠ b) :
    1 ≤ dist (Lp.indicatorMultiplication (E := E) (μ := volume) 𝕜 p (measurableSet_Iic (a := a)))
      (Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := b))) := by
  wlog h : a < b generalizing a b
  · rw [dist_comm]
    exact this hab.symm ((Ne.symm hab).lt_of_le (not_lt.1 h))
  rw [dist_comm, dist_eq_norm]
  refine Lp.one_le_norm_indicatorMultiplication_sub _ _ measurableSet_Ioc Ioc_subset_Iic_self
    (Set.disjoint_left.2 fun x hx hxa ↦ (not_le.2 hx.1) hxa) ?_ measure_Ioc_lt_top.ne
  simpa using h

/-- **Orbitwise measurability does not imply operator-norm measurability.** On a nontrivial `E`,
the field of cut-offs to half-lines on `Lᵖ(ℝ; E)` is not almost everywhere strongly measurable for
the operator norm, for any nonzero measure on `ℝ` vanishing on singletons. Its orbits are
continuous for `p < ∞` (`continuous_indicatorMultiplication_Iic_apply`). -/
theorem not_aestronglyMeasurable_indicatorMultiplication_Iic [Nontrivial E] (μ : Measure ℝ)
    [NullSingletonClass μ] (hμ : μ ≠ 0) :
    ¬ AEStronglyMeasurable (fun a : ℝ ↦
      Lp.indicatorMultiplication (E := E) (μ := volume) 𝕜 p (measurableSet_Iic (a := a))) μ := by
  rw [← Measure.restrict_univ (μ := μ)]
  exact not_aestronglyMeasurable_restrict_of_pairwise_le_dist (by simpa using hμ) one_pos
    fun a _ b _ hab ↦ one_le_dist_indicatorMultiplication_Iic hab

/-- There is an operator field on `Lᵖ(ℝ; E)`, `p < ∞`, whose orbits are all continuous, hence
strongly measurable, but which is not almost everywhere strongly measurable for the operator norm
with respect to Lebesgue measure. -/
theorem exists_stronglyMeasurable_apply_not_aestronglyMeasurable [Nontrivial E] (hp : p ≠ ∞) :
    ∃ A : ℝ → Lp E p (volume : Measure ℝ) →L[𝕜] Lp E p (volume : Measure ℝ),
      (∀ f, Continuous fun a ↦ A a f) ∧ (∀ f, StronglyMeasurable fun a ↦ A a f) ∧
        ¬ AEStronglyMeasurable A volume :=
  ⟨fun a ↦ Lp.indicatorMultiplication 𝕜 p (measurableSet_Iic (a := a)),
    continuous_indicatorMultiplication_Iic_apply hp,
    fun f ↦ (continuous_indicatorMultiplication_Iic_apply hp f).stronglyMeasurable,
    not_aestronglyMeasurable_indicatorMultiplication_Iic volume (NeZero.ne volume)⟩

end TauCeti.Examples.OperatorField
