/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TotalVariation
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Topology.MetricSpace.Betweenness

/-!
# Path coupling

Let `κ` be a Markov kernel on a finite metric space `S`, and let `E` be a relation on `S` such that
every pair of distinct points satisfies `E` or has a third point `z` on a geodesic between them,
`dist x z + dist z y = dist x y`; for instance, the edges of a connected graph with its path metric.
**Path coupling** (Bubley and Dyer) says that a contraction of the Wasserstein distance by a factor
`c` checked only on the pairs of `E`,

```text
W_p (κ x, κ y) ≤ c * edist x y    for E x y,
```

holds for all pairs, by the triangle inequality along a chain of `E`-pairs, and then for all initial
laws: `W_p (κ ∘ₘ μ, κ ∘ₘ ν) ≤ c * W_p (μ, ν)`. Iterating, `W_p` contracts by `c ^ t` in `t` steps.

On a space whose distinct points are at distance at least `1`, the `1`-Wasserstein distance bounds
the total variation distance. Comparing the chain started at `x` with the stationary chain gives
`d(t) ≤ c ^ t * diam S` for the distance to an invariant probability measure, and hence, for
`c ≤ exp (-α)`, the mixing time bound `t_mix(ε) ≤ ⌈(log (diam S) - log ε) / α⌉`.

The contraction of the iterates and the bounds on `d(t)` and `t_mix(ε)` hold on every bounded,
separable pseudometric space with a standard Borel measurable structure containing the open sets;
only the extension from `E` to all pairs uses finiteness.

## Main statements

* `ProbabilityTheory.Kernel.wassersteinEDist_apply_le_mul_edist`: a Wasserstein contraction of
  the rows checked on `E` holds for all pairs of rows.
* `ProbabilityTheory.Kernel.wassersteinEDist_comp_le`: **path coupling**,
  `W_p (κ ∘ₘ μ, κ ∘ₘ ν) ≤ c * W_p (μ, ν)`.
* `ProbabilityTheory.Kernel.wassersteinEDist_pow_comp_le`: the `t`-step contraction by `c ^ t`.
* `ProbabilityTheory.Kernel.tvToStationary_le_pow_mul_diam`: `d(t) ≤ c ^ t * diam S` when
  distinct points are at distance at least `1`.
* `ProbabilityTheory.Kernel.mixingTime_le_ceil_log_diam_sub_log_div`: for `c ≤ exp (-α)`,
  `t_mix(ε) ≤ ⌈(log (diam S) - log ε) / α⌉`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Theorem 14.6 and Corollary 14.8.
* R. Bubley and M. Dyer, *Path coupling: a technique for proving rapid mixing in Markov chains*,
  Proceedings of the 38th Annual Symposium on Foundations of Computer Science, 1997, 223–231.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {p : ℝ≥0∞} {c : ℝ≥0}

section Finite

variable [MetricSpace S] [MeasurableSingletonClass S] [Finite S]

/-- **Path coupling, for the rows.** On a finite metric space, let every pair of distinct points
satisfy `E` or have a point between them distinct from both. If the rows of a finite kernel `κ`
satisfy `W_p (κ x, κ y) ≤ c * edist x y` for the pairs of `E`, with `1 ≤ p`, then they satisfy it
for all pairs. -/
theorem wassersteinEDist_apply_le_mul_edist (κ : Kernel S S) [IsFiniteKernel κ] (hp : 1 ≤ p)
    {E : S → S → Prop}
    (hE : ∀ x y, x ≠ y → E x y ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y)
    (hc : ∀ x y, E x y → wassersteinEDist p (κ x) (κ y) ≤ c * edist x y) (x y : S) :
    wassersteinEDist p (κ x) (κ y) ≤ c * edist x y := by
  refine induction_on_dist_add_dist_eq hE (fun x ↦ by simp [wassersteinEDist_self]) hc
    (fun x y z _ _ hz hxz hzy ↦ ?_) x y
  -- Split at the point `z` between `x` and `y` with the triangle inequality.
  calc wassersteinEDist p (κ x) (κ y)
      ≤ wassersteinEDist p (κ x) (κ z) + wassersteinEDist p (κ z) (κ y) :=
        wassersteinEDist_triangle .of_discrete hp _ _ _
    _ ≤ c * edist x z + c * edist z y := add_le_add hxz hzy
    _ = c * edist x y := by
        rw [← mul_add, edist_dist, edist_dist, edist_dist,
          ← ENNReal.ofReal_add dist_nonneg dist_nonneg, hz]

/-- **Path coupling** (Bubley and Dyer). On a finite metric space, let every pair of distinct
points satisfy `E` or have a point between them distinct from both. If the rows of a Markov kernel
`κ` satisfy `W_p (κ x, κ y) ≤ c * edist x y` for the pairs of `E`, with `1 ≤ p < ∞`, then
`W_p (κ ∘ₘ μ, κ ∘ₘ ν) ≤ c * W_p (μ, ν)` for all probability measures `μ` and `ν`. -/
theorem wassersteinEDist_comp_le (κ : Kernel S S) [IsMarkovKernel κ] (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {E : S → S → Prop}
    (hE : ∀ x y, x ≠ y → E x y ∨ ∃ z, z ≠ x ∧ z ≠ y ∧ dist x z + dist z y = dist x y)
    (hc : ∀ x y, E x y → wassersteinEDist p (κ x) (κ y) ≤ c * edist x y)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ c * wassersteinEDist p μ ν := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  exact wassersteinEDist_comp_le_mul hp1 hp (hasFiniteMoment_of_boundedSpace _)
    (hasFiniteMoment_of_boundedSpace _) (κ.wassersteinEDist_apply_le_mul_edist hp1 hE hc)

end Finite

section Bounded

variable [PseudoMetricSpace S] [OpensMeasurableSpace S] [TopologicalSpace.SeparableSpace S]
  [StandardBorelSpace S] [BoundedSpace S]

/-- **Contraction of the `t`-step laws.** On a bounded separable pseudometric space with a standard
Borel measurable structure containing the open sets, if the rows of a Markov kernel `κ` satisfy
`W_p (κ x, κ y) ≤ c * edist x y` for all pairs, with `1 ≤ p < ∞`, then
`W_p ((κ ^ t) ∘ₘ μ, (κ ^ t) ∘ₘ ν) ≤ c ^ t * W_p (μ, ν)` for all probability measures `μ` and `ν`. -/
theorem wassersteinEDist_pow_comp_le (κ : Kernel S S) [IsMarkovKernel κ] (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) (hκ : ∀ x y, wassersteinEDist p (κ x) (κ y) ≤ c * edist x y) (t : ℕ)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wassersteinEDist p ((κ ^ t : Kernel S S) ∘ₘ μ) ((κ ^ t : Kernel S S) ∘ₘ ν) ≤
      c ^ t * wassersteinEDist p μ ν := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  induction t with
  | zero => simp [one_def]
  | succ t ih =>
    rw [pow_succ', mul_def, ← Measure.comp_assoc, ← Measure.comp_assoc, pow_succ', mul_assoc]
    exact (wassersteinEDist_comp_le_mul hp1 hp (hasFiniteMoment_of_boundedSpace _)
      (hasFiniteMoment_of_boundedSpace _) hκ).trans (by gcongr)

/-- **Distance to stationarity under a Wasserstein contraction.** On a bounded separable
pseudometric space with a standard Borel measurable structure containing the open sets, whose
distinct points are at distance at least `1`, if the rows of a Markov kernel `κ` satisfy
`W₁ (κ x, κ y) ≤ c * edist x y` for all pairs, then the distance to an invariant probability
measure `π` after `t` steps is at most `c ^ t` times the diameter of the space. -/
theorem tvToStationary_le_pow_mul_diam (κ : Kernel S S) [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hone : ∀ x y : S, x ≠ y → 1 ≤ dist x y)
    (hκ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ c * edist x y) (t : ℕ) :
    κ.tvToStationary π t ≤ (c : ℝ) ^ t * Metric.diam (univ : Set S) := by
  have hD : Metric.ediam (univ : Set S) ≠ ∞ :=
    Metric.isBounded_iff_ediam_ne_top.1 (Bornology.isBounded_univ.2 ‹_›)
  rw [tvToStationary_def]
  refine Real.iSup_le (fun x ↦ ?_) (by positivity)
  -- A Dirac law is at `W₁`-distance at most the diameter from every probability measure.
  have hdirac : wassersteinEDist 1 (Measure.dirac x) π ≤ Metric.ediam (univ : Set S) := by
    refine (wassersteinEDist_le (isCoupling_prod (Measure.dirac x) π) 1).trans ?_
    refine (eLpNorm_le_of_ae_eNorm_bound (C := Metric.ediam (univ : Set S))
      measurable_edist.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)).trans (by simp)
    rw [eNorm_eq_self]
    exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  -- Compare the chain started at `x` with the stationary chain started from `π`.
  have hW : wassersteinEDist 1 ((κ ^ t) x) π ≤ c ^ t * Metric.ediam (univ : Set S) := by
    have h := κ.wassersteinEDist_pow_comp_le le_rfl ENNReal.one_ne_top hκ t (Measure.dirac x) π
    rw [Measure.dirac_bind (κ ^ t).measurable, hπ.pow_comp] at h
    exact h.trans (by gcongr)
  -- Distinct points are at distance at least `1`, so `W₁` bounds the total variation distance.
  have hTV := mul_etvDist_le_two_mul_wassersteinEDist_one (μ := (κ ^ t) x) (ν := π) (r := 1)
    fun x y hxy ↦ by
      rw [edist_dist]
      exact ENNReal.one_le_ofReal.2 (hone x y hxy)
  rw [one_mul] at hTV
  have h2 : 2 * wassersteinEDist 1 ((κ ^ t) x) π ≤ 2 * (c ^ t * Metric.ediam (univ : Set S)) := by
    gcongr
  have h := ENNReal.toReal_mono (by finiteness) (hTV.trans h2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at h
  rw [tvDist, Metric.diam]
  linarith

/-- **Mixing time under a Wasserstein contraction.** Under the hypotheses of
`ProbabilityTheory.Kernel.tvToStationary_le_pow_mul_diam`, if `c ≤ exp (-α)` with `0 < α`, then for
`0 < ε` the mixing time is at most `⌈(log (diam S) - log ε) / α⌉`. -/
theorem mixingTime_le_ceil_log_diam_sub_log_div (κ : Kernel S S) [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hone : ∀ x y : S, x ≠ y → 1 ≤ dist x y)
    (hκ : ∀ x y, wassersteinEDist 1 (κ x) (κ y) ≤ c * edist x y) {α ε : ℝ} (hα : 0 < α)
    (hcα : (c : ℝ) ≤ Real.exp (-α)) (hε : 0 < ε) :
    κ.mixingTime π ε ≤ ⌈(Real.log (Metric.diam (univ : Set S)) - Real.log ε) / α⌉₊ := by
  refine mixingTime_le_of_tvToStationary_le
    ((κ.tvToStationary_le_pow_mul_diam hπ hone hκ _).trans ?_)
  set D := Metric.diam (univ : Set S)
  set t := ⌈(Real.log D - Real.log ε) / α⌉₊
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  rcases hD0.eq_or_lt with hD | hD
  · rw [← hD, mul_zero]
    exact hε.le
  -- After `t` steps, `exp (-α t) ≤ ε / D`.
  have ht : Real.log D - Real.log ε ≤ α * t := (div_le_iff₀' hα).1 (Nat.le_ceil _)
  calc (c : ℝ) ^ t * D ≤ Real.exp (-α) ^ t * D := by gcongr
    _ = Real.exp (-(α * t)) * D := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-(Real.log D - Real.log ε)) * D := by gcongr
    _ = ε := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hε, Real.exp_log hD]
        field_simp

end Bounded

end ProbabilityTheory.Kernel
