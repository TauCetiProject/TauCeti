/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Oscillation
public import TauCeti.Analysis.Sobolev.LipschitzDomain.SegmentChain

/-!
# Oscillation of Sobolev functions with bounded gradient on Lipschitz domains

A bounded Lipschitz domain `Ω` has segment-chain data: for some constants `C` and `δ > 0`, any two
points `x, y ∈ Ω` with `‖x - y‖ < δ` are joined by three segments in `Ω` of total length at most
`C ‖x - y‖` (`Set.IsLipschitzDomain.exists_segment_chain`). Covering the compact closure of `Ω` by
finitely many balls of radius `δ / 2` and applying the chain estimate
`TauCeti.W1p.dist_preciseRepresentative_le_of_segment_chain`, we get that on a bounded
preconnected Lipschitz domain the precise representative of every `u ∈ W^{1,p}(Ω)` whose weak
gradient is essentially bounded by `M` varies by at most `C' M` on `Ω`, for some constant `C'`
depending only on `Ω`
(`TauCeti.W1p.exists_dist_preciseRepresentative_le_of_isLipschitzDomain`). The
Poincaré–Wirtinger inequality at `p = ∞` with a constant that is not explicit also follows from
Rellich compactness
(`TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator`).

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.8.1 and §5.8.2.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Metric TauCeti.MeasureTheory
open scoped ENNReal NNReal Finset

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Oscillation on bounded Lipschitz domains.** On a bounded preconnected Lipschitz domain `Ω`
there is a constant `C`, depending only on `Ω`, such that the precise representative of every
`u ∈ W^{1,p}(Ω)` whose weak gradient is essentially bounded by `M` on `Ω` varies by at most `C M`
on `Ω`. -/
theorem W1p.exists_dist_preciseRepresentative_le_of_isLipschitzDomain {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hΩ : (Ω : Set E).IsLipschitzDomain E')
    (hb : Bornology.IsBounded (Ω : Set E)) (hconn : IsPreconnected (Ω : Set E)) :
    ∃ C : ℝ≥0, ∀ (u : W1p μ Ω p) (M : ℝ≥0), (∀ᵐ x ∂μ.restrict Ω, ‖W1p.gradient u x‖ ≤ M) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist (preciseRepresentative μ (W1p.value u) x)
        (preciseRepresentative μ (W1p.value u) y) ≤ C * M := by
  obtain ⟨C, δ, hδ, hchain⟩ := hΩ.exists_segment_chain hb
  obtain ⟨t, -, htfin, ht⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hb.isCompact_closure (ε := δ / 2)
      (by positivity)
  refine ⟨htfin.toFinset.card * C * δ, fun u M hM x hx y hy ↦ ?_⟩
  push_cast
  exact W1p.dist_preciseRepresentative_le_of_segment_chain u hM hconn hchain
    (by simpa using ht) hx hy

end TauCeti
