/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.ComponentKernel.Domain
import TauCeti.Dynamics.Ergodic.Action.UniformVisits
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Uniform visits on a compact domain for component measures

Given a weak maximal inequality, choose a compact subset of a component
domain that loses arbitrarily little measure. On this subset one can impose
an almost sure condition and bound the time outside compact translates
of the domain for every window. The subset does not depend on the error
in this bound.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent
  groups over local fields on homogeneous spaces*, Invent. Math. 116 (1994),
  Basic Lemma 7.5, pp. 372–376. The two points in a pair of returns must use
  the same compact domain and the same visit bound.
-/

public section

open Set MeasureTheory TauCeti
open scoped ENNReal Pointwise

/-- Under a weak maximal inequality, choose a compact subset `Q` of a component
domain `C` with small complement. All points of `Q` satisfy `p`. For each positive
`r`, a single compact `V` bounds visits outside `V • C` for all points and windows. -/
theorem IsClosed.exists_isComponentDomain_uniform_visits
    {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {U : Subgroup G} [MeasurableSpace U]
    {μ : Measure X} [IsFiniteMeasure μ] [SMulInvariantMeasure U X μ]
    {m : Measure U} {F : ι → Set U} {D : ℝ≥0∞} (hU : IsClosed (U : Set G))
    (hD : D ≠ ∞) (hmax : ∀ {A : Set X}, MeasurableSet A → ∀ r : ℝ≥0∞,
      r * μ {x | ∃ i, r * m (F i) < m (F i ∩ (· • x) ⁻¹' A)} ≤ D * μ A)
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ C Q : Set X, IsComponentDomain U μ C ∧ IsCompact Q ∧ Q ⊆ C ∧ μ Qᶜ < ε ∧
      (∀ x ∈ Q, p x) ∧ ∀ r : ℝ≥0∞, 0 < r → ∃ V : Set U, IsCompact V ∧ ∀ x ∈ Q, ∀ i,
        m (F i ∩ (· • x) ⁻¹' (V • C)ᶜ) ≤ r * m (F i) := by
  have : SigmaCompactSpace U := hU.sigmaCompactSpace
  obtain ⟨C, hc, hmc⟩ := hU.exists_isComponentDomain μ (ENNReal.half_pos he).ne'
  obtain ⟨A, ha, hma, hv⟩ := exists_uniform_visits_of_maximal_ineq
    (measure_ne_top μ _) hD hmax hc.isCompact (ENNReal.half_pos he).ne'
  have hle : μ Aᶜ < ε := by
    have hs : Aᶜ ⊆ Cᶜ ∪ (C \ A) := by grind
    exact ((measure_mono hs).trans (measure_union_le _ _)).trans_lt
      ((ENNReal.add_lt_add hmc hma).trans_eq (ENNReal.add_halves ε))
  let T := {x ∈ A | p x}
  have heq : T =ᵐ[μ] A := hp.mono fun x hx ↦ and_iff_left hx
  have ht : μ Tᶜ < ε := by rwa [measure_congr heq.compl]
  obtain ⟨W, hw, ho, hm⟩ := Tᶜ.exists_isOpen_lt_of_lt ε ht
  have hsub : Wᶜ ⊆ T := compl_subset_comm.mp hw
  have hA : Wᶜ ⊆ A := hsub.trans fun _ h ↦ h.1
  refine ⟨C, Wᶜ, hc, hc.isCompact.of_isClosed_subset ho.isClosed_compl (hA.trans ha),
    hA.trans ha, by rwa [compl_compl], fun _ hx ↦ (hsub hx).2, fun r hr ↦ ?_⟩
  obtain ⟨V, hV, h⟩ := hv r hr
  exact ⟨V, hV, fun x hx ↦ h x (hA hx)⟩
