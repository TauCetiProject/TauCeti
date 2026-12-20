/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Ergodic
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet.Group

/-!
# A minimal algebraic support is a coset

An algebraic submonoid of a linear group is a group, by the descending
chain condition applied to left translates. Translating the minimal set
to the identity produces such a submonoid.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open TauCeti Subgroup MeasureTheory Set MulAction

namespace TauCeti

namespace IsMinimalAlgebraicSupport

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
  {x : X} [DiscreteTopology (stabilizer G x)] {c : G → ι → ℝ} {M : Set G}
  (hM : IsMinimalAlgebraicSupport c x ν M) (ha : HasAlgebraicTranslates c) (hc : Continuous c)
  {U : Subgroup G} [ConnectedSpace U] [ErgodicSMul U X ν]
  {P : G → Prop} (hU : GeneratedByFlows U P)
  (hp : ∀ u : ℝ → G, Continuous u → u 0 = 1 →
    (∀ s t, u (s + t) = u s * u t) → (∀ t, P (u t)) → HasPolynomialTranslates c u)

include hM ha hc hU hp in
/-- A minimal algebraic set of positive projected measure is a right coset
of an algebraic subgroup containing the acting group. -/
theorem exists_subgroup [Finite ι] :
    ∃ (H : Subgroup G) (a : G), U ≤ H ∧ IsAlgebraicSet c (H : Set G) ∧
      (∀ g, g ∈ H ↔ g * a ∈ M) ∧ M = (· * a) '' (H : Set G) := by
  obtain ⟨a, he⟩ :=
    essentialLifts_nonempty _ _ _ (HereditarilyLindelofSpace.isLindelof _) hM.positive
  have ham := ((mem_essentialLifts_iff _ _ _).mp he).1
  let S := (· * a) ⁻¹' M
  have hs : IsAlgebraicSet c S := by
    exact hM.algebraic.preimage_mul_right ha a
  have h1 : 1 ∈ S := by simpa [S] using ham
  have hmul (g : G) (hg : g ∈ S) (k : G) (hk : k ∈ S) : g * k ∈ S := by
    have h := hM.mul_inv_mul_mem ha hc hU hp he (b := k * a) hk (y := g * a) hg
    simpa only [S, mem_preimage, mul_inv_cancel_left, mul_assoc] using h
  let H : Subgroup G :=
    { carrier := S
      one_mem' := h1
      mul_mem' := fun hg hk ↦ hmul _ hg _ hk
      inv_mem' := fun hg ↦ hs.inv_mem ha h1 hmul hg }
  refine ⟨H, a, fun g hg ↦ hM.mul_mem ha hc U hg ham, hs, fun _ ↦ Iff.rfl, ?_⟩
  ext g
  constructor
  · intro hg
    exact ⟨g * a⁻¹, show g * a⁻¹ * a ∈ M by simpa using hg, inv_mul_cancel_right g a⟩
  · rintro ⟨b, hb, rfl⟩
    exact hb

end IsMinimalAlgebraicSupport

end TauCeti
