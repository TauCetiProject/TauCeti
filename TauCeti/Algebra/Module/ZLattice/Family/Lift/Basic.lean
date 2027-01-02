/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Algebra.Module.ZLattice.Family.Basic

/-!
# Continuous lifts of maps into a period quotient

Let `P : Y → (Λ →ₗ[ℤ] E)` be a continuous family of injective period maps with discrete finitely
generated ranges, with total space the orbit space `X = (Y × E)/Λ` of the period translation action;
it is a family of tori when the lattices have full rank, which is not assumed here. The orbit map
`Y × E → X` is a covering map (`TauCeti.isAddQuotientCoveringMap_torusFamily_mk`), and this file
applies the lifting theory of covering maps to it.

A continuous map `σ : Z → X` from a simply connected, locally path-connected space has a
continuous vector lift `β : Z → E`, with `σ z = [p (σ z), β z]` for the projection `p : X → Y`
(`TauCeti.exists_continuous_lift_torusFamily`). Two continuous lifts differ by a single period
(`TauCeti.exists_eq_add_period_of_mk_eq_mk`), since a continuous family of periods over a
preconnected space is a single period (`TauCeti.exists_eq_period_of_mem_range`). The regularity of
the lifts of smooth and holomorphic maps is in
`TauCeti.Algebra.Module.ZLattice.Family.Lift.ContMDiff`.

## Main results

* `TauCeti.exists_continuous_lift_torusFamily`: maps from simply connected, locally path-connected
  spaces lift continuously to `E`.
* `TauCeti.exists_eq_add_period_of_mk_eq_mk`: two continuous lifts differ by a single period.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition 1.33 (the lifting criterion) and Proposition 1.34 (uniqueness of lifts).
-/

public section

open Function

namespace TauCeti

variable {Y : Type*} [TopologicalSpace Y] {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  {Z : Type*} [TopologicalSpace Z] [∀ y, Module.Finite ℤ (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))
include hcont hinj

/-- **Lifting maps into a period quotient.** A continuous map `σ` from a simply connected,
locally path-connected space `Z` into the orbit space `(Y × E)/Λ` has a continuous vector lift: a
continuous `β : Z → E` with `σ z = [p (σ z), β z]`, where `p` is the projection to `Y`. -/
theorem exists_continuous_lift_torusFamily [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    {σ : Z → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E)}
    (hσ : Continuous σ) :
    ∃ β : Z → E, Continuous β ∧
      ∀ z, Quotient.mk _ (torusFamilyProjection P (σ z), β z) = σ z := by
  let _ := periodAddAction P
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep (σ z₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isAddQuotientCoveringMap_torusFamily_mk P hcont hinj).isCoveringMap
    |>.existsUnique_continuousMap_lifts ⟨σ, hσ⟩ z₀ e₀ he₀
  refine ⟨fun z ↦ (F z).2, continuous_snd.comp F.continuous, fun z ↦ ?_⟩
  have hz : Quotient.mk _ (F z) = σ z := congrFun hF z
  rw [← hz, torusFamilyProjection_mk]

/-- **Uniqueness of lifts up to a period.** Over a preconnected space `Z`, two continuous vector
lifts `β`, `β'` of the same map into the orbit space `(Y × E)/Λ`, lying over `f`, differ by a
single period: `β' z = β z + P (f z) l` for one `l : Λ`. -/
theorem exists_eq_add_period_of_mk_eq_mk [PreconnectedSpace Z] {f : Z → Y} (hf : Continuous f)
    {β β' : Z → E} (hβ : Continuous β) (hβ' : Continuous β')
    (h : ∀ z, letI := periodAddAction P
      Quotient.mk (AddAction.orbitRel Λ (Y × E)) (f z, β' z) = Quotient.mk _ (f z, β z)) :
    ∃ l : Λ, ∀ z, β' z = β z + P (f z) l := by
  let _ := periodAddAction P
  obtain ⟨l, hl⟩ := exists_eq_period_of_mem_range P hcont hinj hf (hβ'.sub hβ) fun z ↦
    ((mem_orbit_periodAddAction_iff P).1 (Quotient.exact (h z))).2
  exact ⟨l, fun z ↦ eq_add_of_sub_eq' (hl z)⟩

end TauCeti
