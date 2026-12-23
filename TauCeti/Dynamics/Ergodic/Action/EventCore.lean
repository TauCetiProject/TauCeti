/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AEStabilizer
public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Dynamics.Ergodic.Action.Basic
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.LinearAlgebra.Submodule.Selection
import Mathlib.Analysis.Real.Cardinality

/-!
# A flow that detects invariant events

For an action of a connected closed real matrix group, a single flow tests
invariance of null measurable events under the group. The test requires invariance
under all conjugates of the flow. For a commutative group it suffices to
test the flow itself.

In a separable finite measure space, some member of an uncountable family of events is
a limit in measure of other members. For this event the intersection of all
pairwise closed joins of the normal cores of the stabilizers is its own core.
The same assertion holds for the tangent spaces. Apply this to the lines
`v + t • w` to reduce the number of directions in a finite generating set.

This is the selection step of the argument for unipotent groups. In that
application one also needs the Mautner argument to pass from invariance under
a flow to invariance under its conjugates.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Theorem 2.4 and Proposition 2.11.
-/

public section

open Filter MeasureTheory MulAction Set Topology TopologicalSpace Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [R1Space X] [BorelSpace X] [MulAction G X]
  [ContinuousSMul G X] [SMulInvariantMeasure G X μ] [μ.InnerRegularCompactLTTop]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} [MeasureTheory.IsSeparable μ]

private theorem mem_toSubmodule_iff {P : Subgroup Rˣ} (hc : IsClosed (P : Set Rˣ)) {v : R} :
    v ∈ P.linearLieSubalgebra.toSubmodule ↔ ∀ t : ℝ, expUnit (t • v) ∈ P := by
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff hc, mem_linearLieAlgebra_iff]

private theorem exists_event_tangent_of_sup (hρ : IsClosedEmbedding ρ) {A : ℝ → Set X}
    (hA : ∀ t, NullMeasurableSet (A t) μ) :
    ∃ i : ℝ, ∀ v : R, (∀ j : ℝ, j ≠ i →
      v ∈ ((aestabilizer G μ (A i)).normalCore.map ρ).linearLieSubalgebra.toSubmodule ⊔
        ((aestabilizer G μ (A j)).normalCore.map ρ).linearLieSubalgebra.toSubmodule) →
      v ∈ ((aestabilizer G μ (A i)).normalCore.map ρ).linearLieSubalgebra.toSubmodule := by
  obtain ⟨i, hi⟩ := exists_forall_mem_normalCore_aestabilizer_of_mem_topologicalClosure_sup
    (G := G) hA (fun _ ↦ measure_ne_top μ _)
  let N (k : ℝ) := (aestabilizer G μ (A k)).normalCore
  have hc : IsClosed (N i : Set G) :=
    Subgroup.normalCore_isClosed _ (isClosed_aestabilizer (hA i))
  refine ⟨i, ?_⟩
  intro v hv
  rw [mem_toSubmodule_iff (P := (N i).map ρ) (hρ.isClosedMap _ hc)]
  intro t
  have hm (j : ℝ) (hj : j ≠ i) : expUnit (t • v) ∈
      (N i ⊔ N j).topologicalClosure.map ρ := by
    let H := (N i ⊔ N j).topologicalClosure
    have hs : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
    have hle {J : Subgroup G} (h : J ≤ N i ⊔ N j) :
        (J.map ρ).linearLieSubalgebra.toSubmodule ≤ (H.map ρ).linearLieSubalgebra.toSubmodule :=
      fun _ hx ↦ linearLieSubalgebra_mono (map_mono (h.trans (le_topologicalClosure _))) hx
    have hy : v ∈ (H.map ρ).linearLieSubalgebra.toSubmodule :=
      sup_le (hle le_sup_left) (hle le_sup_right) (hv j hj)
    exact (mem_toSubmodule_iff (P := H.map ρ) (hρ.isClosedMap _ hs)).mp hy t
  obtain ⟨g, -, he⟩ := hm (i + 1) (by simp)
  refine ⟨g, hi g ?_, he⟩
  intro j hj
  obtain ⟨a, ha, ha'⟩ := hm j hj
  exact hρ.injective (ha'.trans he.symm) ▸ ha

private theorem exists_direction_event_normalCore (hρ : IsClosedEmbedding ρ)
    (E : Submodule ℝ R) :
    ∃ v ∈ E, (v = 0 → E = ⊥) ∧ ∀ A : Set X, NullMeasurableSet A μ →
      v ∈ ((aestabilizer G μ A).normalCore.map ρ).linearLieSubalgebra.toSubmodule →
      E ≤ ((aestabilizer G μ A).normalCore.map ρ).linearLieSubalgebra.toSubmodule := by
  let K (a : {A : Set X // NullMeasurableSet A μ}) :=
    ((aestabilizer G μ a.val).normalCore.map ρ).linearLieSubalgebra.toSubmodule
  obtain ⟨v, hv, ht⟩ := Submodule.exists_direction_forall_le (K := K)
    (fun f ↦ exists_event_tangent_of_sup (μ := μ) hρ
      (A := fun t ↦ (f t).val) (fun t ↦ (f t).property)) E (IsNoetherian.noetherian E)
  by_cases h : v = 0 → E = ⊥
  · exact ⟨v, hv, h, fun A hA ↦ ht ⟨A, hA⟩⟩
  push Not at h
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  exact ⟨w, hw, fun e ↦ (hn e).elim, fun A hA _ ↦
    ht ⟨A, hA⟩ (h.1.symm ▸ (K ⟨A, hA⟩).zero_mem)⟩

/-- A single flow tests all events for invariance under the group. The test
on an event asks whether the normal core of its stabilizer contains the flow.
If the group is nontrivial the selected flow is nonconstant. -/
theorem exists_flow_forall_mem_normalCore_iff_aestabilizer_eq_top [ConnectedSpace G]
    (hρ : IsClosedEmbedding ρ) :
    ∃ u : ℝ → G, Continuous u ∧ u 0 = 1 ∧ (∀ s t, u (s + t) = u s * u t) ∧
      ((∀ t, u t = 1) → Subsingleton G) ∧ ∀ A : Set X, NullMeasurableSet A μ →
        ((∀ t, u t ∈ (aestabilizer G μ A).normalCore) ↔ aestabilizer G μ A = ⊤) := by
  have hc : IsClosed (ρ.range : Set Rˣ) := hρ.isClosed_range
  let E := ρ.range.linearLieSubalgebra.toSubmodule
  obtain ⟨v, hv, hzero, htest⟩ := exists_direction_event_normalCore (μ := μ) hρ E
  have he : ∀ t : ℝ, expUnit (t • v) ∈ ρ.range :=
    (mem_toSubmodule_iff hc).mp hv
  choose u hu using he
  have hcont : Continuous u := by
    rw [hρ.isEmbedding.continuous_iff]
    simp_rw [Function.comp_def, hu]
    exact continuous_expUnit.comp (continuous_id.smul continuous_const)
  have h0 : u 0 = 1 := hρ.injective (by rw [hu, zero_smul, expUnit_zero, map_one])
  have hm (s t : ℝ) : u (s + t) = u s * u t :=
    hρ.injective (by rw [map_mul, hu, hu, hu, expUnit_add_smul])
  have hle (P : Subgroup G) (hp : IsClosed (P : Set G))
      (h : E ≤ (P.map ρ).linearLieSubalgebra.toSubmodule) : P = ⊤ := by
    have hd : IsPreconnected (ρ.range : Set Rˣ) := (isConnected_range hρ.continuous).isPreconnected
    apply top_unique
    apply (Subgroup.map_le_map_iff_of_injective hρ.injective).mp
    rw [Subgroup.map_top]
    exact le_of_linearLieSubalgebra_le hc hd (hρ.isClosedMap _ hp) (fun _ hx ↦ h hx)
  refine ⟨u, hcont, h0, hm, ?_, ?_⟩
  · intro ht
    have hv0 : v = 0 := by
      apply eq_of_forall_exp_smul_eq
      intro t
      rw [← expUnit_coe, ← hu, ht, map_one, Units.val_one, smul_zero, NormedSpace.exp_zero]
    have := hρ.isEmbedding.t2Space
    have hb := hle ⊥ isClosed_singleton ((hzero hv0).le.trans bot_le)
    have hall (x : G) : x = 1 := Subgroup.mem_bot.mp (hb.ge (Subgroup.mem_top x))
    exact ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
  · intro A hA
    let P := aestabilizer G μ A
    have hp : IsClosed (P.normalCore : Set G) :=
      P.normalCore_isClosed (isClosed_aestabilizer hA)
    refine ⟨fun ht ↦ ?_, fun h t ↦ by rw [h, normalCore_eq_self]; exact mem_top _⟩
    have hvp : v ∈ (P.normalCore.map ρ).linearLieSubalgebra.toSubmodule := by
      rw [mem_toSubmodule_iff (P := P.normalCore.map ρ) (hρ.isClosedMap _ hp)]
      exact fun t ↦ ⟨u t, ht t, hu t⟩
    exact top_unique ((hle _ hp (htest A hA hvp)).ge.trans P.normalCore_le)

/-- In an ergodic action of a connected commutative linear group one flow
is ergodic. Invariance under that flow forces an event to be null or conull. -/
theorem exists_ergodic_flow_of_commGroup {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [ConnectedSpace H] [MulAction H X] [ContinuousSMul H X]
    [ErgodicSMul H X μ] {σ : H →* Rˣ} (hσ : IsClosedEmbedding σ) :
    ∃ u : ℝ → H, Continuous u ∧ u 0 = 1 ∧ (∀ s t, u (s + t) = u s * u t) ∧
      ((∀ t, u t = 1) → Subsingleton H) ∧ ∀ A : Set X, NullMeasurableSet A μ →
        (∀ t, (u t • ·) ⁻¹' A =ᵐ[μ] A) → EventuallyEmptyOrUniv A (ae μ) := by
  obtain ⟨u, hu, h0, hm, hs, h⟩ :=
    exists_flow_forall_mem_normalCore_iff_aestabilizer_eq_top (μ := μ) hσ
  refine ⟨u, hu, h0, hm, hs, ?_⟩
  intro A hA hi
  apply MulAction.aeconst_of_aestabilizer_eq_top H hA
  apply (h A hA).mp
  intro t
  rw [normalCore_eq_self, ← Subgroup.inv_mem_iff, inv_mem_aestabilizer_iff]
  exact hi t

end TauCeti
