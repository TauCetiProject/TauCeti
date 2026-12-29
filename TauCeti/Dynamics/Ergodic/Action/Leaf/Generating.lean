/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct.Invariant
public import TauCeti.Dynamics.Ergodic.Action.ExpandingAction
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# An invariant partition inside contracting orbits gives the point partition modulo null sets

For the relative product, almost every pair is recurrent. Two recurrent
points on the same contracting orbit coincide if they return together.
Thus the conditional law given the invariant label is a point mass.
The label generates the entire sigma algebra up to null sets.
-/

public section

open MeasureTheory ProbabilityTheory MulAction Set Filter
open scoped Topology

namespace TauCeti

variable {X V Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [Group V] [TopologicalSpace V] [MulAction V X] [ContinuousSMul V X]
  {μ : Measure X} (A : ExpandingAction μ V)

/-- A recurrent pair in a single contracting orbit is a diagonal pair. -/
theorem ExpandingAction.eq_of_recurrent_pair {x y : X}
    (h : ∀ s ∈ 𝓝 (x, y), ∃ᶠ n in atTop,
      (Prod.map A.T.symm A.T.symm)^[n] (x, y) ∈ s)
    (ho : y ∈ orbit V x) : x = y := by
  by_contra hne
  obtain ⟨s, t, hs, ht, hd⟩ := t2_separation_nhds hne
  have hc : {p : V × X | p.1 • p.2 ∈ s} ∈ 𝓝 ((1 : V), x) :=
    continuous_smul.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨U, hu, r, hr, hsub⟩ := mem_nhds_prod_iff.mp hc
  obtain ⟨v, rfl⟩ := ho
  obtain ⟨n, hn, hv⟩ := ((h (r ×ˢ t) (prod_mem_nhds hr ht)).and_eventually
    (A.contracting v hu)).exists
  rw [Prod.map_iterate] at hn
  have hmem : A.T.symm^[n] (v • x) ∈ s := by
    rw [iterate_smul_of_equivariant A.equivariant_symm]
    exact hsub (a := (A.D.symm^[n] v, A.T.symm^[n] x)) ⟨hv, hn.1⟩
  exact Set.disjoint_left.mp hd hmem hn.2

variable [SecondCountableTopology X] [OpensMeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [IsFiniteMeasure μ] [mY : MeasurableSpace Y] [MeasurableEq Y] {a : X → Y}

/-- The law conditioned on an invariant orbit label is a point mass. -/
theorem ExpandingAction.ae_ae_conditionalMeasure_eq_self_of_orbit (ha : Measurable a)
    (hi : ∀ x y, a (A.T.symm y) = a (A.T.symm x) ↔ a y = a x) {u : Set X} (hu : ∀ᵐ x ∂μ, x ∈ u)
    (ho : ∀ x ∈ u, ∀ y ∈ u, a y = a x → y ∈ orbit V x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditionalMeasure μ a x, x = y := by
  have hp := MeasurePreserving.relativeSelfJoining_measurePreserving A.preserving_symm ha hi
  rw [relativeSelfJoining_eq_compProd ha] at hp
  have hr := Measure.ae_ae_of_ae_compProd hp.conservative.ae_frequently_mem_of_mem_nhds
  simp_rw [conditionalMeasure_def]
  filter_upwards [hr, hu, ae_ae_conditionalMeasure_of_ae ha hu, ae_ae_conditionalMeasure_eq ha μ]
      with x hx hux hy hm
  simp_rw [conditionalMeasure_def] at hy hm
  filter_upwards [hx, hy, hm] with y hret huy hym using
    A.eq_of_recurrent_pair hret (ho x hux y huy hym)

/-- Suppose the label partition is invariant and equal labels force a common
contracting orbit on a conull set. Each measurable set then agrees up to a null set
with a set measurable for the label. -/
theorem ExpandingAction.exists_measurableSet_comap_ae_eq_of_mem_orbit (ha : Measurable a)
    (hi : ∀ x y, a (A.T.symm y) = a (A.T.symm x) ↔ a y = a x) {u : Set X} (hu : ∀ᵐ x ∂μ, x ∈ u)
    (ho : ∀ x ∈ u, ∀ y ∈ u, a y = a x → y ∈ orbit V x) (s : Set X) (hs : MeasurableSet s) :
    ∃ t : Set X, MeasurableSet[mY.comap a] t ∧ s =ᵐ[μ] t := by
  let zset := {z | factorDisintegration a μ z s = 1}
  have hzset : MeasurableSet zset := measurableSet_eq_fun
    ((factorDisintegration a μ).measurable_coe hs) measurable_const
  refine ⟨a ⁻¹' zset, ⟨zset, hzset, rfl⟩, ?_⟩
  filter_upwards [A.ae_ae_conditionalMeasure_eq_self_of_orbit ha hi hu ho] with x hx
  simp only [Set.mem_preimage, zset, Set.mem_ofPred_eq]
  rw [← conditionalMeasure_def]
  rw [← mem_ae_iff_prob_eq_one hs, ← Filter.eventually_mem_set]
  exact ⟨fun h ↦ hx.mono fun _ he ↦ he ▸ h,
    fun h ↦ ((hx.and h).exists.elim fun _ h ↦ h.1.symm ▸ h.2)⟩

end TauCeti
