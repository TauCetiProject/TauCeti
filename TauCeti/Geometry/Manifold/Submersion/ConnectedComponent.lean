/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Topology.LocallyConstant.Preconnected

/-!
# Fibre components through a section of a submersion

For a submersion with locally connected, boundaryless source, the fibre components meeting a
continuous section together form an open set. In particular this applies to the unit section
of the source map of a Lie groupoid, even when the total arrow space is non-Hausdorff.

The local ingredient is the family of sections from
`Manifold.IsSubmersionAt.exists_contMDiffOn_uncurry_section`. Evaluating the family at a fixed
base point sends a connected neighbourhood into one fibre and fixes the points there already
in that fibre. Thus nearby points in the same fibre belong to the same component.
-/

public section

open Function Set Filter Topology
open scoped ContDiff Manifold

namespace Manifold

variable {𝕜 E F H G M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [LocallyConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω} {f : M → N}

/-- Near a submersion point, any two points in the same fibre lie in the same connected
component of that fibre. The neighbourhood works simultaneously for all fibres. -/
theorem IsSubmersionAt.exists_isOpen_forall_mem_connectedComponentIn {x : M}
    (hf : IsSubmersionAt I J n f x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ z ∈ U, f z = f y →
      z ∈ connectedComponentIn {a | f a = f y} y := by
  obtain ⟨W, hW, hxW, σ, hσ, hsec, hfix⟩ := hf.exists_contMDiffOn_uncurry_section
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hxW)
  obtain ⟨U, ⟨hU, hxU, hc⟩, hsub⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (inter_mem (inter_mem hA (hf.contMDiffAt.continuousAt.preimage_mem_nhds hB)) hfix)
  refine ⟨U, hU, hxU, fun y hy z hz he ↦ ?_⟩
  have hw : ∀ a ∈ U, (a, f y) ∈ W := fun a ha ↦ hAB ⟨(hsub ha).1.1, (hsub hy).1.2⟩
  have hcont : ContinuousOn (fun a ↦ σ a (f y)) U :=
    hσ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hw
  have hmem : ∀ a ∈ U, f a = f y → a ∈ (fun b ↦ σ b (f y)) '' U := by
    intro a ha ea
    exact ⟨a, ha, by rw [← ea]; exact (hsub ha).2⟩
  refine (hc.isPreconnected.image _ hcont).subset_connectedComponentIn
    (hmem y hy rfl) ?_ (hmem z hz he)
  rintro _ ⟨a, ha, rfl⟩
  exact hsec _ (hw a ha)

/-- The union of the fibre components through a continuous section of a submersion is open.
Neither properness nor local triviality of the submersion is required. -/
theorem IsSubmersion.isOpen_setOf_mem_connectedComponentIn (hf : IsSubmersion I J n f)
    {s : N → M} (hs : Continuous s) (hfs : RightInverse s f) :
    IsOpen {x | x ∈ connectedComponentIn {a | f a = f x} (s (f x))} := by
  let D := {x | x ∈ connectedComponentIn {a | f a = f x} (s (f x))}
  -- Inside a small open set, being interior to D propagates along each fibre.
  have transfer {U : Set M} (hU : IsOpen U)
      (hc : ∀ y ∈ U, ∀ z ∈ U, f z = f y → z ∈ connectedComponentIn {a | f a = f y} y)
      {y z : M} (hy : y ∈ U) (hz : z ∈ U) (he : f z = f y) (hd : D ∈ 𝓝 y) : D ∈ 𝓝 z := by
    have him : f '' (U ∩ D) ∈ 𝓝 (f z) := he.symm ▸
      hf.isOpenMap.image_mem_nhds (inter_mem (hU.mem_nhds hy) hd)
    filter_upwards [hU.mem_nhds hz, hf.contMDiff.continuous.continuousAt.preimage_mem_nhds him]
      with a ha ⟨b, ⟨hb, hbd⟩, hba⟩
    simp only [D, mem_ofPred_eq] at hbd ⊢
    rw [← hba, connectedComponentIn_eq hbd]
    exact hc b hb a ha hba.symm
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let S := connectedComponentIn {a | f a = f x} (s (f x))
  have hbase : s (f x) ∈ S := mem_connectedComponentIn (hfs _)
  have hstart : D ∈ 𝓝 (s (f x)) := by
    obtain ⟨U, hU, hu, hc⟩ :=
      (hf.isSubmersionAt (s (f x))).exists_isOpen_forall_mem_connectedComponentIn
    have h : s (f (s (f x))) ∈ U := by rwa [hfs _]
    filter_upwards [hU.mem_nhds hu, (hs.comp hf.contMDiff.continuous).continuousAt.preimage_mem_nhds
      (hU.mem_nhds h)] with a ha hsa
    simpa only [D, mem_ofPred_eq, comp_apply, hfs (f a)] using hc _ hsa a ha (hfs _).symm
  have hconst : ∀ y ∈ S, ∀ᶠ z in 𝓝[S] y, (D ∈ 𝓝 z) = (D ∈ 𝓝 y) := by
    intro y hy
    obtain ⟨U, hU, hu, hc⟩ := (hf.isSubmersionAt y).exists_isOpen_forall_mem_connectedComponentIn
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hu), self_mem_nhdsWithin] with z hz hzS
    have eq : f z = f y := (connectedComponentIn_subset _ _ hzS : f z = f x).trans
      (connectedComponentIn_subset _ _ hy : f y = f x).symm
    exact propext ⟨transfer hU hc hz hu eq.symm, transfer hU hc hu hz eq⟩
  exact (isPreconnected_connectedComponentIn.apply_eq_of_eventually_eq
    (f := fun y ↦ D ∈ 𝓝 y) hconst hbase hx).mp hstart

end Manifold
