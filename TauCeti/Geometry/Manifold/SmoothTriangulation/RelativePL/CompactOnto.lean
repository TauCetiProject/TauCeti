/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Topology.ConnectedComponents
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Surjectivity on compact boundaryless manifolds
-/

section

public section

open Function Set Topology

/-- An open self-embedding of a compact locally connected Hausdorff space is surjective. -/
theorem surjective_of_isOpenEmbedding_self {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [LocallyConnectedSpace M] {f : M → M}
    (hf : IsOpenEmbedding f) : Surjective f := by
  have himage (x : M) : f '' connectedComponent x = connectedComponent (f x) := by
    have hclosed := hf.continuous.isClosedMap (connectedComponent x) isClosed_connectedComponent
    have hopen := hf.isOpenMap (connectedComponent x) isOpen_connectedComponent
    exact IsPreconnected.eq_connectedComponent_of_isClopen
      (isPreconnected_connectedComponent.image f hf.continuous.continuousOn)
      ⟨hclosed, hopen⟩ (mem_image_of_mem f mem_connectedComponent)
  have : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have hcompInj : Injective hf.continuous.connectedComponentsMap := by
    intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    simp only [Continuous.connectedComponentsMap_mk, ConnectedComponents.coe_eq_coe] at hab ⊢
    exact hf.injective.image_injective (by rw [himage, himage, hab])
  have hcompSurj := Finite.surjective_of_injective hcompInj
  intro z
  obtain ⟨q, hq⟩ := hcompSurj (ConnectedComponents.mk z)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  simp only [Continuous.connectedComponentsMap_mk, ConnectedComponents.coe_eq_coe] at hq
  have hz : z ∈ f '' connectedComponent x := by
    rw [himage, hq]
    exact mem_connectedComponent
  obtain ⟨y, -, hy⟩ := hz
  exact ⟨y, hy⟩

end

end

section

public section

noncomputable section

open Function Set

namespace TauCeti

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X] [CompactSpace X]

/-- A continuous injection from a compact space already homeomorphic to a boundaryless manifold
onto that manifold is surjective, even if the manifold is disconnected. -/
theorem surjective_of_continuous_injective_of_homeomorph (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (e : X ≃ₜ M) {f : X → M}
    (hf : Continuous f) (hi : Injective f) : Surjective f := by
  have : CompactSpace M := e.compactSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  have hfin : Module.finrank ℝ E = Module.finrank ℝ E := rfl
  have hop := (hf.comp e.symm.continuous).isOpenEmbedding_of_injective
    (hi.comp e.symm.injective) hfin
  intro y
  obtain ⟨x, hx⟩ := surjective_of_isOpenEmbedding_self hop y
  exact ⟨e.symm x, hx⟩

/-- Upgrade an injective continuous perturbation to a homeomorphism with the given forward map. -/
def homeomorphOfContinuousInjectiveOfHomeomorph (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (e : X ≃ₜ M) (f : X → M)
    (hf : Continuous f) (hi : Injective f) : X ≃ₜ M :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hi, surjective_of_continuous_injective_of_homeomorph E e hf hi⟩) hf

theorem homeomorphOfContinuousInjectiveOfHomeomorph_apply (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    (e : X ≃ₜ M) (f : X → M)
    (hf : Continuous f) (hi : Injective f) (x : X) :
    homeomorphOfContinuousInjectiveOfHomeomorph E e f hf hi x = f x := by
  rfl

end TauCeti

end

end

end
