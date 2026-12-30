/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Basic
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Connected components of a manifold boundary

The connected components of a half-space manifold's boundary can be viewed either as open
subspaces of the boundary or as closed subspaces of the ambient manifold. The latter presentation
makes their attaching maps the literal subtype inclusions. For a compact manifold these
components form a finite disjoint union of closed manifolds of dimension one less. Restricting
a collar of the whole boundary gives disjoint collars of the individual components.
-/

public noncomputable section

open Set Topology
open scoped Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (M) in
/-- A compact half-space manifold has finitely many boundary components. -/
theorem finite_boundaryComponents [CompactSpace M] :
    Finite (ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) := by
  let : CompactSpace ((𝓡∂ (n + 1)).boundary M) :=
    isCompact_iff_compactSpace.mp ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).isCompact
  let := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M)
  infer_instance

/-- Inclusion of the ambient carrier of a boundary component into the whole boundary is an
open embedding. -/
theorem isOpenEmbedding_boundaryComponent (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    IsOpenEmbedding (Set.inclusion C.carrierIn_subset :
      C.carrierIn → (𝓡∂ (n + 1)).boundary M) := by
  let := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M)
  apply IsOpenEmbedding.inclusion
  have heq : (Subtype.val ⁻¹' C.carrierIn : Set ((𝓡∂ (n + 1)).boundary M)) = C.opens := by
    ext x
    simp [ConnectedComponents.mem_carrierIn_iff]
  rw [heq]
  exact C.opens.isOpen

/-- Each component is closed in the ambient manifold. -/
theorem isClosed_boundaryComponent (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    IsClosed C.carrierIn := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [ConnectedComponents.carrierIn_mk]
  exact ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).connectedComponentIn

/-- The ambient carrier of a boundary component inherits a boundaryless atlas from the boundary. -/
instance boundaryComponentChartedSpace (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) C.carrierIn := by
  let e := (isOpenEmbedding_boundaryComponent C).isEmbedding.toHomeomorph
  let U : TopologicalSpace.Opens ((𝓡∂ (n + 1)).boundary M) :=
    ⟨_, (isOpenEmbedding_boundaryComponent C).isOpen_range⟩
  let f : C.carrierIn ≃ₜ U := e
  exact f.symm.chartedSpace

/-- The components of the boundary of a compact Hausdorff second-countable manifold are closed,
connected manifolds. In ambient dimension three they are closed surfaces. -/
theorem isClosedConnectedManifold_boundaryComponent [CompactSpace M] [T2Space M]
    [SecondCountableTopology M] (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    IsClosedConnectedManifold n C.carrierIn := by
  let := isCompact_iff_compactSpace.mp (isClosed_boundaryComponent C).isCompact
  let := isConnected_iff_connectedSpace.mp C.isConnected_carrierIn
  exact isClosedConnectedManifold n C.carrierIn

/-- The boundary is the disjoint union of the ambient carriers of its connected components. -/
def boundaryComponentsHomeomorph (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    (Σ C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M), C.carrierIn) ≃ₜ
      (𝓡∂ (n + 1)).boundary M := by
  let := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n))
    ((𝓡∂ (n + 1)).boundary M)
  let e (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
      (ConnectedComponents.mk ⁻¹' {C} : Set ((𝓡∂ (n + 1)).boundary M)) ≃ₜ C.carrierIn :=
    (Homeomorph.setCongr (by ext x; simp [ConnectedComponents.mem_carrierIn_iff])).trans
      (Homeomorph.Set.preimageVal C.carrierIn_subset)
  exact (Homeomorph.sigmaCongrRight fun C ↦ (e C).symm).trans
    connectedComponentsSigmaHomeomorph

/-- The boundary homeomorphism restricts to the inclusion on each summand. -/
@[simp]
theorem boundaryComponentsHomeomorph_apply
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) (x : C.carrierIn) :
    boundaryComponentsHomeomorph M ⟨C, x⟩ = Set.inclusion C.carrierIn_subset x := by
  simp only [boundaryComponentsHomeomorph, Homeomorph.trans_apply,
    Homeomorph.sigmaCongrRight_apply, connectedComponentsSigmaHomeomorph_apply,
    Homeomorph.symm_trans_apply, Homeomorph.Set.preimageVal_symm_apply,
    Homeomorph.setCongr_symm_apply]

/-- The inverse places a boundary point in the summand indexed by its connected component. -/
@[simp]
theorem boundaryComponentsHomeomorph_symm_apply (x : (𝓡∂ (n + 1)).boundary M) :
    (boundaryComponentsHomeomorph M).symm x =
      ⟨ConnectedComponents.mk x,
        ⟨x, ConnectedComponents.mem_carrierIn_iff.mpr ⟨x.property, rfl⟩⟩⟩ :=
  (boundaryComponentsHomeomorph M).injective (by simp)

/-- Restricting a collar of the full boundary to one component gives a collar of its ambient
inclusion. -/
theorem IsCollar.boundaryComponent {c : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1 → M}
    (hc : IsCollar (Subtype.val : ((𝓡∂ (n + 1)).boundary M) → M) c)
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    IsCollar (Subtype.val : C.carrierIn → M)
      (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id) :=
  hc.comp_isOpenEmbedding (isOpenEmbedding_boundaryComponent C)

/-- The restricted collar meets the entire boundary exactly in its chosen component. -/
theorem IsCollar.range_boundaryComponent_inter_boundary
    {c : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1 → M}
    (hc : IsCollar (Subtype.val : ((𝓡∂ (n + 1)).boundary M) → M) c)
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    range (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id) ∩ (𝓡∂ (n + 1)).boundary M =
      C.carrierIn := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨x, t⟩, rfl⟩, ht⟩
    have ht₀ : (t : ℝ) = 0 := hc.apply_mem_range_iff
      (p := (Set.inclusion C.carrierIn_subset x, t)) |>.mp ⟨⟨_, ht⟩, rfl⟩
    have heq : t = ⟨0, by norm_num⟩ := Subtype.ext ht₀
    subst t
    simpa only [Function.comp_apply, Prod.map_apply, id_eq, hc.apply_zero] using x.property
  · intro x hx
    refine ⟨?_, C.carrierIn_subset hx⟩
    exact ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩), hc.apply_zero _⟩

/-- Restricting one boundary collar to distinct components gives disjoint collar neighborhoods. -/
theorem IsCollar.disjoint_range_boundaryComponent
    {c : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1 → M}
    (hc : IsCollar (Subtype.val : ((𝓡∂ (n + 1)).boundary M) → M) c)
    {C D : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)} (hCD : C ≠ D) :
    Disjoint (range (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id))
      (range (c ∘ Prod.map (Set.inclusion D.carrierIn_subset) id)) := by
  rw [disjoint_left]
  rintro _ ⟨⟨x, t⟩, rfl⟩ ⟨⟨y, s⟩, heq⟩
  have hyx : y.val = x.val :=
    congrArg (fun p ↦ p.1.val) (hc.isOpenEmbedding.injective heq)
  exact hCD (ConnectedComponents.eq_of_mem_carrierIn x.property (hyx ▸ y.property))

/-- The inclusion into the ambient manifold of any boundary component of a compact Hausdorff
half-space manifold is collared. -/
theorem isCollared_boundaryComponent [CompactSpace M] [T2Space M]
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    IsCollared (Subtype.val : C.carrierIn → M) := by
  obtain ⟨_, hc⟩ := isCollared_iff.mp
    (isCollared_subtypeVal_boundary_of_compactSpace (n := n) (M := M))
  exact (hc.boundaryComponent C).isCollared

end TauCeti
