/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ClosedCover
import TauCeti.Topology.Constructions.DoubleAlong.Separation

/-!
# Gluing native sections across a Schottky seam

Given `C^n` sections over open neighbourhoods of the two sheets, a common section germ
along the seam suffices to glue the two original-sheet restrictions. This applies directly
to native pullbacks of a given bundle on the double, such as a determinant line, without
choosing bundle trivializations on either sheet.
-/

public section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.SchottkyDouble

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]

local notation "A" => (borderedInterior M : Set M)ᶜ
local notation "D" => SchottkyDouble M
local notation "ID" => 𝓘(ℝ, ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : SchottkyDouble M → Type*} [∀ z, Nonempty (E z)] [∀ z, TopologicalSpace (E z)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] {n : ℕ∞ω}

/-- Native sections over open neighbourhoods of both original sheets glue uniquely if they
agree on one common open neighbourhood of the seam. The global section retains all original
sheet values and agrees with the common section on the chosen seam neighbourhood. -/
theorem existsUnique_section_of_seam_germ
    {U V W : Opens D}
    (hU : range (DoubleAlong.inl A) ⊆ U) (hV : range (DoubleAlong.inr A) ⊆ V)
    (hW : DoubleAlong.inl A '' A ⊆ W) (hWU : W ≤ U) (hWV : W ≤ V)
    (s₁ : Cₛ^n⟮ID; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, D)) *ᵖ E⟯)
    (s₂ : Cₛ^n⟮ID; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, D)) *ᵖ E⟯)
    (hEq : ∀ z (hz : z ∈ W), s₁ ⟨z, hWU hz⟩ = s₂ ⟨z, hWV hz⟩) :
    ∃! s : Cₛ^n⟮ID; F, E⟯,
      (∀ x, s (DoubleAlong.inl A x) = s₁ ⟨_, hU (mem_range_self x)⟩) ∧
      (∀ x, s (DoubleAlong.inr A x) = s₂ ⟨_, hV (mem_range_self x)⟩) ∧
      ∀ z (hz : z ∈ W), s z = s₁ ⟨z, hWU hz⟩ := by
  classical
  let L := range (DoubleAlong.inl A)
  let R := range (DoubleAlong.inr A)
  have hc : L ∪ R = univ := by
    refine eq_univ_of_univ_subset fun z _ ↦ ?_
    induction z using DoubleAlong.induction_on with
    | hl x => exact Or.inl (mem_range_self x)
    | hr x => exact Or.inr (mem_range_self x)
  have hi : L ∩ R ⊆ W := by
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    exact hW ⟨x, ((DoubleAlong.inl_eq_inr_iff A).1 hy.symm).2, rfl⟩
  have hA : IsClosed A := (borderedInterior M).isOpen.isClosed_compl
  obtain ⟨s, ⟨hsL, hsR, hsW⟩, hUnique⟩ := ContMDiffSection.existsUnique_of_closed_cover
    (DoubleAlong.isClosedEmbedding_inl A hA).isClosed_range
    (DoubleAlong.isClosedEmbedding_inr A hA).isClosed_range
    hc hi hU hV hWU hWV s₁ s₂ hEq
  refine ⟨s, ⟨fun x ↦ hsL _ (mem_range_self x), fun x ↦ hsR _ (mem_range_self x), hsW⟩, ?_⟩
  rintro t ⟨htL, htR, htW⟩
  apply hUnique t
  refine ⟨?_, ?_, htW⟩
  · rintro _ ⟨x, rfl⟩
    exact htL x
  · rintro _ ⟨x, rfl⟩
    exact htR x

end TauCeti.SchottkyDouble
