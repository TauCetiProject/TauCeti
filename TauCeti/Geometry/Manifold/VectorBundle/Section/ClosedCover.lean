/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

/-!
# Gluing bundle sections over a closed binary cover

Sections over open neighbourhoods of two closed sets covering the base can be glued
when they agree on one common open neighbourhood of the overlap. The construction
uses the native restriction bundles along the two open inclusions.
-/

public section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ContMDiffSection

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω} {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, Nonempty (V x)]

/-- If two closed sets cover the base, sections over their open neighbourhoods glue uniquely
when they agree on a common open neighbourhood of the overlap. The glued section retains
both closed-set restrictions and the common values on the given overlap neighbourhood. -/
theorem existsUnique_of_closed_cover {L R : Set M} {U V' W : Opens M}
    (hL : IsClosed L) (hR : IsClosed R) (hCover : L ∪ R = univ)
    (hLR : L ∩ R ⊆ W) (hU : L ⊆ U) (hV : R ⊆ V') (hWU : W ≤ U) (hWV : W ≤ V')
    (s₁ : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯)
    (s₂ : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(V', M)) *ᵖ V⟯)
    (hEq : ∀ x (hx : x ∈ W), s₁ ⟨x, hWU hx⟩ = s₂ ⟨x, hWV hx⟩) :
    ∃! s : Cₛ^n⟮I; F, V⟯,
      (∀ x (hx : x ∈ L), s x = s₁ ⟨x, hU hx⟩) ∧
      (∀ x (hx : x ∈ R), s x = s₂ ⟨x, hV hx⟩) ∧
      ∀ x (hx : x ∈ W), s x = s₁ ⟨x, hWU hx⟩ := by
  classical
  have hc (x : M) : x ∈ L ∨ x ∈ R := (mem_union x L R).1 (hCover.symm ▸ mem_univ x)
  have hoL := hR.isOpen_union_of_union_eq_univ W.isOpen hCover hLR
  have hoR := hL.isOpen_union_of_union_eq_univ W.isOpen
    ((union_comm R L).trans hCover) (fun _ hx ↦ hLR ⟨hx.2, hx.1⟩)
  have hLU : L ∪ (W : Set M) ⊆ U := union_subset hU hWU
  have hRV : R ∪ (W : Set M) ⊆ V' := union_subset hV hWV
  have hvalues (x : M) : ∃ v : V x,
      (∀ hx : x ∈ L, v = s₁ ⟨x, hU hx⟩) ∧ (∀ hx : x ∈ R, v = s₂ ⟨x, hV hx⟩) := by
    rcases hc x with hl | hr
    · exact ⟨s₁ ⟨x, hU hl⟩, fun _ ↦ rfl, fun hr ↦ hEq x (hLR ⟨hl, hr⟩)⟩
    · exact ⟨s₂ ⟨x, hV hr⟩, fun hl ↦ (hEq x (hLR ⟨hl, hr⟩)).symm, fun _ ↦ rfl⟩
  choose g hg₁ hg₂ using hvalues
  have hgL (x) (hx : x ∈ L ∪ (W : Set M)) : g x = s₁ ⟨x, hLU hx⟩ := by
    rcases hx with hl | hw
    · exact hg₁ x hl
    · exact (hc x).elim (hg₁ x) (fun hr ↦ (hg₂ x hr).trans (hEq x hw).symm)
  have hgR (x) (hx : x ∈ R ∪ (W : Set M)) : g x = s₂ ⟨x, hRV hx⟩ := by
    rcases hx with hr | hw
    · exact hg₂ x hr
    · exact (hc x).elim (fun hl ↦ (hg₁ x hl).trans (hEq x hw)) (hg₂ x)
  have hg : ContMDiff I (I.prod 𝓘(𝕜, F)) n (T% g) := fun x ↦
    (hc x).elim (fun hx ↦ s₁.contMDiffAt_of_eqOn_open hoL hLU hgL (Or.inl hx))
      (fun hx ↦ s₂.contMDiffAt_of_eqOn_open hoR hRV hgR (Or.inl hx))
  refine ⟨⟨g, hg⟩, ⟨hg₁, hg₂, fun x hx ↦ hgL x (Or.inr hx)⟩, ?_⟩
  rintro t ⟨htL, htR, -⟩
  ext x
  exact (hc x).elim (fun hx ↦ (htL x hx).trans (hg₁ x hx).symm)
    (fun hx ↦ (htR x hx).trans (hg₂ x hx).symm)

end ContMDiffSection
