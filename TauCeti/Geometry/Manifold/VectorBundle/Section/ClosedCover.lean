/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Gluing bundle sections over binary covers

Sections over two open sets glue uniquely along open subsets covering the base when they agree
on the overlap (`ContMDiffSection.existsUnique_of_open_cover`). In particular, sections over open
neighbourhoods of two closed sets covering the base can be glued when they agree on one common
open neighbourhood of the overlap (`ContMDiffSection.existsUnique_of_closed_cover`). Both
statements use the native restriction bundles along the open inclusions.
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

/-- Sections over two open sets `U` and `V'` glue uniquely along open sets `O₁ ⊆ U` and `O₂ ⊆ V'`
covering the base when they agree on `O₁ ∩ O₂`. Taking `O₁ = U` and `O₂ = V'` gives gluing over a
binary open cover. -/
theorem existsUnique_of_open_cover {O₁ O₂ : Set M} {U V' : Opens M}
    (ho₁ : IsOpen O₁) (ho₂ : IsOpen O₂) (hCover : O₁ ∪ O₂ = univ) (h₁ : O₁ ⊆ U) (h₂ : O₂ ⊆ V')
    (s₁ : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯)
    (s₂ : Cₛ^n⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(V', M)) *ᵖ V⟯)
    (hEq : ∀ x (hx₁ : x ∈ O₁) (hx₂ : x ∈ O₂), s₁ ⟨x, h₁ hx₁⟩ = s₂ ⟨x, h₂ hx₂⟩) :
    ∃! s : Cₛ^n⟮I; F, V⟯,
      (∀ x (hx : x ∈ O₁), s x = s₁ ⟨x, h₁ hx⟩) ∧ ∀ x (hx : x ∈ O₂), s x = s₂ ⟨x, h₂ hx⟩ := by
  classical
  have hc (x : M) : x ∈ O₁ ∨ x ∈ O₂ := (mem_union x O₁ O₂).1 (hCover.symm ▸ mem_univ x)
  let g : ∀ x, V x := fun x ↦ if hx : x ∈ O₁ then s₁ ⟨x, h₁ hx⟩ else
    s₂ ⟨x, h₂ ((hc x).resolve_left hx)⟩
  have hg₁ (x) (hx : x ∈ O₁) : g x = s₁ ⟨x, h₁ hx⟩ := dite_eq_left hx
  have hg₂ (x) (hx : x ∈ O₂) : g x = s₂ ⟨x, h₂ hx⟩ := by
    by_cases hx₁ : x ∈ O₁
    · exact (hg₁ x hx₁).trans (hEq x hx₁ hx)
    · exact dite_eq_right hx₁
  have hg : ContMDiff I (I.prod 𝓘(𝕜, F)) n (T% g) := fun x ↦
    (hc x).elim (s₁.contMDiffAt_of_eqOn_open ho₁ h₁ hg₁) (s₂.contMDiffAt_of_eqOn_open ho₂ h₂ hg₂)
  refine ⟨⟨g, hg⟩, ⟨hg₁, hg₂⟩, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  ext x
  exact (hc x).elim (fun hx ↦ (ht₁ x hx).trans (hg₁ x hx).symm)
    (fun hx ↦ (ht₂ x hx).trans (hg₂ x hx).symm)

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
  -- Away from the other closed piece, each piece is covered by its own complement-side set.
  have hRc : Rᶜ ⊆ L := compl_subset_iff_union.2 ((union_comm R L).trans hCover)
  have hLc : Lᶜ ⊆ R := compl_subset_iff_union.2 hCover
  have h₁ : Rᶜ ∪ (W : Set M) ⊆ U := union_subset (hRc.trans hU) hWU
  have h₂ : Lᶜ ∪ (W : Set M) ⊆ V' := union_subset (hLc.trans hV) hWV
  have hL₁ (x : M) (hx : x ∈ L) : x ∈ Rᶜ ∪ (W : Set M) := by
    by_cases hr : x ∈ R
    · exact Or.inr (hLR ⟨hx, hr⟩)
    · exact Or.inl hr
  have hR₂ (x : M) (hx : x ∈ R) : x ∈ Lᶜ ∪ (W : Set M) := by
    by_cases hl : x ∈ L
    · exact Or.inr (hLR ⟨hl, hx⟩)
    · exact Or.inl hl
  have hcov : (Rᶜ ∪ (W : Set M)) ∪ (Lᶜ ∪ W) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hr : x ∈ R
    · exact Or.inr (hR₂ x hr)
    · exact Or.inl (Or.inl hr)
  have hagree (x : M) (hx₁ : x ∈ Rᶜ ∪ (W : Set M)) (hx₂ : x ∈ Lᶜ ∪ (W : Set M)) :
      s₁ ⟨x, h₁ hx₁⟩ = s₂ ⟨x, h₂ hx₂⟩ := by
    by_cases hw : x ∈ W
    · exact hEq x hw
    · have hr : x ∉ R := hx₁.resolve_right hw
      have hl : x ∉ L := hx₂.resolve_right hw
      exact ((mem_union x L R).1 (hCover.symm ▸ mem_univ x)).elim (absurd · hl) (absurd · hr)
  obtain ⟨s, ⟨hs₁, hs₂⟩, hUnique⟩ := existsUnique_of_open_cover
    (hR.isOpen_compl.union W.isOpen) (hL.isOpen_compl.union W.isOpen) hcov h₁ h₂ s₁ s₂ hagree
  refine ⟨s, ⟨fun x hx ↦ hs₁ x (hL₁ x hx), fun x hx ↦ hs₂ x (hR₂ x hx),
    fun x hx ↦ hs₁ x (Or.inr hx)⟩, ?_⟩
  rintro t ⟨htL, htR, htW⟩
  refine hUnique t ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hx with hr | hw
    · exact htL x (hRc hr)
    · exact htW x hw
  · rcases hx with hl | hw
    · exact htR x (hLc hl)
    · exact (htW x hw).trans (hEq x hw)

end ContMDiffSection
