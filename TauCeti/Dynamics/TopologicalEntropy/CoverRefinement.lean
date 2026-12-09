/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.TopologicalEntropy.DynamicalEntourage

/-!
# Refining dynamical covers

A dynamical cover of an initial block can be refined by sets of bounded dynamical diameter
for the remaining block. Choosing one representative from each nonempty refinement set
bounds the covering number of the concatenated orbit segment.
-/

public section

open Function Set

namespace Dynamics

open scoped SetRel

variable {X : Type*} {T : X → X} {U V : SetRel X X}

/-- The finite dynamical entourages of a closed relation are closed for a continuous map. -/
theorem _root_.IsClosed.dynEntourage [TopologicalSpace X] (hV : IsClosed V)
    (hT : Continuous T) (n : ℕ) : IsClosed (dynEntourage T V n) := by
  rw [dynEntourage_eq_inter_Ico]
  exact isClosed_iInter fun k ↦ hV.preimage ((hT.prodMap hT).iterate k)

/-- Assemble a dynamical cover by taking a representative in each nonempty member of a family
of sets of bounded dynamical diameter. -/
theorem coverMincard_le_card_of_pairwise_mem {F : Set X} {n : ℕ}
    {s : Finset (Set X)} (hs : ∀ x ∈ F, ∃ A ∈ s, x ∈ A)
    (hdiam : ∀ A ∈ s, ∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ dynEntourage T U n) :
    coverMincard T F U n ≤ s.card := by
  classical
  let t := s.filter Set.Nonempty
  let c : t → X := fun A ↦ ((Finset.mem_filter.1 A.property).2).some
  refine (IsDynCoverOf.coverMincard_le_card (s := t.attach.image c) ?_).trans ?_
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := hs x hx
    let i : t := ⟨A, Finset.mem_filter.2 ⟨hA, x, hxA⟩⟩
    exact ⟨c i, Finset.mem_image_of_mem c (Finset.mem_attach t i),
      hdiam A hA x hxA _ ((Finset.mem_filter.1 i.property).2).some_mem⟩
  · exact_mod_cast Finset.card_image_le.trans (Finset.card_attach.le.trans
      (Finset.card_filter_le s _))

/-- Refine a cover of the first block by a family of sets covering the images at the start of
the second block. The resulting sets have controlled dynamical diameter for the whole window. -/
theorem IsDynCoverOf.exists_refinement_add [U.IsSymm] {F : Set X} {m n : ℕ}
    {s : Finset X} {t : Finset (Set X)} (hs : IsDynCoverOf T F U m s)
    (ht : ∀ y ∈ F, ∃ B ∈ t, T^[m] y ∈ B)
    (hdiam : ∀ B ∈ t, ∀ y ∈ B, ∀ z ∈ B, (y, z) ∈ dynEntourage T (U ○ U) n) :
    ∃ r : Finset (Set X), (∀ y ∈ F, ∃ C ∈ r, y ∈ C) ∧
      (∀ C ∈ r, ∀ y ∈ C, ∀ z ∈ C, (y, z) ∈ dynEntourage T (U ○ U) (m + n)) ∧
      r.card ≤ s.card * t.card := by
  classical
  let C : X × Set X → Set X := fun p ↦ (dynEntourage T U m).ball p.1 ∩ T^[m] ⁻¹' p.2
  refine ⟨(s ×ˢ t).image C, ?_, ?_, Finset.card_image_le.trans_eq (Finset.card_product s t)⟩
  · intro y hy
    obtain ⟨w, hw, hyw⟩ := hs hy
    obtain ⟨B, hB, hyB⟩ := ht y hy
    exact ⟨C (w, B), Finset.mem_image_of_mem C (Finset.mem_product.2 ⟨hw, hB⟩), hyw, hyB⟩
  · intro D hD y hy z hz
    obtain ⟨⟨w, B⟩, hwB, rfl⟩ := Finset.mem_image.1 hD
    have hfirst := dynEntourage_comp_subset T U U m
      (SetRel.prodMk_mem_comp hy.1 ((dynEntourage T U m).symm hz.1))
    exact dynEntourage_add_of_mem hfirst (hdiam B (Finset.mem_product.1 hwB).2 _ hy.2 _ hz.2)

end Dynamics
