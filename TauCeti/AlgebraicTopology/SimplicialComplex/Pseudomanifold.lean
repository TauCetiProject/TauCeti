/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# The ridge condition of a pseudomanifold

In a triangulated closed `d`-manifold every ridge, that is, every face of dimension `d - 1`, lies in
exactly two faces of dimension `d`. `PreAbstractSimplicialComplex.IsPseudomanifoldOfDim` is this
condition alone. A pseudomanifold in the usual sense is in addition pure and strongly connected,
and those conditions are stated separately where they are needed.

Dimension `0` is included. The only ridge is then the empty set, which is not a face in Mathlib's
convention, and the condition says that the complex has exactly two vertices
(`isPseudomanifoldOfDim_zero_iff`).

The faces that contain a given finite set and have one more vertex are counted by the vertices that
can be added to it (`ncard_cofaces_eq_ncard_setOf_insert_mem`), that is, by the vertices of its link
(`ncard_cofaces_eq_ncard_setOf_singleton_mem_link`).
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The faces of a precomplex that contain a finite set `ρ` and have one more vertex are as many as
the elements outside `ρ` that form a face together with `ρ`. -/
theorem ncard_cofaces_eq_ncard_setOf_insert_mem [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (ρ : Finset ι) :
    {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = ρ.card + 1}.ncard = {w | w ∉ ρ ∧ insert w ρ ∈ K}.ncard := by
  have himage : {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = ρ.card + 1} =
      (fun w => insert w ρ) '' {w | w ∉ ρ ∧ insert w ρ ∈ K} := by
    ext τ
    constructor
    · rintro ⟨hτ, hsub, hcard⟩
      obtain ⟨w, hw, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, hcard.symm⟩
      exact ⟨w, ⟨hw, hτ⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hK⟩, rfl⟩
      exact ⟨hK, subset_insert _ _, card_insert_of_notMem hw⟩
  rw [himage, Set.InjOn.ncard_image]
  exact fun w hw _ _ h => (insert_inj hw.1).mp h

/-- The faces of a precomplex that contain a finite set `σ` and have one more vertex are as many as
the vertices of the link of `σ`. -/
theorem ncard_cofaces_eq_ncard_setOf_singleton_mem_link [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = σ.card + 1}.ncard =
      {w | ({w} : Finset ι) ∈ link K σ}.ncard := by
  rw [ncard_cofaces_eq_ncard_setOf_insert_mem]
  congr 1
  ext w
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_link_nonempty, disjoint_singleton_left,
    ← insert_eq, and_iff_right (singleton_nonempty w)]

/-- The **ridge condition** of a `d`-dimensional pseudomanifold: every face with `d` vertices, or
the empty set if `d = 0`, lies in exactly two faces with `d + 1` vertices. Purity and strong
connectivity are not part of the condition. -/
def IsPseudomanifoldOfDim (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∀ ⦃ρ : Finset ι⦄, ρ = ∅ ∨ ρ ∈ K → ρ.card = d →
    {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.ncard = 2

/-- The ridge condition unfolds to the count of the faces with `d + 1` vertices that contain a given
face with `d` vertices, or the empty set if `d = 0`. -/
theorem isPseudomanifoldOfDim_iff :
    IsPseudomanifoldOfDim K d ↔ ∀ ⦃ρ : Finset ι⦄, ρ = ∅ ∨ ρ ∈ K → ρ.card = d →
      {τ | τ ∈ K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.ncard = 2 :=
  Iff.rfl

/-- In dimension `0` the ridge condition says that there are exactly two vertices. -/
theorem isPseudomanifoldOfDim_zero_iff :
    IsPseudomanifoldOfDim K 0 ↔ {v | ({v} : Finset ι) ∈ K}.ncard = 2 := by
  have h : {τ | τ ∈ K ∧ ∅ ⊆ τ ∧ τ.card = 0 + 1} =
      (fun v => ({v} : Finset ι)) '' {v | ({v} : Finset ι) ∈ K} := by
    ext τ
    simp only [empty_subset, true_and, zero_add, card_eq_one, Set.mem_ofPred_eq, Set.mem_image]
    grind
  rw [← Set.ncard_image_of_injective _ (singleton_injective (α := ι)), ← h]
  refine ⟨fun hK => hK (.inl rfl) rfl, fun hK ρ _ hρ => ?_⟩
  rwa [card_eq_zero.mp hρ]

end PreAbstractSimplicialComplex
