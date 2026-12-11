/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell

import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Measurable operations on random closed sets

For the Fell σ-algebra `TauCeti.fellMeasurableSpace` on the closed subsets of a topological space,
used here as a local instance, the usual set operations are measurable maps of closed sets, so
they turn random closed sets into random closed sets:

* the union `F ∪ G` and the preimage `f ⁻¹' F` under a continuous map `f`, in every topological
  space: a union misses a compact set `C` when both sets miss `C`, and `f ⁻¹' F` misses `C` when
  `F` misses the compact set `f '' C`;
* the intersection `F ∩ G`, the closure of the complement `cl Fᶜ` and the boundary
  `∂F = F ∩ cl Fᶜ`, in a locally compact, second-countable space. The intersection misses a
  compact set `C` exactly when `C` is covered by two compact sets from a fixed countable family,
  the first missing `F` and the second missing `G`; `cl Fᶜ` hits an open set `U` exactly when some
  point of a fixed countable dense set in `U` lies outside `F`.

The Hausdorff property, which the sources assume, is not used. Since `frontier F` is closed, the
boundary map composes the intersection with the closure of the complement, without the local
connectedness that the semicontinuity route of the sources needs.

## Main results

* `TauCeti.measurable_fell_iff_inter_nonempty`: in a locally compact, second-countable space, a
  map into the closed sets is measurable exactly when hitting each open set is a measurable event.
* `TauCeti.measurable_fell_sup`, `TauCeti.measurable_fell_preimage`: the union and the preimage
  under a continuous map are measurable.
* `TauCeti.measurable_fell_inf`, `TauCeti.measurable_fell_closure_compl`,
  `TauCeti.measurable_fell_frontier`: the intersection, the closure of the complement and the
  boundary are measurable in a locally compact, second-countable space.
* `TauCeti.measurable_operations`: union, intersection, boundary, closure of the complement and
  the image under a homeomorphism are measurable operations on closed sets.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 2.1.1,
  p. 20, and Theorems 12.2.3, 12.2.6, 12.2.7 and 13.1.1, pp. 566–576.
-/

public section

open MeasureTheory Set Topology TopologicalSpace

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti

variable {E : Type*} [TopologicalSpace E]

/-- **Random closed sets through hitting events.** In a locally compact, second-countable space,
a map `Z` into the closed sets is measurable for the Fell σ-algebra exactly when, for every open
set `U`, the event that `Z` hits `U` is measurable. -/
theorem measurable_fell_iff_inter_nonempty [LocallyCompactSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → Closeds E} :
    Measurable Z ↔ ∀ U, IsOpen U → MeasurableSet {ω | ((Z ω : Set E) ∩ U).Nonempty} := by
  refine ⟨fun hZ U hU ↦ hZ (measurableSet_fell_setOf_inter_nonempty hU), fun h ↦ ?_⟩
  rw [(fellMeasurableSpace_eq (X := E)).2]
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, rfl⟩
  exact h U hU

/-- **Unions.** The union of two closed sets is a measurable function of the pair: it misses a
compact set exactly when both sets miss it. -/
theorem measurable_fell_sup : Measurable fun p : Closeds E × Closeds E ↦ p.1 ⊔ p.2 := by
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  simp only [Closeds.coe_sup, disjoint_union_left, ofPred_and]
  exact (measurable_fst (measurableSet_fell_setOf_disjoint hC)).inter
    (measurable_snd (measurableSet_fell_setOf_disjoint hC))

/-- **Preimages.** For a continuous map `f`, the preimage `f ⁻¹' F` is a measurable function of
the closed set `F`: it misses a compact set `C` exactly when `F` misses the compact set
`f '' C`. -/
theorem measurable_fell_preimage {E' : Type*} [TopologicalSpace E'] {f : E → E'}
    (hf : Continuous f) : Measurable fun F : Closeds E' ↦ F.preimage hf := by
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  have h (F : Closeds E') : Disjoint ((F.preimage hf : Closeds E) : Set E) C ↔
      Disjoint (F : Set E') (f '' C) := by
    rw [Closeds.coe_preimage, disjoint_comm, ← subset_compl_iff_disjoint_right, ← preimage_compl,
      ← image_subset_iff, subset_compl_iff_disjoint_right, disjoint_comm]
  simp only [h]
  exact measurableSet_fell_setOf_disjoint (hC.image hf)

/-- **Intersections.** In a locally compact, second-countable space, the intersection of two
closed sets is a measurable function of the pair. For a fixed countable family `𝒦` of compact
sets interpolating between every compact set and every open set containing it, `F ∩ G` misses a
compact set `C` exactly when `C ⊆ A ∪ B` for some `A, B ∈ 𝒦` with `A` missing `F` and `B`
missing `G`. -/
theorem measurable_fell_inf [LocallyCompactSpace E] [SecondCountableTopology E] :
    Measurable fun p : Closeds E × Closeds E ↦ p.1 ⊓ p.2 := by
  obtain ⟨𝒦, h𝒦c, h𝒦, hbetween⟩ := exists_countable_compact_between E
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  have : {p : Closeds E × Closeds E | Disjoint ((p.1 ⊓ p.2 : Closeds E) : Set E) C} =
      ⋃ A ∈ 𝒦, ⋃ B ∈ {B ∈ 𝒦 | C ⊆ A ∪ B},
        {F : Closeds E | Disjoint (F : Set E) A} ×ˢ {G : Closeds E | Disjoint (G : Set E) B} := by
    ext ⟨F, G⟩
    simp only [Closeds.coe_inf, mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop]
    refine ⟨fun h ↦ ?_, fun ⟨A, _, B, ⟨_, hCAB⟩, hFA, hGB⟩ ↦ disjoint_left.2 ?_⟩
    · -- The compact set `C ∩ G` lies in the open set `Fᶜ`, with a compact neighbourhood `L`.
      have hCG : C ∩ G ⊆ (F : Set E)ᶜ := fun x hx hxF ↦ disjoint_left.1 h ⟨hxF, hx.2⟩ hx.1
      obtain ⟨L, hL, hCL, hLF⟩ := exists_compact_between (hC.inter_right G.isClosed)
        F.isClosed.isOpen_compl hCG
      obtain ⟨A, hA, hLA, hAF⟩ := hbetween L _ hL F.isClosed.isOpen_compl hLF
      -- The rest of `C` is a compact set in the open set `Gᶜ`.
      have hCB : C \ interior L ⊆ (G : Set E)ᶜ := fun x hx hxG ↦ hx.2 (hCL ⟨hx.1, hxG⟩)
      obtain ⟨B, hB, hCB', hBG⟩ := hbetween _ _ (hC.diff isOpen_interior)
        G.isClosed.isOpen_compl hCB
      refine ⟨A, hA, B, ⟨hB, fun x hx ↦ ?_⟩, disjoint_compl_right.mono_right hAF,
        disjoint_compl_right.mono_right hBG⟩
      by_cases hxL : x ∈ interior L
      · exact .inl (hLA (interior_subset hxL))
      · exact .inr (hCB' ⟨hx, hxL⟩)
    · rintro x ⟨hxF, hxG⟩ hxC
      rcases hCAB hxC with hxA | hxB
      exacts [disjoint_left.1 hFA hxF hxA, disjoint_left.1 hGB hxG hxB]
  rw [this]
  exact .biUnion h𝒦c fun A hA ↦ .biUnion (h𝒦c.mono fun _ hB ↦ hB.1) fun B hB ↦
    (measurableSet_fell_setOf_disjoint (h𝒦 A hA)).prod
      (measurableSet_fell_setOf_disjoint (h𝒦 B hB.1))

/-- **Closure of the complement.** In a locally compact, second-countable space, the closure of
the complement of a closed set is a measurable function of the set: `cl Fᶜ` hits an open set `U`
exactly when some point of a fixed countable dense set lies in `U` and outside `F`. -/
theorem measurable_fell_closure_compl [LocallyCompactSpace E] [SecondCountableTopology E] :
    Measurable fun F : Closeds E ↦ Closeds.closure (F : Set E)ᶜ := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense E
  refine measurable_fell_iff_inter_nonempty.2 fun U hU ↦ ?_
  have : {F : Closeds E | ((Closeds.closure (F : Set E)ᶜ : Set E) ∩ U).Nonempty} =
      ⋃ x ∈ D ∩ U, {F : Closeds E | Disjoint (F : Set E) {x}} := by
    ext F
    simp only [Closeds.coe_closure, mem_ofPred_eq, closure_inter_open_nonempty_iff hU, mem_iUnion,
      disjoint_singleton_right, exists_prop, mem_inter_iff]
    refine ⟨fun h ↦ ?_, fun ⟨x, ⟨_, hxU⟩, hxF⟩ ↦ ⟨x, hxF, hxU⟩⟩
    obtain ⟨x, ⟨hxF, hxU⟩, hxD⟩ := hD.inter_open_nonempty _ (F.isClosed.isOpen_compl.inter hU) h
    exact ⟨x, ⟨hxD, hxU⟩, hxF⟩
  rw [this]
  exact .biUnion (hDc.mono inter_subset_left) fun _ _ ↦
    measurableSet_fell_setOf_disjoint isCompact_singleton

/-- **Boundaries.** In a locally compact, second-countable space, the boundary of a closed set is
a measurable function of the set, as the intersection `F ∩ cl Fᶜ`. -/
theorem measurable_fell_frontier [LocallyCompactSpace E] [SecondCountableTopology E] :
    Measurable fun F : Closeds E ↦ (⟨frontier (F : Set E), isClosed_frontier⟩ : Closeds E) := by
  have h : (fun F : Closeds E ↦ (⟨frontier (F : Set E), isClosed_frontier⟩ : Closeds E)) =
      (fun p : Closeds E × Closeds E ↦ p.1 ⊓ p.2) ∘ fun F ↦ (F, Closeds.closure (F : Set E)ᶜ) := by
    funext F
    refine SetLike.coe_injective ?_
    simp [frontier_eq_closure_inter_closure, F.isClosed.closure_eq]
  rw [h]
  exact measurable_fell_inf.comp (measurable_id.prodMk measurable_fell_closure_compl)

/-- **Operations on random closed sets.** In a locally compact, second-countable space, union,
intersection, boundary, closure of the complement and the image `h '' F = h.symm ⁻¹' F` under a
homeomorphism `h` are measurable operations on closed sets. -/
theorem measurable_operations [LocallyCompactSpace E] [SecondCountableTopology E] :
    Measurable (fun p : Closeds E × Closeds E ↦ p.1 ⊔ p.2) ∧
      Measurable (fun p : Closeds E × Closeds E ↦ p.1 ⊓ p.2) ∧
      Measurable (fun F : Closeds E ↦ (⟨frontier (F : Set E), isClosed_frontier⟩ : Closeds E)) ∧
      Measurable (fun F : Closeds E ↦ Closeds.closure ((F : Set E)ᶜ)) ∧
      ∀ h : E ≃ₜ E, Measurable (fun F : Closeds E ↦ F.preimage h.symm.continuous) :=
  ⟨measurable_fell_sup, measurable_fell_inf, measurable_fell_frontier,
    measurable_fell_closure_compl, fun h ↦ measurable_fell_preimage h.symm.continuous⟩

end TauCeti
