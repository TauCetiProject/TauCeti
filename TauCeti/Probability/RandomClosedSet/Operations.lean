/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.NonemptyCompacts

import TauCeti.MeasureTheory.Constructions.BorelSpace.Fell.NonemptyCompacts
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
  point of a fixed countable dense set in `U` lies outside `F`;
* the closure of the image `f '' F` under a continuous map, from a locally compact, second-countable
  space to a second-countable one: the image hits an open set `U` exactly when `F` hits the open
  preimage of `U`;
* the closure of the image of pairs `image2 f F G` under a jointly continuous map, between spaces of
  the same kinds, in particular the closure of `F + G`: the image hits `U` exactly when `F` and `G`
  hit basic open sets `V` and `W` with `image2 f V W ⊆ U`;
* the closure of `F + K` for a fixed set `K`: `F + K` hits `U` exactly when `F` hits the open set
  `⋃_{k ∈ K} (U - k)`.

The Hausdorff property, which the sources assume, is not used. Since `frontier F` is closed, the
boundary map composes the intersection with the closure of the complement, without the local
connectedness that the semicontinuity route of the sources needs.

## Main results

* `TauCeti.measurable_fell_sup`, `TauCeti.measurable_fell_preimage`: the union and the preimage
  under a continuous map are measurable.
* `TauCeti.measurable_fell_inf`, `TauCeti.measurable_fell_closure_compl`,
  `TauCeti.measurable_fell_frontier`: the intersection, the closure of the complement and the
  boundary are measurable in a locally compact, second-countable space.
* `TauCeti.measurable_fell_nonemptyCompacts_frontier`: taking the frontier is also measurable
  for nonempty compact sets in a locally compact, second-countable Hausdorff space.
* `TauCeti.measurable_fell_closure_image`, `TauCeti.measurable_fell_closure_image2`: the closures
  of the image under a continuous map and of the image of pairs under a jointly continuous map are
  measurable.
* `TauCeti.measurable_fell_closure_add`, `TauCeti.measurable_fell_closure_add_const`: the closures
  of the sum of two closed sets and of the sum with a fixed set are measurable.
* `TauCeti.measurable_operations`: union, intersection, boundary, closure of the complement and
  the image under a homeomorphism are measurable operations on closed sets.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 2.1.1,
  p. 20, and Theorems 12.2.3, 12.2.6, 12.2.7 and 13.1.1, pp. 566–576.
-/

public section

open MeasureTheory Set Topology TopologicalSpace Function

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti

variable {E : Type*} [TopologicalSpace E]

/-- **Unions.** The union of two closed sets is a measurable function of the pair. -/
theorem measurable_fell_sup : Measurable fun p : Closeds E × Closeds E ↦ p.1 ⊔ p.2 := by
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  simp only [Closeds.coe_sup, disjoint_union_left, ofPred_and]
  exact (measurable_fst (measurableSet_fell_setOf_disjoint hC)).inter
    (measurable_snd (measurableSet_fell_setOf_disjoint hC))

/-- **Preimages.** For a continuous map `f`, the preimage `f ⁻¹' F` is a measurable function of
the closed set `F`. -/
theorem measurable_fell_preimage {E' : Type*} [TopologicalSpace E'] {f : E → E'}
    (hf : Continuous f) : Measurable fun F : Closeds E' ↦ F.preimage hf := by
  refine measurable_fell_iff.2 fun C hC ↦ ?_
  simp only [Closeds.coe_preimage, ← disjoint_image_right]
  exact measurableSet_fell_setOf_disjoint (hC.image hf)

/-- **Intersections.** In a locally compact, second-countable space, the intersection of two
closed sets is a measurable function of the pair. -/
theorem measurable_fell_inf [LocallyCompactSpace E] [SecondCountableTopology E] :
    Measurable fun p : Closeds E × Closeds E ↦ p.1 ⊓ p.2 := by
  -- For a countable family `𝒦` of compact sets interpolating between every compact set and every
  -- open set containing it, `F ∩ G` misses a compact set `C` exactly when `C ⊆ A ∪ B` for some
  -- `A, B ∈ 𝒦` with `A` missing `F` and `B` missing `G`.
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
the complement of a closed set is a measurable function of the set. -/
theorem measurable_fell_closure_compl [LocallyCompactSpace E] [SecondCountableTopology E] :
    Measurable fun F : Closeds E ↦ Closeds.closure (F : Set E)ᶜ := by
  -- `cl Fᶜ` hits an open set `U` exactly when some point of a countable dense set `D` lies in `U`
  -- and outside `F`.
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
a measurable function of the set. -/
theorem measurable_fell_frontier [LocallyCompactSpace E] [SecondCountableTopology E] :
    Measurable fun F : Closeds E ↦ (⟨frontier (F : Set E), isClosed_frontier⟩ : Closeds E) := by
  have h : (fun F : Closeds E ↦ (⟨frontier (F : Set E), isClosed_frontier⟩ : Closeds E)) =
      (fun p : Closeds E × Closeds E ↦ p.1 ⊓ p.2) ∘ fun F ↦ (F, Closeds.closure (F : Set E)ᶜ) := by
    funext F
    refine SetLike.coe_injective ?_
    simp [frontier_eq_closure_inter_closure, F.isClosed.closure_eq]
  rw [h]
  exact measurable_fell_inf.comp (measurable_id.prodMk measurable_fell_closure_compl)

section NonemptyCompacts

attribute [local instance] compactsMeasurableSpace

variable [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Taking the frontier of a nonempty compact set is measurable from the Vietoris Borel
σ-algebra to the Fell σ-algebra. -/
theorem measurable_fell_nonemptyCompacts_frontier :
    Measurable fun K : NonemptyCompacts E ↦
      (⟨frontier (K : Set E), isClosed_frontier⟩ : Closeds E) :=
  measurable_fell_frontier.comp measurable_fell_toCloseds

/-- The nonempty compact sets whose frontiers meet a given open set form a measurable set. -/
theorem _root_.IsOpen.measurableSet_nonemptyCompacts_frontier_inter_nonempty {U : Set E}
    (hU : IsOpen U) :
    MeasurableSet {K : NonemptyCompacts E | (frontier (K : Set E) ∩ U).Nonempty} :=
  measurable_fell_nonemptyCompacts_frontier (measurableSet_fell_setOf_inter_nonempty hU)

end NonemptyCompacts

section Image

variable {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁] [LocallyCompactSpace E₁]
  [SecondCountableTopology E₁] [TopologicalSpace E₂] [SecondCountableTopology E₂]
  [TopologicalSpace E₃] [SecondCountableTopology E₃]

/-- **The closure of a continuous image** is a measurable operation on closed sets: the image of
`F` hits an open set `U` exactly when `F` hits the open preimage of `U`. -/
theorem measurable_fell_closure_image {f : E₁ → E₂} (hf : Continuous f) :
    Measurable fun F : Closeds E₁ ↦ Closeds.closure (f '' (F : Set E₁)) := by
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  simp only [Closeds.coe_closure, closure_inter_open_nonempty_iff hU, image_inter_nonempty_iff]
  exact measurableSet_fell_setOf_inter_nonempty (hU.preimage hf)

/-- **The closure of a continuous image of pairs** is a measurable operation on pairs of closed
sets: `image2 f F G` hits an open set `U` exactly when `F` and `G` hit basic open sets `V` and `W`
with `image2 f V W ⊆ U`. -/
theorem measurable_fell_closure_image2 [LocallyCompactSpace E₂] {f : E₁ → E₂ → E₃}
    (hf : Continuous (uncurry f)) :
    Measurable fun p : Closeds E₁ × Closeds E₂ ↦
      Closeds.closure (image2 f (p.1 : Set E₁) (p.2 : Set E₂)) := by
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  obtain ⟨B₁, hB₁c, -, hB₁⟩ := exists_countable_basis E₁
  obtain ⟨B₂, hB₂c, -, hB₂⟩ := exists_countable_basis E₂
  have : {p : Closeds E₁ × Closeds E₂ |
      ((Closeds.closure (image2 f (p.1 : Set E₁) (p.2 : Set E₂)) : Set E₃) ∩ U).Nonempty} =
      ⋃ V ∈ B₁, ⋃ W ∈ B₂, ⋃ (_ : image2 f V W ⊆ U),
        {F : Closeds E₁ | ((F : Set E₁) ∩ V).Nonempty} ×ˢ
          {G : Closeds E₂ | ((G : Set E₂) ∩ W).Nonempty} := by
    ext ⟨F, G⟩
    simp only [mem_ofPred_eq, Closeds.coe_closure, closure_inter_open_nonempty_iff hU,
      mem_iUnion, mem_prod, exists_prop]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hxy⟩
      obtain ⟨V', W', hV', hW', hxV', hyW', hVW⟩ :=
        isOpen_prod_iff.1 (hU.preimage hf) x y hxy
      obtain ⟨V, hV, hxV, hVV'⟩ := hB₁.isOpen_iff.1 hV' x hxV'
      obtain ⟨W, hW, hyW, hWW'⟩ := hB₂.isOpen_iff.1 hW' y hyW'
      refine ⟨V, hV, W, hW, ?_, ⟨x, hx, hxV⟩, ⟨y, hy, hyW⟩⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hVW (mk_mem_prod (hVV' ha) (hWW' hb))
    · rintro ⟨V, -, W, -, hVW, ⟨x, hx, hxV⟩, ⟨y, hy, hyW⟩⟩
      exact ⟨f x y, mem_image2_of_mem hx hy, hVW (mem_image2_of_mem hxV hyW)⟩
  rw [this]
  exact .biUnion hB₁c fun V hV ↦ .biUnion hB₂c fun W hW ↦ .iUnion fun _ ↦
    (measurableSet_fell_setOf_inter_nonempty (hB₁.isOpen hV)).prod
      (measurableSet_fell_setOf_inter_nonempty (hB₂.isOpen hW))

end Image

section Add

open scoped Pointwise

variable [LocallyCompactSpace E] [SecondCountableTopology E]

/-- **The closure of a sum of closed sets** is a measurable operation on pairs of closed sets. -/
theorem measurable_fell_closure_add [Add E] [ContinuousAdd E] :
    Measurable fun p : Closeds E × Closeds E ↦
      Closeds.closure ((p.1 : Set E) + (p.2 : Set E)) := by
  simpa only [image2_add] using measurable_fell_closure_image2 (f := fun x y : E ↦ x + y)
    continuous_add

/-- **The closure of a Minkowski sum with a fixed set** is a measurable operation on closed sets:
for a fixed set `K`, `F + K` hits an open set `U` exactly when `F` hits the open set
`⋃_{k ∈ K} (U - k)`. -/
theorem measurable_fell_closure_add_const [Add E] [SeparatelyContinuousAdd E] (K : Set E) :
    Measurable fun F : Closeds E ↦ Closeds.closure ((F : Set E) + K) := by
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  have : {F : Closeds E | ((Closeds.closure ((F : Set E) + K) : Set E) ∩ U).Nonempty} =
      {F : Closeds E | ((F : Set E) ∩ ⋃ k ∈ K, (· + k) ⁻¹' U).Nonempty} := by
    ext F
    simp only [mem_ofPred_eq, Closeds.coe_closure, closure_inter_open_nonempty_iff hU]
    constructor
    · rintro ⟨_, ⟨x, hx, k, hk, rfl⟩, h⟩
      exact ⟨x, hx, mem_biUnion hk h⟩
    · rintro ⟨x, hx, hV⟩
      obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 hV
      exact ⟨x + k, add_mem_add hx hk, h⟩
  rw [this]
  exact measurableSet_fell_setOf_inter_nonempty
    (isOpen_biUnion fun k _ ↦ hU.preimage (by fun_prop))

end Add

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
