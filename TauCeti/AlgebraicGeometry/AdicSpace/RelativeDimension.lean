/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KrullDimension.Basic

/-!
# Topological relative dimension

The relative dimension of a map `f : X → Y` from a topological space to a type is the supremum,
over the points `y` of `Y`, of the topological Krull dimensions of the fibres `f ⁻¹' {y}` with
their subspace topologies (`TauCeti.AdicSpace.relDim`). It takes values in `WithBot ℕ∞`: a map
with empty source has relative dimension `⊥`, and an unbounded family of fibre dimensions gives
`⊤`. No topology on `Y` and no continuity of `f` is needed, so the invariant applies to the
underlying maps of morphisms of adic spaces, of locally spectral spaces and of diamonds alike. For
a spectral map of locally spectral spaces it is Scholze's topological fibre dimension
`dim.top f` (ECD, Definition 21.1 (ii)), and for a morphism of adic spaces Huber's relative
dimension (Huber, §1.8).

Empty fibres do not contribute, since their dimension is `⊥`. Consequently the relative dimension
is unchanged by precomposition with a homeomorphism and by postcomposition with an injective map,
and hence along any commuting square whose source map is a homeomorphism and whose target map is
injective (`TauCeti.AdicSpace.relDim_eq_of_comp_eq`). An injective map from a nonempty space has
relative dimension zero, in particular the identity of a nonempty space; the identity of the empty
space has relative dimension `⊥`. A map to a one-point type has the relative dimension of its
source.

## Main declarations

* `TauCeti.AdicSpace.relDim f`: the supremum of the Krull dimensions of the fibres of `f`.
* `TauCeti.AdicSpace.relDim_le_iff`: `relDim f ≤ n` exactly when every fibre has dimension at most
  `n`.
* `TauCeti.AdicSpace.relDim_eq_bot_iff`: the relative dimension is `⊥` exactly for a map with empty
  source.
* `TauCeti.AdicSpace.relDim_comp_homeomorph`, `TauCeti.AdicSpace.relDim_comp_of_injective` and
  `TauCeti.AdicSpace.relDim_eq_of_comp_eq`: invariance under homeomorphisms of the source,
  injective maps of the target, and commuting squares of such maps.
* `TauCeti.AdicSpace.relDim_of_injective` and `TauCeti.AdicSpace.relDim_id`: injective maps from
  nonempty spaces, in particular identities, have relative dimension zero.
* `TauCeti.AdicSpace.relDim_of_subsingleton`: a map to a type with at most one point has the
  relative dimension of its source.
* `TauCeti.AdicSpace.fiberHomeomorph` and `TauCeti.AdicSpace.topologicalKrullDim_fiber_eq`: the
  fibre `f ⁻¹' {y}` is homeomorphic to the subtype `{x // f x = y}`, empty fibres included, so the
  two have the same dimension.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30, Vieweg, 1996, §1.8.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 21.1.
-/

public section

open Topology

namespace TauCeti.AdicSpace

variable {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- The relative dimension of a map `f : X → Y` from a topological space: the supremum over
`y : Y` of the topological Krull dimension of the fibre `f ⁻¹' {y}` with its subspace topology.
A map with empty source has relative dimension `⊥`. -/
noncomputable def relDim (f : X → Y) : WithBot ℕ∞ :=
  ⨆ y, topologicalKrullDim (f ⁻¹' {y})

/-- Unfolding `TauCeti.AdicSpace.relDim`. -/
theorem relDim_def (f : X → Y) : relDim f = ⨆ y, topologicalKrullDim (f ⁻¹' {y}) :=
  (rfl)

/-- Each fibre has dimension at most the relative dimension. -/
theorem topologicalKrullDim_preimage_singleton_le_relDim (f : X → Y) (y : Y) :
    topologicalKrullDim (f ⁻¹' {y}) ≤ relDim f :=
  le_iSup (fun y ↦ topologicalKrullDim (f ⁻¹' {y})) y

/-- The relative dimension is at most `n` exactly when every fibre has dimension at most `n`. -/
theorem relDim_le_iff {f : X → Y} {n : WithBot ℕ∞} :
    relDim f ≤ n ↔ ∀ y, topologicalKrullDim (f ⁻¹' {y}) ≤ n :=
  iSup_le_iff

/-- The relative dimension of a map is at most the dimension of its source. -/
theorem relDim_le_topologicalKrullDim (f : X → Y) : relDim f ≤ topologicalKrullDim X :=
  relDim_le_iff.2 fun y ↦ topologicalKrullDim_subspace_le X (f ⁻¹' {y})

/-- The relative dimension of a map is `⊥` exactly when its source is empty. -/
theorem relDim_eq_bot_iff {f : X → Y} : relDim f = ⊥ ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h ↦ ?_⟩
  · have hx : topologicalKrullDim (f ⁻¹' {f x}) = ⊥ :=
      eq_bot_iff.2 (h ▸ topologicalKrullDim_preimage_singleton_le_relDim f (f x))
    exact (topologicalKrullDim_eq_bot_iff.1 hx).false ⟨x, rfl⟩
  · exact eq_bot_iff.2 (relDim_le_iff.2 fun y ↦
      (topologicalKrullDim_eq_bot_iff.2 inferInstance).le)

/-- A map with empty source has relative dimension `⊥`. This includes the identity of the empty
space. -/
@[simp]
theorem relDim_of_isEmpty [IsEmpty X] (f : X → Y) : relDim f = ⊥ :=
  relDim_eq_bot_iff.2 ‹_›

/-- The fibre `f ⁻¹' {y}` with its subspace topology is homeomorphic to the subtype
`{x // f x = y}`. -/
def fiberHomeomorph (f : X → Y) (y : Y) : (f ⁻¹' {y}) ≃ₜ {x // f x = y} :=
  (Homeomorph.refl X).subtype fun _ ↦ Set.mem_singleton_iff

@[simp]
theorem fiberHomeomorph_apply_coe (f : X → Y) (y : Y) (x : f ⁻¹' {y}) :
    (fiberHomeomorph f y x : X) = x :=
  (rfl)

@[simp]
theorem fiberHomeomorph_symm_apply_coe (f : X → Y) (y : Y) (x : {x // f x = y}) :
    ((fiberHomeomorph f y).symm x : X) = x :=
  (rfl)

/-- The subtype `{x // f x = y}` has the Krull dimension of the fibre `f ⁻¹' {y}`. -/
theorem topologicalKrullDim_fiber_eq (f : X → Y) (y : Y) :
    topologicalKrullDim {x // f x = y} = topologicalKrullDim (f ⁻¹' {y}) :=
  ((fiberHomeomorph f y).isHomeomorph.topologicalKrullDim_eq).symm

/-- The relative dimension is the supremum of the dimensions of the subtypes `{x // f x = y}`. -/
theorem relDim_eq_iSup_fiber (f : X → Y) :
    relDim f = ⨆ y, topologicalKrullDim {x // f x = y} := by
  simp only [topologicalKrullDim_fiber_eq, relDim_def]

/-- Precomposing with a homeomorphism does not change the relative dimension. -/
@[simp]
theorem relDim_comp_homeomorph (e : X' ≃ₜ X) (f : X → Y) : relDim (f ∘ e) = relDim f := by
  refine iSup_congr fun y ↦ ?_
  -- The homeomorphism `e` restricts to a homeomorphism between the fibres over `y`.
  rw [Set.preimage_comp, e.isEmbedding.topologicalKrullDim_preimage, e.range_coe,
    Set.inter_univ]

/-- Postcomposing with an injective map does not change the relative dimension: the fibres over
points of the range are the old fibres, and the other fibres are empty. -/
theorem relDim_comp_of_injective {g : Y → Y'} (hg : Function.Injective g) (f : X → Y) :
    relDim (g ∘ f) = relDim f := by
  refine le_antisymm (relDim_le_iff.2 fun y' ↦ ?_) (relDim_le_iff.2 fun y ↦ ?_)
  · by_cases hy' : y' ∈ Set.range g
    · obtain ⟨y, rfl⟩ := hy'
      rw [Set.preimage_comp, ← Set.image_singleton, hg.preimage_image]
      exact topologicalKrullDim_preimage_singleton_le_relDim f y
    · have : IsEmpty ((g ∘ f) ⁻¹' {y'}) :=
        ⟨fun x ↦ hy' ⟨f x.val, x.property⟩⟩
      exact (topologicalKrullDim_eq_bot_iff.2 this).le.trans bot_le
  · rw [← hg.preimage_image {y}, Set.image_singleton, ← Set.preimage_comp]
    exact topologicalKrullDim_preimage_singleton_le_relDim (g ∘ f) (g y)

/-- The relative dimension is invariant along a commuting square `f' ∘ e = g ∘ f` whose source map
`e` is a homeomorphism and whose target map `g` is injective, for instance a bijection. -/
theorem relDim_eq_of_comp_eq {f : X → Y} {f' : X' → Y'} (e : X ≃ₜ X') {g : Y → Y'}
    (hg : Function.Injective g) (h : f' ∘ e = g ∘ f) : relDim f' = relDim f := by
  rw [← relDim_comp_homeomorph e f', h, relDim_comp_of_injective hg]

/-- An injective map from a nonempty space has relative dimension zero: its fibres have at most
one point. -/
theorem relDim_of_injective [Nonempty X] {f : X → Y} (hf : Function.Injective f) :
    relDim f = 0 := by
  refine le_antisymm (relDim_le_iff.2 fun y ↦ ?_) ?_
  · have : Subsingleton (f ⁻¹' {y}) :=
      ⟨fun a b ↦ Subtype.ext (hf (a.property.trans b.property.symm))⟩
    exact topologicalKrullDim_zero_of_discreteTopology _
  · obtain ⟨x⟩ := ‹Nonempty X›
    have : Nonempty (f ⁻¹' {f x}) := ⟨⟨x, rfl⟩⟩
    exact (topologicalKrullDim_nonneg_iff.2 this).trans
      (topologicalKrullDim_preimage_singleton_le_relDim f (f x))

/-- The identity of a nonempty space has relative dimension zero. -/
@[simp]
theorem relDim_id [Nonempty X] : relDim (id : X → X) = 0 :=
  relDim_of_injective Function.injective_id

/-- A map to a type with at most one point has the relative dimension of its source, its only
possibly nonempty fibre being the whole space. -/
theorem relDim_of_subsingleton [Subsingleton Y] (f : X → Y) :
    relDim f = topologicalKrullDim X := by
  refine le_antisymm (relDim_le_topologicalKrullDim f) ?_
  cases isEmpty_or_nonempty X with
  | inl _ => simp [topologicalKrullDim_eq_bot_iff.2 ‹_›]
  | inr h =>
    obtain ⟨x⟩ := h
    have hfib : f ⁻¹' {f x} = Set.univ :=
      Set.eq_univ_of_forall fun x' ↦ Subsingleton.elim (f x') (f x)
    calc topologicalKrullDim X = topologicalKrullDim (Set.univ : Set X) :=
          (Homeomorph.Set.univ X).symm.isHomeomorph.topologicalKrullDim_eq
      _ = topologicalKrullDim (f ⁻¹' {f x}) := by rw [hfib]
      _ ≤ relDim f := topologicalKrullDim_preimage_singleton_le_relDim f (f x)

end TauCeti.AdicSpace
