/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.RelativeDimension
import Mathlib.Topology.LocalAtTarget
import TauCeti.Data.Set.Image

/-!
# Pure dimension and pure relative dimension

A topological space is of pure dimension `d`, in the sense of Huber's dimension theory of adic
spaces, if every nonempty open subset has topological Krull dimension `d`
(`TauCeti.AdicSpace.IsPureDim`). A map is of pure relative dimension `d` if each of its fibres,
with the subspace topology, is of pure dimension `d` (`TauCeti.AdicSpace.IsPureRelDim`). Both
notions are stated for topological spaces and maps, so that they apply to the underlying spaces of
adic spaces.

`TauCeti.AdicSpace.IsPureDim` is not `TauCeti.IsPureDimensional`, which asks that every
irreducible component have dimension `d`: in a space with one closed point and one generic point
the only irreducible component has dimension one, but the generic point is an open subset of
dimension zero.

The empty space is of pure dimension `d` for every `d`, so empty fibres satisfy the condition in
the definition of pure relative dimension.

## Main declarations

* `TauCeti.AdicSpace.IsPureDim d X`: every nonempty open subset of `X` has dimension `d`.
* `TauCeti.AdicSpace.isPureDim_iff_forall_of_isOpenEmbedding`: pure dimension is local for open
  covers.
* `TauCeti.AdicSpace.isPureDim_zero_iff`, `TauCeti.AdicSpace.isPureRelDim_zero_iff`: pure dimension
  zero is dimension at most zero, for spaces and for maps.
* `TauCeti.AdicSpace.IsPureRelDim d f`: every fibre of `f` is of pure dimension `d`.
* `TauCeti.AdicSpace.isPureRelDim_iff_forall_of_isOpenEmbedding`: pure relative dimension is local
  for open covers of the source.
* `TauCeti.AdicSpace.IsPureRelDim.relDim_eq`: a map of pure relative dimension `d` from a nonempty
  space has relative dimension `d`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30, Vieweg, 1996, §1.8.
* B. Zavyalov, *Some foundational results in adic geometry*, arXiv:2409.15516, §3,
  Definition 3.1.

The proofs of `isPureRelDim_comp_of_injective`, `isPureRelDim_zero_of_injective` and
`isPureRelDim_iff_of_subsingleton` are modelled on those of `relDim_comp_of_injective`,
`relDim_eq_zero_of_injective` and `relDim_eq_topologicalKrullDim_of_subsingleton` in
`TauCeti.AlgebraicGeometry.AdicSpace.RelativeDimension`.
-/

public section

open Set Topology

namespace TauCeti.AdicSpace

variable {X X' Y Y' ι : Type*} [TopologicalSpace X] [TopologicalSpace X'] {d e : ℕ}

/-- A topological space is of pure dimension `d` if every nonempty open subset has topological
Krull dimension `d`. -/
def IsPureDim (d : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → topologicalKrullDim U = d

/-- A space is of pure dimension `d` exactly when every nonempty open subset has dimension `d`. -/
theorem isPureDim_iff :
    IsPureDim d X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → topologicalKrullDim U = d :=
  Iff.rfl

/-- An empty space is of pure dimension `d` for every `d`. -/
@[simp]
theorem isPureDim_of_isEmpty [IsEmpty X] : IsPureDim d X :=
  fun _ _ ⟨x, _⟩ ↦ isEmptyElim x

/-- A nonempty space of pure dimension `d` has dimension `d`. -/
theorem IsPureDim.topologicalKrullDim_eq [Nonempty X] (h : IsPureDim d X) :
    topologicalKrullDim X = d :=
  (Homeomorph.Set.univ X).symm.isHomeomorph.topologicalKrullDim_eq.trans
    (h univ isOpen_univ univ_nonempty)

/-- A space of pure dimension `d`, possibly empty, has dimension at most `d`. -/
theorem IsPureDim.topologicalKrullDim_le (h : IsPureDim d X) : topologicalKrullDim X ≤ d := by
  cases isEmpty_or_nonempty X with
  | inl h' => exact (topologicalKrullDim_eq_bot_iff.2 h').le.trans bot_le
  | inr _ => exact h.topologicalKrullDim_eq.le

/-- A nonempty space has at most one pure dimension. -/
theorem IsPureDim.unique [Nonempty X] (hd : IsPureDim d X) (he : IsPureDim e X) : d = e := by
  exact_mod_cast hd.topologicalKrullDim_eq.symm.trans he.topologicalKrullDim_eq

/-- The source of an open embedding into a space of pure dimension `d` is of pure dimension `d`. -/
theorem IsPureDim.of_isOpenEmbedding {f : X' → X} (h : IsPureDim d X) (hf : IsOpenEmbedding f) :
    IsPureDim d X' := fun U hU hne ↦
  (hf.isEmbedding.homeomorphImage U).isHomeomorph.topologicalKrullDim_eq.trans
    (h (f '' U) (hf.isOpenMap U hU) (hne.image f))

/-- A homeomorphism preserves pure dimension. -/
theorem _root_.Homeomorph.isPureDim_iff (g : X ≃ₜ X') : IsPureDim d X ↔ IsPureDim d X' :=
  ⟨fun h ↦ h.of_isOpenEmbedding g.symm.isOpenEmbedding,
    fun h ↦ h.of_isOpenEmbedding g.isOpenEmbedding⟩

/-- Pure dimension is local for open covers. -/
theorem isPureDim_iff_forall_of_isOpenEmbedding {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    {f : ∀ i, Z i → X} (hf : ∀ i, IsOpenEmbedding (f i)) (hcover : ∀ x, ∃ i, x ∈ range (f i)) :
    IsPureDim d X ↔ ∀ i, IsPureDim d (Z i) := by
  refine ⟨fun h i ↦ h.of_isOpenEmbedding (hf i), fun h U hU ⟨x, hx⟩ ↦ ?_⟩
  -- The open set `U` is covered by its preimages under the open embeddings `f i`.
  rw [topologicalKrullDim_eq_iSup_preimage_of_isOpenEmbedding U f hf fun x _ ↦ hcover x]
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · exact ((h i).of_isOpenEmbedding
      (hU.preimage (hf i).continuous).isOpenEmbedding_subtypeVal).topologicalKrullDim_le
  · obtain ⟨i, z, rfl⟩ := hcover x
    exact (h i _ (hU.preimage (hf i).continuous) ⟨z, hx⟩).ge.trans
      (le_iSup (fun i ↦ topologicalKrullDim (f i ⁻¹' U)) i)

/-- A space is of pure dimension zero exactly when its dimension is at most zero. -/
theorem isPureDim_zero_iff : IsPureDim 0 X ↔ topologicalKrullDim X ≤ 0 :=
  ⟨fun h ↦ by exact_mod_cast h.topologicalKrullDim_le, fun h U _ hne ↦ by
    exact_mod_cast le_antisymm ((topologicalKrullDim_subspace_le X U).trans h)
      (topologicalKrullDim_nonneg_iff.2 hne.to_subtype)⟩

/-- A discrete space is of pure dimension zero. -/
theorem isPureDim_zero_of_discreteTopology [DiscreteTopology X] : IsPureDim 0 X :=
  isPureDim_zero_iff.2 (topologicalKrullDim_zero_of_discreteTopology X)

/-- A map from a topological space is of pure relative dimension `d` if each of its fibres, with
the subspace topology, is of pure dimension `d`. Empty fibres satisfy this for every `d`. -/
def IsPureRelDim (d : ℕ) (f : X → Y) : Prop :=
  ∀ y, IsPureDim d (f ⁻¹' {y})

/-- A map is of pure relative dimension `d` exactly when each fibre is of pure dimension `d`. -/
theorem isPureRelDim_iff {f : X → Y} : IsPureRelDim d f ↔ ∀ y, IsPureDim d (f ⁻¹' {y}) :=
  Iff.rfl

/-- A map from an empty space is of pure relative dimension `d` for every `d`. -/
@[simp]
theorem isPureRelDim_of_isEmpty [IsEmpty X] (f : X → Y) : IsPureRelDim d f :=
  fun _ ↦ isPureDim_of_isEmpty

/-- A map of pure relative dimension `d` has relative dimension at most `d`. -/
theorem IsPureRelDim.relDim_le {f : X → Y} (h : IsPureRelDim d f) : relDim f ≤ d :=
  relDim_le_iff.2 fun y ↦ (h y).topologicalKrullDim_le

/-- A map is of pure relative dimension zero exactly when its relative dimension is at most
zero. -/
theorem isPureRelDim_zero_iff {f : X → Y} : IsPureRelDim 0 f ↔ relDim f ≤ 0 := by
  simp only [isPureRelDim_iff, isPureDim_zero_iff, relDim_le_iff]

/-- A map of pure relative dimension `d` from a nonempty space has relative dimension `d`. -/
theorem IsPureRelDim.relDim_eq [Nonempty X] {f : X → Y} (h : IsPureRelDim d f) :
    relDim f = d := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (f ⁻¹' {f x}) := ⟨⟨x, rfl⟩⟩
  exact le_antisymm h.relDim_le ((h (f x)).topologicalKrullDim_eq.ge.trans
    (topologicalKrullDim_preimage_singleton_le_relDim f (f x)))

/-- Precomposing with an open embedding preserves pure relative dimension. -/
theorem IsPureRelDim.comp_isOpenEmbedding {f : X → Y} {g : X' → X} (h : IsPureRelDim d f)
    (hg : IsOpenEmbedding g) : IsPureRelDim d (f ∘ g) :=
  fun y ↦ (h y).of_isOpenEmbedding ((f ⁻¹' {y}).restrictPreimage_isOpenEmbedding hg)

/-- Precomposing with a homeomorphism does not change the pure relative dimension. -/
@[simp]
theorem isPureRelDim_comp_homeomorph (g : X' ≃ₜ X) (f : X → Y) :
    IsPureRelDim d (f ∘ g) ↔ IsPureRelDim d f :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_isOpenEmbedding g.symm.isOpenEmbedding,
    fun h ↦ h.comp_isOpenEmbedding g.isOpenEmbedding⟩

/-- Pure relative dimension is local for open covers of the source. -/
theorem isPureRelDim_iff_forall_of_isOpenEmbedding {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]
    {g : ∀ i, Z i → X} (hg : ∀ i, IsOpenEmbedding (g i)) (hcover : ∀ x, ∃ i, x ∈ range (g i))
    {f : X → Y} : IsPureRelDim d f ↔ ∀ i, IsPureRelDim d (f ∘ g i) := by
  refine ⟨fun h i ↦ h.comp_isOpenEmbedding (hg i), fun h y ↦ ?_⟩
  refine (isPureDim_iff_forall_of_isOpenEmbedding
    (fun i ↦ (f ⁻¹' {y}).restrictPreimage_isOpenEmbedding (hg i)) fun x ↦ ?_).2 fun i ↦ h i y
  simpa only [range_restrictPreimage, mem_preimage] using hcover x

/-- Postcomposing with an injective map does not change the pure relative dimension. -/
@[simp]
theorem isPureRelDim_comp_of_injective {g : Y → Y'} (hg : Function.Injective g) (f : X → Y) :
    IsPureRelDim d (g ∘ f) ↔ IsPureRelDim d f := by
  refine ⟨fun h y ↦ ?_, fun h y' ↦ ?_⟩
  · rw [← hg.preimage_singleton y, ← preimage_comp]
    exact h (g y)
  · by_cases hy' : y' ∈ range g
    · obtain ⟨y, rfl⟩ := hy'
      rw [preimage_comp, hg.preimage_singleton]
      exact h y
    · rw [preimage_comp, preimage_singleton_eq_empty.2 hy', preimage_empty]
      exact isPureDim_of_isEmpty

/-- An injective map is of pure relative dimension zero. -/
theorem isPureRelDim_zero_of_injective {f : X → Y} (hf : Function.Injective f) :
    IsPureRelDim 0 f := fun y ↦ by
  have : Subsingleton (f ⁻¹' {y}) := (subsingleton_singleton.preimage hf).coe_sort
  exact isPureDim_zero_of_discreteTopology

/-- A map to a type with at most one point is of pure relative dimension `d` exactly when its
source is of pure dimension `d`. -/
@[simp]
theorem isPureRelDim_iff_of_subsingleton [Subsingleton Y] (f : X → Y) :
    IsPureRelDim d f ↔ IsPureDim d X := by
  cases isEmpty_or_nonempty X with
  | inl _ => exact iff_of_true (isPureRelDim_of_isEmpty f) isPureDim_of_isEmpty
  | inr h =>
    obtain ⟨x⟩ := h
    let := uniqueOfSubsingleton (f x)
    rw [isPureRelDim_iff, Unique.forall_iff, (singleton_nonempty (default : Y)).eq_univ,
      preimage_univ]
    exact (Homeomorph.Set.univ X).isPureDim_iff

end TauCeti.AdicSpace
