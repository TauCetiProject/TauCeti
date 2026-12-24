/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Measurable dependent sums

The σ-algebra on a dependent sum is the final σ-algebra of the summand inclusions.
Sets and functions are measurable precisely when their restrictions to each summand are.
These characterizations allow measurable tuples of varying lengths to be treated together.
The summand inclusions are measurable embeddings (`TauCeti.measurableEmbedding_sigmaMk`), and
functions on the product with a countable dependent sum are jointly measurable precisely when their
restrictions to each summand are (`TauCeti.measurable_prod_sigma_iff`).
-/

public section

namespace TauCeti

variable {ι β : Type*} {X : ι → Type*}

/-- A set in a dependent sum is measurable exactly when its intersection with each summand is
measurable, expressed by preimages of the inclusions. -/
theorem measurableSet_sigma_iff [∀ i, MeasurableSpace (X i)] {s : Set (Σ i, X i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  simp only [MeasurableSpace.measurableSet_iInf,
    MeasurableSpace.map_def]

/-- A dependent sum of discrete measurable spaces is discrete. -/
instance _root_.Sigma.instDiscreteMeasurableSpace [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)] : DiscreteMeasurableSpace (Σ i, X i) :=
  ⟨fun _ ↦ measurableSet_sigma_iff.mpr fun _ ↦ .of_discrete⟩

/-- The inclusion of a summand into a dependent sum is measurable. -/
@[fun_prop]
theorem measurable_sigmaMk [∀ i, MeasurableSpace (X i)] (i : ι) :
    Measurable (Sigma.mk i : X i → Σ i, X i) :=
  fun _ hs => measurableSet_sigma_iff.mp hs i

/-- A function out of a dependent sum is measurable exactly when its restrictions to the
summands are measurable. -/
theorem measurable_sigma_iff [∀ i, MeasurableSpace (X i)] [MeasurableSpace β]
    {f : (Σ i, X i) → β} : Measurable f ↔ ∀ i, Measurable (fun x => f ⟨i, x⟩) :=
  ⟨fun hf i => hf.comp (measurable_sigmaMk i),
    fun hf _ hs => measurableSet_sigma_iff.mpr fun i => hf i hs⟩

/-- The inclusion of a summand into a dependent sum is a measurable embedding. -/
theorem measurableEmbedding_sigmaMk [∀ i, MeasurableSpace (X i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' s hs := measurableSet_sigma_iff.2 fun j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rwa [sigma_mk_preimage_image_eq_self]
    · rw [sigma_mk_preimage_image' hij]
      exact .empty

/-- A function on the product of a measurable space with a countable dependent sum is jointly
measurable exactly when its restriction to the product with each summand is. -/
theorem measurable_prod_sigma_iff [Countable ι] [∀ i, MeasurableSpace (X i)] {α : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : α × (Σ i, X i) → β} :
    Measurable f ↔ ∀ i, Measurable fun p : α × X i ↦ f (p.1, ⟨i, p.2⟩) := by
  have he (i : ι) : MeasurableEmbedding (Prod.map id (Sigma.mk i) : α × X i → α × Σ i, X i) :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)
  refine ⟨fun hf i ↦ hf.comp (he i).measurable, fun hf s hs ↦ ?_⟩
  have hunion : f ⁻¹' s =
      ⋃ i, Prod.map id (Sigma.mk i) '' ((fun p : α × X i ↦ f (p.1, ⟨i, p.2⟩)) ⁻¹' s) := by
    ext ⟨a, i, x⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply, id]
    refine ⟨fun h ↦ ⟨i, a, x, h, rfl⟩, ?_⟩
    rintro ⟨j, b, y, h, heq⟩
    rwa [← heq]
  rw [hunion]
  exact .iUnion fun i ↦ (he i).measurableSet_image.2 (hf i hs)

end TauCeti
