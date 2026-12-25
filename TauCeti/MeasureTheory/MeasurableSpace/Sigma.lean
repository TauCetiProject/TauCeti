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

Each summand inclusion is a measurable embedding (`TauCeti.measurableEmbedding_sigmaMk`).

The index of a point is a measurable function of it for every σ-algebra on the index type
(`TauCeti.measurable_sigmaFst`). A point `⟨i, a⟩` can also be read as an instruction to overwrite
the coordinate `i` of a family by `a`, and this operation is jointly measurable in the family and
the point (`TauCeti.measurable_update_sigma`).

For countably many summands, measurability on the product of a measurable space with a dependent sum
is tested on the products with the summands (`TauCeti.measurable_prod_sigma_iff`).
-/

public section

open Function Set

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

/-- The projection of a dependent sum onto its index is measurable, for every σ-algebra on the
index type. -/
@[fun_prop]
theorem measurable_sigmaFst [MeasurableSpace ι] [∀ i, MeasurableSpace (X i)] :
    Measurable (Sigma.fst : (Σ i, X i) → ι) :=
  measurable_sigma_iff.2 fun _ ↦ measurable_const

/-- Every condition on the index alone is a measurable condition on the points of a dependent
sum. -/
theorem measurableSet_preimage_sigmaFst [∀ i, MeasurableSpace (X i)] {s : Set ι} :
    MeasurableSet (Sigma.fst ⁻¹' s : Set (Σ i, X i)) :=
  let _ : MeasurableSpace ι := ⊤
  measurable_sigmaFst MeasurableSpace.measurableSet_top

/-- The inclusion of a summand into a dependent sum maps measurable sets to measurable sets. -/
theorem _root_.MeasurableSet.sigmaMk_image [∀ i, MeasurableSpace (X i)] {i : ι} {s : Set (X i)}
    (hs : MeasurableSet s) : MeasurableSet (Sigma.mk i '' s) := by
  refine measurableSet_sigma_iff.2 fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · rwa [preimage_image_eq _ sigma_mk_injective]
  · rw [preimage_image_sigmaMk_of_ne hj]
    exact .empty

/-- The inclusion of a summand into a dependent sum is a measurable embedding. -/
theorem measurableEmbedding_sigmaMk [∀ i, MeasurableSpace (X i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Σ i, X i) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' _ hs := hs.sigmaMk_image

/-- **Overwriting a coordinate named by the data.** The map that overwrites the coordinate `i` of
a family `x` by `a` is jointly measurable in `x` and the point `⟨i, a⟩` of the dependent sum. For
a fixed coordinate `i` this is Mathlib's `measurable_update'`. -/
@[fun_prop]
theorem measurable_update_sigma [DecidableEq ι] [∀ i, MeasurableSpace (X i)] :
    Measurable fun p : (∀ i, X i) × (Σ i, X i) ↦ update p.1 p.2.1 p.2.2 := by
  refine measurable_pi_iff.2 fun j s hs ↦ ?_
  -- The new value at `j` is in `s` if a point of `s` is written at `j`, or if another coordinate
  -- is overwritten and the old value is in `s`.
  have h : (fun p : (∀ i, X i) × (Σ i, X i) ↦ update p.1 p.2.1 p.2.2 j) ⁻¹' s =
      univ ×ˢ (Sigma.mk j '' s) ∪ (eval j ⁻¹' s) ×ˢ (Sigma.fst ⁻¹' {j}ᶜ) := by
    ext ⟨x, i, a⟩
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [hi, hi.symm]
  rw [h]
  exact (MeasurableSet.univ.prod hs.sigmaMk_image).union
    ((measurable_pi_apply j hs).prod measurableSet_preimage_sigmaFst)

/-- For countably many summands, a function on the product of a measurable space with a dependent
sum is measurable exactly when its restrictions to the products with the summands are. -/
theorem measurable_prod_sigma_iff {α : Type*} [MeasurableSpace α] [Countable ι]
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace β] {f : α × (Σ i, X i) → β} :
    Measurable f ↔ ∀ i, Measurable fun z : α × X i ↦ f (z.1, ⟨i, z.2⟩) := by
  refine ⟨fun hf i ↦ hf.comp (measurable_fst.prodMk ((measurable_sigmaMk i).comp measurable_snd)),
    fun hf s hs ↦ ?_⟩
  -- The product is the countable union of the images of the products with the summands.
  have h : f ⁻¹' s =
      ⋃ i, Prod.map id (Sigma.mk i) '' ((fun z : α × X i ↦ f (z.1, ⟨i, z.2⟩)) ⁻¹' s) := by
    ext ⟨a, i, x⟩
    simp only [mem_preimage, mem_iUnion, mem_image, Prod.exists, Prod.map_apply, id_eq]
    exact ⟨fun h ↦ ⟨i, a, x, h, rfl⟩, by rintro ⟨j, b, y, h, he⟩; cases he; exact h⟩
  rw [h]
  exact .iUnion fun i ↦
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)).measurableSet_image.2 (hf i hs)

end TauCeti
