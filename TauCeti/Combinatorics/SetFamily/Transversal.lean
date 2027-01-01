/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Data.Fintype.Pi

/-!
# The family of transversals of disjoint blocks

Partition `ι × Q` into the blocks `{i} × Q`. The transversals of this partition, the sets with
exactly one element in each block, are the graphs `Function.finsetGraph f` of the maps `f : ι → Q`.
This file collects them in a finite family, which has `|Q| ^ |ι|` members with `|ι|` elements each.

## Main definitions

* `TauCeti.transversalFamily ι Q`: the transversals of the blocks `{i} × Q` of `ι × Q`.
* `TauCeti.transversalFamilyEquiv ι Q`: the bijection between maps and transversals which sends a
  map to its graph.

## Main statements

* `TauCeti.mem_transversalFamily_iff_existsUnique`: a set is a transversal exactly when it has one
  element in each block.
* `TauCeti.card_transversalFamily`: there are `|Q| ^ |ι|` transversals.
* `Function.card_finsetGraph_sdiff`: the graph of `f` has as many elements outside the graph of `g`
  as the Hamming distance of `f` and `g`.
-/

public section

open Finset Function

/-- The elements of the graph of `f` outside the graph of `g` are as many as the coordinates in
which `f` and `g` differ. -/
theorem Function.card_finsetGraph_sdiff {ι Q : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Q]
    (f g : ι → Q) : #(f.finsetGraph \ g.finsetGraph) = hammingDist f g := by
  symm
  refine card_nbij' (fun i ↦ (i, f i)) Prod.fst ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn, Prod.ext_iff, eq_comm]

namespace TauCeti

variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]

variable (ι Q) in
/-- The transversals of the disjoint blocks `{i} × Q`, for `i : ι`: the sets with exactly one
element in each block, which are the graphs `Function.finsetGraph f` of the maps `f : ι → Q`. For a
two-element `Q` these are the facets of the boundary of the cross-polytope of dimension `|ι|`. -/
def transversalFamily : Finset (Finset (ι × Q)) := univ.image finsetGraph

/-- The transversals are the graphs of the maps `ι → Q`. -/
@[simp]
theorem mem_transversalFamily {s : Finset (ι × Q)} :
    s ∈ transversalFamily ι Q ↔ ∃ f : ι → Q, f.finsetGraph = s := by
  simp [transversalFamily]

/-- A set is a transversal exactly when it has one element in each block `{i} × Q`. -/
theorem mem_transversalFamily_iff_existsUnique {s : Finset (ι × Q)} :
    s ∈ transversalFamily ι Q ↔ ∀ i, ∃! q, (i, q) ∈ s := by
  rw [mem_transversalFamily]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, rfl⟩ i
    simp
  · choose f hf hf' using h
    refine ⟨f, ext fun ⟨i, q⟩ ↦ mem_finsetGraph.trans ⟨fun hq ↦ ?_, fun hq ↦ (hf' i q hq).symm⟩⟩
    obtain rfl : f i = q := hq
    exact hf i

/-- A transversal has one element for each block. -/
theorem card_eq_of_mem_transversalFamily {s : Finset (ι × Q)} (hs : s ∈ transversalFamily ι Q) :
    #s = Fintype.card ι := by
  obtain ⟨f, rfl⟩ := mem_transversalFamily.1 hs
  exact card_finsetGraph f

variable (ι Q) in
/-- With `k` blocks of `n` elements each there are `n ^ k` transversals. -/
@[simp]
theorem card_transversalFamily : #(transversalFamily ι Q) = Fintype.card Q ^ Fintype.card ι := by
  rw [transversalFamily, card_image_of_injective _ finsetGraph_injective, card_univ,
    Fintype.card_fun]

variable (ι Q) in
/-- Maps `ι → Q` correspond to transversals of the blocks `{i} × Q`: a map corresponds to its
graph. -/
noncomputable def transversalFamilyEquiv : (ι → Q) ≃ transversalFamily ι Q :=
  Equiv.ofBijective (fun f ↦ ⟨f.finsetGraph, mem_transversalFamily.2 ⟨f, rfl⟩⟩)
    ⟨fun _ _ h ↦ finsetGraph_injective (congrArg Subtype.val h), fun s ↦
      (mem_transversalFamily.1 s.property).imp fun _ ↦ Subtype.ext⟩

/-- The transversal corresponding to `f` is the graph of `f`. -/
@[simp]
theorem coe_transversalFamilyEquiv_apply (f : ι → Q) :
    (transversalFamilyEquiv ι Q f : Finset (ι × Q)) = f.finsetGraph :=
  (rfl)

end TauCeti
