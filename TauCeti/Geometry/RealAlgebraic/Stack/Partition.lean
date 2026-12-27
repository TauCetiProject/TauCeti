/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Basic
public import TauCeti.Topology.Connected.Basic
public import TauCeti.Topology.Order.FiniteFamily
import TauCeti.Data.Set.Pairwise

/-!
# Partitions of a cylinder into sections and sectors

A stack over a base `X` is given by a single ordered list of functions `θ₀ < ⋯ < θₖ₋₁`, and its
cells are their graphs and the open bands between consecutive graphs. A cell-by-cell description
is weaker a priori: each cell of a partition of `X × ℝ` might be a graph or a band of its own
stack, with no common list of functions. Over a preconnected base the two descriptions agree.
If finitely many pairwise disjoint sets cover `X × ℝ`, and each is a section or a sector of some
continuous, strictly ordered real stack, then together they are exactly the sections and sectors
of one such stack.

The graphs in the partition have pairwise distinct values everywhere, so over a preconnected base
they are strictly ordered by their values at any single point. They form the common stack. Every
other cell is open, preconnected and nonempty, misses all the graphs, and so lies in one sector
of the common stack. That sector is preconnected and covered by the open cells of the partition,
so it is exactly that cell.

This is the comparison between the cell-wise definition of a cylindrical algebraic decomposition
(each cell is a graph or a band over a lower cell) and the stack-wise one.

## Main declarations

* `IsPreconnected.exists_subset_sectorSet`: a preconnected set missing every section of a
  continuous ordered stack lies in a single sector.
* `TauCeti.exists_eq_range_sectionSet_union_range_sectorSet`: a finite partition of the cylinder
  over a nonempty preconnected base into sections and sectors of continuous, strictly ordered
  real stacks consists of the sections and sectors of a single such stack.

## References

S. Basu, R. Pollack, and M.-F. Roy,
[Algorithms in Real Algebraic Geometry](https://doi.org/10.1007/3-540-33099-2),
second edition, Definition 5.1.
-/

public section

open Function Set TauCeti

variable {X α : Type*} [TopologicalSpace X] {k : ℕ}

/-- A preconnected subset of the cylinder `X × α` that misses every section of a stack of
continuous, pointwise monotone functions lies in a single sector of the stack. -/
theorem IsPreconnected.exists_subset_sectorSet [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {s : Set (X × α)} (hs : IsPreconnected s) {θ : Fin k → X → α}
    (hc : ∀ i, Continuous (θ i)) (hθ : ∀ x, Monotone fun i ↦ θ i x)
    (hsec : ∀ i, Disjoint (sectionSet θ i) s) : ∃ j, s ⊆ sectorSet θ j := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, empty_subset _⟩
  have hsub : s ⊆ ⋃ j, sectorSet θ j := fun w hw ↦ by
    have hw' : w ∈ (⋃ i, sectionSet θ i) ∪ ⋃ j, sectorSet θ j := by
      rw [iUnion_sectionSet_union_iUnion_sectorSet hθ]
      exact mem_univ w
    refine hw'.resolve_left fun h ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hsec i) hi hw
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hz)
  exact ⟨j, hs.subset_of_subset_iUnion (isOpen_sectorSet hc) (pairwise_disjoint_sectorSet θ) hsub
    ⟨z, hz, hj⟩⟩

namespace TauCeti

/-- **One stack from a partition into stack cells.** Let `𝒜` be a finite set of pairwise
disjoint subsets of `X × ℝ` covering it, over a nonempty preconnected base `X`. If each member of
`𝒜` is a section or a sector of some stack of continuous, pointwise strictly ordered real
functions on `X`, then `𝒜` is exactly the set of sections and sectors of a single such stack. -/
theorem exists_eq_range_sectionSet_union_range_sectorSet [PreconnectedSpace X] [Nonempty X]
    {𝒜 : Set (Set (X × ℝ))} (hfin : 𝒜.Finite) (hdisj : 𝒜.PairwiseDisjoint id)
    (hcover : ⋃₀ 𝒜 = univ)
    (hcell : ∀ A ∈ 𝒜, ∃ k, ∃ θ : Fin k → X → ℝ, (∀ i, Continuous (θ i)) ∧
      (∀ x, StrictMono fun i ↦ θ i x) ∧ A ∈ range (sectionSet θ) ∪ range (sectorSet θ)) :
    ∃ k, ∃ θ : Fin k → X → ℝ, (∀ i, Continuous (θ i)) ∧ (∀ x, StrictMono fun i ↦ θ i x) ∧
      𝒜 = range (sectionSet θ) ∪ range (sectorSet θ) := by
  have hgraph {k : ℕ} (θ : Fin k → X → ℝ) (i : Fin k) : sectionSet θ i = (θ i).graph := by
    ext ⟨x, t⟩
    simp
  -- The continuous functions whose graphs are cells are pointwise distinct, so they form the
  -- common stack.
  obtain ⟨k, θ, hθG, hθ⟩ := exists_strictMono_range_eq (G := {g | Continuous g ∧ g.graph ∈ 𝒜})
    (hfin.preimage graph_injective.injOn |>.subset fun _ hg ↦ hg.2) (fun _ hg ↦ hg.1)
    fun f hf g hg hfg x hx ↦ hfg <| graph_injective <| hdisj.elim hf.2 hg.2 <|
      not_disjoint_iff.2 ⟨(x, f x), by simp, by simp [hx]⟩
  have hθ' (i : Fin k) : Continuous (θ i) ∧ (θ i).graph ∈ 𝒜 := hθG.subset (mem_range_self i)
  have hc (i : Fin k) : Continuous (θ i) := (hθ' i).1
  have hS : range (sectionSet θ) ⊆ 𝒜 := range_subset_iff.2 fun i ↦ hgraph θ i ▸ (hθ' i).2
  -- A cell that is not a graph is a sector of its own stack, hence open, preconnected and nonempty.
  have hsector {A : Set (X × ℝ)} (hA : A ∈ 𝒜 \ range (sectionSet θ)) :
      IsOpen A ∧ IsPreconnected A ∧ A.Nonempty := by
    obtain ⟨k', θ', hc', hθ', ⟨i, rfl⟩ | ⟨j, rfl⟩⟩ := hcell A hA.1
    · obtain ⟨i', hi'⟩ := hθG.superset ⟨hc' i, hgraph θ' i ▸ hA.1⟩
      exact absurd ⟨i', by rw [hgraph, hi', hgraph]⟩ hA.2
    · exact ⟨isOpen_sectorSet hc' j, isPreconnected_sectorSet hc' hθ' j, sectorSet_nonempty hθ' j⟩
  have hdisjA : (𝒜 \ range (sectionSet θ)).PairwiseDisjoint id := hdisj.subset sdiff_subset
  have hdisjS : (range (sectorSet θ)).PairwiseDisjoint id :=
    (pairwise_disjoint_sectorSet θ).range_pairwise
  -- The cells that are not graphs and the sectors of the common stack refine each other.
  have hsub (B) (hB : B ∈ 𝒜 \ range (sectionSet θ)) : ∃ A ∈ range (sectorSet θ), B ⊆ A := by
    obtain ⟨j, hj⟩ := (hsector hB).2.1.exists_subset_sectorSet hc (fun x ↦ (hθ x).monotone)
      fun i ↦ hdisj (hS (mem_range_self i)) hB.1 fun h ↦ hB.2 (h ▸ mem_range_self i)
    exact ⟨_, mem_range_self j, hj⟩
  have hsup (A) (hA : A ∈ range (sectorSet θ)) : ∃ B ∈ 𝒜 \ range (sectionSet θ), A ⊆ B := by
    obtain ⟨j, rfl⟩ := hA
    have hcov : sectorSet θ j ⊆ ⋃ B : ↥(𝒜 \ range (sectionSet θ)), B := fun w hw ↦ by
      obtain ⟨B, hB, hwB⟩ := mem_sUnion.1 (hcover ▸ mem_univ w)
      refine mem_iUnion.2 ⟨⟨B, hB, ?_⟩, hwB⟩
      rintro ⟨i, rfl⟩
      exact disjoint_left.1 (disjoint_sectionSet_sectorSet θ i j) hwB hw
    obtain ⟨w, hw⟩ := sectorSet_nonempty hθ j
    obtain ⟨B, hwB⟩ := mem_iUnion.1 (hcov hw)
    exact ⟨B, B.property, (isPreconnected_sectorSet hc hθ j).subset_of_subset_iUnion
      (u := fun C : ↥(𝒜 \ range (sectionSet θ)) ↦ C.val) (fun C ↦ (hsector C.property).1)
      (fun C C' h ↦ hdisjA C.property C'.property (Subtype.coe_injective.ne h)) hcov ⟨w, hw, hwB⟩⟩
  refine ⟨k, θ, hc, hθ, ?_⟩
  rw [← (hdisjA.subset_of_forall_exists_le (fun h ↦ (hsector h).2.2.ne_empty rfl) hsub
    hsup).antisymm (hdisjS.subset_of_forall_exists_le ?_ hsup hsub), union_sdiff_cancel hS]
  rintro ⟨j, hj⟩
  exact (sectorSet_nonempty hθ j).ne_empty hj

end TauCeti
