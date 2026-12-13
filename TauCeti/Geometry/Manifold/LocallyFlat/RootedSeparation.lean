/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Separation
import TauCeti.Topology.ConnectedComponents

/-!
# Complementary regions of a collared root

A closed connected set whose frontier consists of disjoint separating bicollared
hypersurfaces has one outward complementary component per hypersurface,
provided the negative collar sides are inside the root and the positive sides
are outside. Each complementary component has exactly its corresponding
hypersurface as frontier. The classification assembles the positive-side regions
from `IsBicollar.components_of_not_isPreconnected_compl`. These outward branches
are the domains for the comparison maps.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 15.12
  and Remark 15.13.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

private theorem exists_mem_positiveComponent_of_bicollared_frontier
    [LocallyConnectedSpace X] {ι N : Type*} [TopologicalSpace N] {A : Set X}
    (hA : A.Nonempty) (f : ι → N → X) (b : ι → N × ℝ → X) (a : N)
    (hb : ∀ i, IsBicollar (f i) (b i)) (hfront : frontier A = ⋃ i, range (f i))
    (hr : ∀ i, range (f i) ⊆ A) (hneg : ∀ i, b i '' (univ ×ˢ Iio 0) ⊆ A)
    (hpos : ∀ i, b i '' (univ ×ˢ Ioi 0) ⊆
      connectedComponentIn (range (f i))ᶜ (b i (a, 1))) {x : X} (hx : x ∈ Aᶜ) :
    ∃ i, x ∈ connectedComponentIn (range (f i))ᶜ (b i (a, 1)) := by
  obtain ⟨y, hy⟩ := nonempty_frontier_connectedComponentIn_compl hA hx
  have hyA := frontier_connectedComponentIn_compl_subset_frontier x hy
  rw [hfront] at hyA
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hyA
  obtain ⟨z, hzU, hzC⟩ := mem_closure_iff.mp (frontier_subset_closure hy) (range (b i))
    (hb i).isOpenEmbedding.isOpen_range ((hb i).range_subset_range hyi)
  have hzA := connectedComponentIn_subset Aᶜ x hzC
  have hzside : z ∈ b i '' (univ ×ˢ Ioi 0) ∪ b i '' (univ ×ˢ Iio 0) := by
    rw [← (hb i).range_diff_range_eq_union]
    exact ⟨hzU, fun hzS ↦ hzA (hr i hzS)⟩
  have hzV := hpos i (hzside.resolve_right (fun hn ↦ hzA (hneg i hn)))
  have hxC : x ∈ connectedComponentIn Aᶜ z :=
    connectedComponentIn_eq hzC ▸ mem_connectedComponentIn hx
  have hxV := connectedComponentIn_mono z (compl_subset_compl.mpr (hr i)) hxC
  exact ⟨i, (connectedComponentIn_eq hzV).symm ▸ hxV⟩

/-- Let a closed connected root in a preconnected, locally connected space have frontier
equal to a union of disjoint separating bicollared hypersurfaces. If each negative collar
side lies inside the root and each positive side lies outside, the complementary components
are precisely the positive-side components. Each has its corresponding hypersurface as
frontier, and each point outside the root belongs to one. -/
theorem exists_connectedComponentIn_compl_family_of_bicollared_frontier [LocallyConnectedSpace X]
    {ι N : Type*} [TopologicalSpace N]
    [PreconnectedSpace N] [Nonempty N] {A : Set X} (hA : IsClosed A)
    (hconn : IsConnected A) (f : ι → N → X) (b : ι → N × ℝ → X)
    (hb : ∀ i, IsBicollar (f i) (b i))
    (hsep : ∀ i, ¬ IsPreconnected (range (f i))ᶜ)
    (hfront : frontier A = ⋃ i, range (f i))
    (hd : Pairwise (fun i j ↦ Disjoint (range (f i)) (range (f j))))
    (hneg : ∀ i, b i '' (univ ×ˢ Iio 0) ⊆ A)
    (hpos : ∀ i, Disjoint (b i '' (univ ×ˢ Ioi 0)) A) :
    ∃ V : ι → Set X,
      (∀ i, IsOpen (V i) ∧ IsConnected (V i) ∧ Disjoint (V i) A ∧
        frontier (V i) = range (f i) ∧ b i '' (univ ×ˢ Ioi 0) ⊆ V i) ∧
      Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧ (⋃ i, V i) = Aᶜ ∧
      ∀ x ∈ Aᶜ, ∃! i, connectedComponentIn Aᶜ x = V i := by
  classical
  let a : N := Classical.choice inferInstance
  let V (i : ι) := connectedComponentIn (range (f i))ᶜ (b i (a, 1))
  have hr (i : ι) : range (f i) ⊆ A := by
    rw [← hA.closure_eq]
    exact (subset_iUnion (fun j ↦ range (f j)) i).trans
      (hfront.symm ▸ frontier_subset_closure)
  have hV (i : ι) : IsOpen (V i) ∧ IsConnected (V i) ∧ Disjoint (V i) A ∧
      frontier (V i) = range (f i) ∧ b i '' (univ ×ˢ Ioi 0) ⊆ V i := by
    obtain ⟨ho, hoB, hc, _, hdSides, hu, hs, hnegSide, _, _⟩ :=
      (hb i).components_of_not_isPreconnected_compl a (hsep i)
    have hfrontV := (hb i).frontier_eq_range ho hoB hdSides hu.symm (s := Ioi 0)
      (by simp) (fun p hp ↦ hs (mem_image_of_mem _ hp))
    exact ⟨ho, hc,
      (hb i).disjoint_connectedComponentIn_compl_range_of_root
        hconn.isPreconnected (hr i) (hpos i) a ho (hdSides.mono_right hnegSide) hfrontV.le,
      hfrontV, hs⟩
  have hsub (i : ι) : V i ⊆ Aᶜ := by
    obtain ⟨_, _, hVdisj, _, _⟩ := hV i
    exact fun _ hx ↦ disjoint_left.mp hVdisj hx
  have hcomponent (i : ι) {x : X} (hx : x ∈ V i) :
      connectedComponentIn Aᶜ x = V i :=
    connectedComponentIn_eq_of_mem_of_subset (compl_subset_compl.mpr (hr i)) hx (hsub i)
  have hdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    have heq := (hcomponent i hxi).symm.trans (hcomponent j hxj)
    obtain ⟨_, _, _, hfi, _⟩ := hV i
    obtain ⟨_, _, _, hfj, _⟩ := hV j
    have hfr : range (f i) = range (f j) := by
      rw [← hfi, ← hfj, heq]
    exact disjoint_left.mp (hd hij) (mem_range_self a) (hfr ▸ mem_range_self a)
  have hcover {x : X} (hx : x ∈ Aᶜ) : ∃ i, x ∈ V i :=
    exists_mem_positiveComponent_of_bicollared_frontier hconn.nonempty f b a hb hfront hr hneg
      (fun i ↦ by
        obtain ⟨_, _, _, _, hVpos⟩ := hV i
        exact hVpos) hx
  refine ⟨V, hV, hdisj, subset_antisymm (iUnion_subset hsub) ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcover hx
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcover hx
    refine ⟨i, hcomponent i hi, ?_⟩
    intro j hj
    by_contra hji
    exact disjoint_left.mp (hdisj hji) (hj ▸ mem_connectedComponentIn hx) hi

end TauCeti
