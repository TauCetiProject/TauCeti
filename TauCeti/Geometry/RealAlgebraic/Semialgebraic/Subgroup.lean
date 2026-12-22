/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet.Subgroup
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Semialgebraic subsets of a subgroup

Suppose products preserve semialgebraic coordinate images. For any subgroup `F` there
is an algebraic subgroup `H` such that `F` contains its identity component. Each
semialgebraic piece of `F` lies in finitely many left cosets of `H`.

The group `F` need not be closed. The relative interior theorem supplies an open
subgroup of `H` inside `F`.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10.
  Here the finite cover controls the image of a rational curve near the identity.
-/

public section

open Set MvPolynomial Topology Filter
open scoped Pointwise

namespace TauCeti

variable {G ι R : Type*} [Group G] [CommRing R] [LinearOrder R] {c : G → ι → R}
  {F H : Subgroup G}

/-- If `S ⊆ F ∩ H` has semialgebraic image and every polynomial vanishing on `S`
vanishes on `H`, then `F ∩ H` is open in `H`. -/
theorem IsSemialgebraic.isOpen_subgroupOf_of_coordVanishingIdeal_le
    [TopologicalSpace R] [IsTopologicalRing R] [OrderTopology R] [NoZeroDivisors R]
    [TopologicalSpace G] [IsTopologicalGroup G] {S : Set G} (hs : IsSemialgebraic (c '' S))
    (hc : Continuous c) (hi : Function.Injective c) (h : S.Nonempty) (hf : S ⊆ F) (hh : S ⊆ H)
    (he : coordVanishingIdeal c S ≤ coordVanishingIdeal c (H : Set G)) :
    IsOpen (F.subgroupOf H : Set H) := by
  obtain ⟨x, hx, ht⟩ := hs.exists_mem_nhdsWithin_affineZeroLocus h
  apply (F.subgroupOf H).isOpen_of_mem_nhds (g := ⟨x, hh hx⟩)
  have hl : Tendsto (Subtype.val : H → G) (𝓝 ⟨x, hh hx⟩) (𝓝 x) :=
    continuous_subtypeVal.continuousAt
  filter_upwards [(hc.continuousAt.tendsto.comp hl).eventually
    (mem_nhdsWithin_iff_eventually.mp ht)] with y hy
  rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
  apply hf
  rw [← hi.mem_set_image]
  exact hy (mem_affineZeroLocus.mpr fun q ↦
    mem_coordVanishingIdeal_iff.mp (he q.property) y.val y.property)

variable [IsDomain R] [Finite ι] [IsNoetherianRing R]
  (ha : HasAlgebraicTranslates c)
  (hm : ∀ S T : Set G, IsSemialgebraic (c '' S) → IsSemialgebraic (c '' T) →
    IsSemialgebraic (c '' (S * T)))

include ha

/-- Suppose `H` contains every semialgebraic subset of `F` that contains `1`
and has prime vanishing ideal. If left translation preserves semialgebraic images,
then finitely many left cosets of `H` cover each semialgebraic subset of `F`. -/
theorem exists_finite_cosets_of_isSemialgebraic
    (hleft : ∀ (x : G) (T : Set G), IsSemialgebraic (c '' T) →
      IsSemialgebraic (c '' ({x} * T)))
    (hH : ∀ T : Set G, T ⊆ F → IsSemialgebraic (c '' T) → 1 ∈ T →
      (coordVanishingIdeal c T).IsPrime → T ⊆ H) {S : Set G}
    (hS : S ⊆ F) (hs : IsSemialgebraic (c '' S)) :
    ∃ s : Finset G, ∀ y ∈ S, ∃ x ∈ s, x⁻¹ * y ∈ H := by
  classical
  refine induction_on_isPrime_coordVanishingIdeal (c := c)
    (D := fun T ↦ T ⊆ F ∧ IsSemialgebraic (c '' T))
    (P := fun T ↦ ∃ s : Finset G, ∀ y ∈ T, ∃ x ∈ s, x⁻¹ * y ∈ H) ⟨hS, hs⟩ ?_
    ⟨∅, fun y hy ↦ hy.elim⟩ ?_ ?_
  · intro T ht p
    refine ⟨inter_subset_left.trans ht.1, ?_⟩
    rw [← preimage_ofPred_eq (f := c) (p := fun v ↦ eval v p = 0), image_inter_preimage]
    exact ht.2.inter (isSemialgebraic_eval_eq_zero p)
  · rintro A B ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun y hy ↦ ?_⟩
    rcases hy with hy | hy
    · obtain ⟨x, hx, he⟩ := hs y hy
      exact ⟨x, Finset.mem_union_left _ hx, he⟩
    · obtain ⟨x, hx, he⟩ := ht y hy
      exact ⟨x, Finset.mem_union_right _ hx, he⟩
  · intro T ht hi
    obtain ⟨x, hx⟩ := (isPrime_coordVanishingIdeal_iff.mp hi).1
    have h1 : (1 : G) ∈ ({x⁻¹} : Set G) * T :=
      ⟨_, rfl, _, hx, inv_mul_cancel x⟩
    have hf : ({x⁻¹} : Set G) * T ⊆ F := by
      rintro _ ⟨a, rfl : a = x⁻¹, b, hb, rfl⟩
      exact F.mul_mem (F.inv_mem (ht.1 hx)) (ht.1 hb)
    have ht' := hH _ hf (hleft _ _ ht.2) h1
      (isPrime_coordVanishingIdeal_mul ha (isPrime_coordVanishingIdeal_singleton _ _) hi)
    exact ⟨{x}, fun _ hy ↦ ⟨_, Finset.mem_singleton_self x,
      ht' (mul_mem_mul (mem_singleton _) hy)⟩⟩

variable [TopologicalSpace R] [IsTopologicalRing R] [OrderTopology R]
  [TopologicalSpace G] [IsTopologicalGroup G]

include hm in
/-- Suppose `c` is continuous and injective. Assume that translations have algebraic preimages
of algebraic sets and that products preserve semialgebraic coordinate images.
Then there is an algebraic subgroup `H` whose identity component lies in `F`.
Finitely many left cosets of `H` cover each semialgebraic piece of `F`.
Every algebraic set that contains `F` also contains `H`. -/
theorem exists_isAlgebraicSet_subgroup_of_isSemialgebraic
    (hc : Continuous c) (hi : Function.Injective c) (F : Subgroup G) :
    ∃ H : Subgroup G, IsAlgebraicSet c (H : Set G) ∧
      H.ambientConnectedComponentOfOne ≤ F ∧
      (∀ T : Set G, IsAlgebraicSet c T → (F : Set G) ⊆ T → (H : Set G) ⊆ T) ∧
      ∀ S : Set G, S ⊆ F → IsSemialgebraic (c '' S) →
        ∃ s : Finset G, ∀ y ∈ S, ∃ x ∈ s, x⁻¹ * y ∈ H := by
  let D := fun T : Set G ↦ T ⊆ F ∧ IsSemialgebraic (c '' T)
  have he : D {1} := by
    refine ⟨singleton_subset_iff.mpr F.one_mem, ?_⟩
    rw [image_singleton]
    exact isSemialgebraic_singleton _
  have hd (S T : Set G) (hs : D S) (ht : D T) : D (S * T) := by
    refine ⟨?_, hm _ _ hs.2 ht.2⟩
    exact mul_subset_iff.mpr fun _ hx _ hy ↦ F.mul_mem (hs.1 hx) (ht.1 hy)
  obtain ⟨S, H, hs, h1, hh, hA, heq, hH⟩ := exists_isAlgebraicSet_subgroup_of_mul ha he hd
  refine ⟨H, hA, ?_, fun T ht hf ↦ ?_, fun S' hs' hi' ↦ ?_⟩
  · have ho := hs.2.isOpen_subgroupOf_of_coordVanishingIdeal_le hc hi ⟨1, h1⟩ hs.1 hh heq.le
    rw [Subgroup.ambientConnectedComponentOfOne_eq_map, Subgroup.map_le_iff_le_comap]
    exact Subgroup.connectedComponentOfOne_le_of_isOpen ho
  · exact ht.subset_of_coordVanishingIdeal_le
      ((coordVanishingIdeal_antitone c (hs.1.trans hf)).trans heq.le)
  · refine exists_finite_cosets_of_isSemialgebraic ha ?_ (fun T hs ht ↦ hH T ⟨hs, ht⟩) hs' hi'
    intro x T ht
    apply hm _ _ _ ht
    rw [image_singleton]
    exact isSemialgebraic_singleton _

end TauCeti
