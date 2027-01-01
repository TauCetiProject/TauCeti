/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.GroupTheory.TitsSystem.Basic
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification
import TauCeti.GroupTheory.TitsSystem.Parabolic.Conjugate

/-!
# Tits systems with two double cosets

Let `T` be a Tits system of a group `G` with Borel subgroup `B`. If `G` is the union of `B` and one
double coset `B w B`, then `T` has at most one simple reflection. If moreover `G` is the union of
`B` and `B w U` for a subgroup `U` of `B`, then every element which normalizes `U` lies in `B`. An
example is the upper triangular subgroup of `GL₂` over a field with its unipotent radical `U`.

`TauCeti.TitsSystem.ofRankOne` goes in the other direction: it constructs a Tits system from a
decomposition `G = B ∪ B w B`.

## Main results

* `TauCeti.TitsSystem.subsingleton_simple_of_mem_or_mem_doubleCoset`: there is at most one simple
  reflection.
* `TauCeti.TitsSystem.normalizer_le_subgroupB_of_mem_or_mem_doubleCoset`: the normalizer of `U` is
  contained in `B`.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapters 4–6, Ch. IV §2.
-/

public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G) {w : G}

/-- If `G` is the union of `B` and one double coset `B w B`, the Tits system has at most one simple
reflection. -/
theorem subsingleton_simple_of_mem_or_mem_doubleCoset
    (h : ∀ g, g ∈ T.subgroupB ∨
      g ∈ DoubleCoset.doubleCoset w (T.subgroupB : Set G) (T.subgroupB : Set G)) :
    Subsingleton T.simple := ⟨fun s t ↦ by
  -- A subgroup `P_J` with `J ≠ ∅` strictly contains `B`, so it is the whole group.
  have key (u : T.simple) : T.standardParabolic {u} = ⊤ :=
    (Subgroup.eq_or_eq_top_of_le_of_notMem_imp_mem_doubleCoset _ _ w
      (fun {g} hg ↦ (h g).resolve_left hg)
      (T.subgroupB_le_standardParabolic _)).resolve_left fun e ↦
        (Set.singleton_nonempty u).ne_empty <| Set.subset_empty_iff.1 <|
          (T.standardParabolic_le_standardParabolic_iff _ _).1 <|
            (e.trans T.standardParabolic_empty.symm).le
  exact Set.singleton_subset_singleton.1 <|
    (T.standardParabolic_le_standardParabolic_iff _ _).1 ((key s).trans (key t).symm).le⟩

/-- If `G` is the union of `B` and one double coset `B w U` for a subgroup `U` of `B`, the
normalizer of `U` is contained in `B`. -/
theorem normalizer_le_subgroupB_of_mem_or_mem_doubleCoset {U : Subgroup G} (hU : U ≤ T.subgroupB)
    (h : ∀ g, g ∈ T.subgroupB ∨
      g ∈ DoubleCoset.doubleCoset w (T.subgroupB : Set G) (U : Set G)) :
    Subgroup.normalizer (U : Set G) ≤ T.subgroupB := fun t ht ↦ by
  by_contra htB
  -- Otherwise the complement of `B` is `B t U = B t`, so `t` normalizes `B`.
  have key {x : G} (hx : x ∉ T.subgroupB) : x * t⁻¹ ∈ T.subgroupB := by
    have hxt := (h x).resolve_left hx
    rw [← DoubleCoset.doubleCoset_eq_of_mem ((h t).resolve_left htB)] at hxt
    obtain ⟨b, hb, u, hu, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hxt
    rw [mul_assoc, mul_assoc, ← mul_assoc t]
    exact mul_mem hb (hU ((Subgroup.mem_normalizer_iff.1 ht u).1 hu))
  exact htB <| T.mem_of_conj_subgroupB_le le_rfl fun b hb ↦
    key fun h' ↦ htB ((Subgroup.mul_mem_cancel_right _ hb).1 h')

end TauCeti.TitsSystem
