/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.Topology.Algebra.Group.BigCell
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification
import TauCeti.GroupTheory.TitsSystem.Parabolic.Conjugate

/-!
# Tits systems whose Borel subgroup has an open big cell

Let `G` be a group with a topology and a Tits system `T`, whose Borel subgroup `P = P_∅` has a
complementary open big cell `P w N` (`Subgroup.HasOpenBigCell`). Then `G` is the union of `P` and
`P w N`, so `T` has exactly one simple reflection. An element which normalizes `N` lies in `P`.

## Main results

* `TauCeti.TitsSystem.subsingleton_simple_of_hasOpenBigCell`,
  `TauCeti.TitsSystem.nonempty_simple_of_hasOpenBigCell`: there is exactly one simple reflection.
* `TauCeti.TitsSystem.normalizer_le_standardParabolic_empty_of_hasOpenBigCell`: the normalizer of
  `N` is contained in `P`.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapters 4–6, Ch. IV §2.
-/

public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] [TopologicalSpace G] {T : TitsSystem G} {N : Subgroup G} {w : G}
  (h : (T.standardParabolic ∅).HasOpenBigCell N w)

include h

/-- A Tits system for which `P_∅` has a complementary open big cell has at most one simple
reflection. -/
theorem subsingleton_simple_of_hasOpenBigCell : Subsingleton T.simple := ⟨fun s t ↦ by
  -- A subgroup `P_J` with `J ≠ ∅` strictly contains `P_∅`, so it is the whole group.
  -- The double cosets `P w N` and `P w P` are by definition products of sets, so `P w N ⊆ P w P`.
  have key (u : T.simple) : T.standardParabolic {u} = ⊤ :=
    (Subgroup.eq_or_eq_top_of_le_of_notMem_imp_mem_doubleCoset _ _ w
      (fun hg ↦ Set.mul_subset_mul_left h.le ((h.mem_or_mem_doubleCoset _).resolve_left hg))
      (T.standardParabolic_monotone (Set.empty_subset _))).resolve_left fun e ↦
        (Set.singleton_nonempty u).ne_empty <| Set.subset_empty_iff.1 <|
          (T.standardParabolic_le_standardParabolic_iff _ _).1 e.le
  exact Set.singleton_subset_singleton.1 <|
    (T.standardParabolic_le_standardParabolic_iff _ _).1 ((key s).trans (key t).symm).le⟩

/-- A Tits system for which `P_∅` has a complementary open big cell has a simple reflection. -/
theorem nonempty_simple_of_hasOpenBigCell : Nonempty T.simple :=
  Set.nonempty_coe_sort.2 <| Set.ne_empty_iff_nonempty.1 fun hT ↦ h.mul_mul_notMem 1 1 <| by
    rw [T.standardParabolic_empty, T.subgroupB_eq_top_iff.2 hT]
    exact Subgroup.mem_top _

/-- For a complementary open big cell `P w N` of `P = P_∅`, the normalizer of `N` is contained
in `P`. -/
theorem normalizer_le_standardParabolic_empty_of_hasOpenBigCell :
    Subgroup.normalizer (N : Set G) ≤ T.standardParabolic ∅ := fun t ht ↦ by
  by_contra htP
  -- Otherwise the complement of `P` is `P t N = P t`, so `t` normalizes the Borel subgroup `P`.
  have key {x : G} (hx : x ∉ T.standardParabolic ∅) : x * t⁻¹ ∈ T.standardParabolic ∅ := by
    have hxt := (h.mem_or_mem_doubleCoset x).resolve_left hx
    rw [← DoubleCoset.doubleCoset_eq_of_mem ((h.mem_or_mem_doubleCoset t).resolve_left htP)] at hxt
    obtain ⟨p, hp, n, hn, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hxt
    rw [mul_assoc, mul_assoc, ← mul_assoc t]
    exact mul_mem hp (h.le ((Subgroup.mem_normalizer_iff.1 ht n).1 hn))
  have hconj := (T.conj_standardParabolic_le_iff ∅ ∅ t).1 fun p hp ↦
    key fun h' ↦ htP ((Subgroup.mul_mem_cancel_right _ hp).1 h')
  exact htP hconj.2

end TauCeti.TitsSystem
