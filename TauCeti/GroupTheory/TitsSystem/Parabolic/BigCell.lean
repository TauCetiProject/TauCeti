/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.Topology.Algebra.Group.BigCell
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

/-- If `P_∅` has a complementary open big cell, then every subgroup `P_J` with `J ≠ ∅` is the whole
group, since it contains `P_∅ w N`. -/
private theorem standardParabolic_eq_top_of_hasOpenBigCell {J : Set T.simple} (hJ : J.Nonempty) :
    T.standardParabolic J = ⊤ := by
  have hle := T.standardParabolic_monotone (Set.empty_subset J)
  obtain ⟨g, hgJ, hg⟩ := not_le_iff_exists_mem_notMem.1 <|
    mt (T.standardParabolic_le_standardParabolic_iff J ∅).1
      fun hJ' ↦ hJ.ne_empty (Set.subset_empty_iff.1 hJ')
  have hmem (p : T.standardParabolic ∅) := hle p.property
  have hN (n : N) := hle (h.le n.property)
  obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hg
  have hw : w ∈ T.standardParabolic J :=
    (Subgroup.mul_mem_cancel_left _ (hmem p)).1 ((Subgroup.mul_mem_cancel_right _ (hN n)).1 hgJ)
  refine eq_top_iff.2 fun x _ ↦ ?_
  by_cases hx : x ∈ T.standardParabolic ∅
  · exact hle hx
  · obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hx
    exact mul_mem (mul_mem (hmem p) hw) (hN n)

/-- A Tits system for which `P_∅` has a complementary open big cell has at most one simple
reflection. -/
theorem subsingleton_simple_of_hasOpenBigCell : Subsingleton T.simple := ⟨fun s t ↦ by
  have key (u : T.simple) := standardParabolic_eq_top_of_hasOpenBigCell h (Set.singleton_nonempty u)
  exact Set.singleton_subset_singleton.1 <|
    (T.standardParabolic_le_standardParabolic_iff _ _).1 ((key s).trans (key t).symm).le⟩

/-- A Tits system for which `P_∅` has a complementary open big cell has a simple reflection. -/
theorem nonempty_simple_of_hasOpenBigCell : Nonempty T.simple := by
  by_contra hT
  have : IsEmpty T.simple := not_nonempty_iff.1 hT
  refine h.mul_mul_notMem 1 1 ?_
  rw [← Set.univ_eq_empty_iff.2 this, T.standardParabolic_univ]
  exact Subgroup.mem_top _

/-- For a complementary open big cell `P w N` of `P = P_∅`, the normalizer of `N` is contained
in `P`. -/
theorem normalizer_le_standardParabolic_empty_of_hasOpenBigCell :
    Subgroup.normalizer (N : Set G) ≤ T.standardParabolic ∅ := fun t ht ↦ by
  by_contra htP
  -- Otherwise the complement of `P` is `P t`, so `t` normalizes the Borel subgroup `P`.
  have key {x : G} (hx : x ∉ T.standardParabolic ∅) : x * t⁻¹ ∈ T.standardParabolic ∅ := by
    obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hx
    obtain ⟨p', n', hp'⟩ := h.exists_eq_of_notMem htP
    have hx' : (p : G) * w * n * t⁻¹ = p * (p' : G)⁻¹ * (t * (n'⁻¹ * n : N) * t⁻¹) := by
      rw [← hp', Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [hx']
    exact mul_mem (mul_mem p.property (inv_mem p'.property))
      (h.le ((Subgroup.mem_normalizer_iff.1 ht _).1 (n'⁻¹ * n).property))
  have hconj := (T.conj_standardParabolic_le_iff ∅ ∅ t).1 fun p hp ↦
    key fun h' ↦ htP ((Subgroup.mul_mem_cancel_right _ hp).1 h')
  exact htP hconj.2

end TauCeti.TitsSystem
