/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The invariant σ-algebra of a group action

For a group `G` acting on a measurable space `X`, the σ-algebra
`⨅ g : G, MeasurableSpace.invariants (g • ·)` consists of the measurable sets that are fixed
blocks of the action (`TauCeti.measurableSet_iInf_invariants_iff`). Countably many invariant
measurable sets can be shrunk to pairwise disjoint invariant measurable sets with the same union
(`TauCeti.exists_pairwise_disjoint_smul_mem_iUnion_eq`).
-/

public section

open Function MeasureTheory Set
open scoped Pointwise

namespace TauCeti

/-- **The invariant σ-algebra of a group action.** A set is measurable for
`⨅ g, MeasurableSpace.invariants (g • ·)` exactly when it is measurable and a fixed block of the
action. -/
theorem measurableSet_iInf_invariants_iff {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] {B : Set X} :
    MeasurableSet[⨅ g : G, MeasurableSpace.invariants (fun x : X => g • x)] B ↔
      MeasurableSet B ∧ MulAction.IsFixedBlock G B := by
  simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.measurableSet_invariants,
    preimage_smul, forall_and, forall_const]
  exact and_congr_right fun _ => (inv_surjective.forall (p := fun g : G => g • B = B)).symm

/-- **Disjoint invariant pieces of countably many invariant sets.** Countably many measurable
`G`-invariant sets `S i` can be shrunk to pairwise disjoint measurable `G`-invariant sets
`Y i ⊆ S i` with the same union: enumerate the sets and take the `disjointed` sequence. -/
theorem exists_pairwise_disjoint_smul_mem_iUnion_eq {G X ι : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [Countable ι] {S : ι → Set X} (hS : ∀ i, MeasurableSet (S i))
    (hSG : ∀ i (g : G) x, x ∈ S i → g • x ∈ S i) :
    ∃ Y : ι → Set X, (∀ i, Y i ⊆ S i) ∧ (∀ i, MeasurableSet (Y i)) ∧
      (∀ i (g : G) x, x ∈ Y i → g • x ∈ Y i) ∧ Pairwise (Disjoint on Y) ∧
      ⋃ i, Y i = ⋃ i, S i := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  set S' : ℕ → Set X := fun k ↦ ⋃ (i) (_ : e i = k), S i
  have hS' (i : ι) : S' (e i) = S i := by
    ext x
    simpa [S'] using ⟨fun ⟨j, hj, hx⟩ ↦ he hj ▸ hx, fun hx ↦ ⟨i, rfl, hx⟩⟩
  have hS'G (k : ℕ) (g : G) (x : X) (hx : x ∈ S' k) : g • x ∈ S' k := by
    obtain ⟨i, hi, hx⟩ := by simpa [S'] using hx
    simpa [S'] using ⟨i, hi, hSG i g x hx⟩
  refine ⟨fun i ↦ disjointed S' (e i), fun i ↦ hS' i ▸ disjointed_subset S' (e i),
    fun i ↦ MeasurableSet.disjointed (fun k ↦ .iUnion fun j ↦ .iUnion fun _ ↦ hS j) (e i),
    fun i g x hx ↦ ?_, fun i j hij ↦ disjoint_disjointed S' (he.ne hij), ?_⟩
  · -- A point of an earlier set would give back `x` in it.
    simp only [disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff] at hx ⊢
    exact ⟨hS'G _ g x hx.1, fun k hk hgx ↦ hx.2 k hk (by simpa using hS'G k g⁻¹ _ hgx)⟩
  · refine (iUnion_mono fun i ↦ hS' i ▸ disjointed_subset S' (e i)).antisymm fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((iUnion_disjointed (f := S')).symm ▸
      mem_iUnion.2 ⟨e i, (hS' i).symm ▸ hi⟩ : x ∈ ⋃ k, disjointed S' k)
    obtain ⟨j, rfl, -⟩ : ∃ j, e j = k ∧ x ∈ S j := by simpa [S'] using disjointed_subset S' k hk
    exact mem_iUnion.2 ⟨j, hk⟩

end TauCeti
