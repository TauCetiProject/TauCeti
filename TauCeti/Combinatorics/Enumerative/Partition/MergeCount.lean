/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import Mathlib.GroupTheory.Perm.DomMulAct
import TauCeti.Algebra.Order.BigOperators.Antitone
import TauCeti.Combinatorics.Young.Partitions

/-!
# Merging the parts of a partition into those of another

For partitions `μ` and `ν` of `n`, with parts `μ₀ ≥ μ₁ ≥ ⋯` and `ν₀ ≥ ν₁ ≥ ⋯`, the **merge count**
`Nat.Partition.mergeCount μ ν` is the number of maps `φ` from the parts of `μ` to the parts of
`ν` such that, for every `j`, the parts `μᵢ` with `φ i = j` add up to `νⱼ`: the number of ways of
obtaining `ν` by merging the parts of `μ` into groups. The parts are numbered by their rows in the
Young diagram, so `φ` is a map `Fin ℓ(μ) → Fin ℓ(ν)`, and two equal parts of `μ` count as
different.

This is the transition matrix from the power sums to the monomial symmetric functions,
`p_μ = ∑_ν mergeCount μ ν • m_ν` (Macdonald I.6, the matrix `L(p, m)`; Stanley, Proposition
7.7.1): expanding `p_μ = ∏ᵢ (∑ₖ xₖ ^ μᵢ)` chooses a letter `x_{φ i}` for each part, and the
coefficient of the sorted monomial of `ν` counts the choices whose fibres have the sizes of the
parts of `ν`. In an alphabet larger than the number of parts of `ν`, the letters naming no part
of `ν` are never chosen; `Nat.Partition.mergeCount_eq_card` states the count in this form.

The matrix is triangular for dominance: merging parts only increases the partial sums of the
sorted parts, so a merge of `μ` into `ν` exists only if `ν` dominates `μ`
(`Nat.Partition.dominates_of_mergeCount_ne_zero`). On the diagonal, a merge of `μ` into itself is
a permutation of the parts preserving their sizes, so `mergeCount μ μ = ∏ⱼ mⱼ(μ)!`, where `mⱼ(μ)`
is the multiplicity of `j` as a part of `μ` (`Nat.Partition.mergeCount_self`).

## Main definitions

* `Nat.Partition.mergeCount μ ν`: the number of ways of merging the parts of `μ` into those of `ν`.

## Main results

* `Nat.Partition.mergeCount_eq_card`: the merges, with the parts of `ν` named by the letters of
  any alphabet into which they embed.
* `Nat.Partition.dominates_of_mergeCount_ne_zero`: if `μ` can be merged into `ν`, then `ν`
  dominates `μ`.
* `Nat.Partition.mergeCount_self`: `mergeCount μ μ = ∏ⱼ mⱼ(μ)!`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 6, the matrix `L(p, m)` and its triangularity.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.7.1.
-/

public section

namespace Nat.Partition

open Finset YoungDiagram

variable {n : ℕ}

/-- **The number of ways of merging the parts of `μ` into those of `ν`**: the number of maps `φ`
from the rows of the Young diagram of `μ` to those of `ν` such that, for every row `j` of `ν`, the
rows of `μ` sent to `j` have total length `νⱼ`. It is the coefficient of the monomial symmetric
function `m_ν` in the power-sum product `p_μ`. -/
def mergeCount (μ ν : n.Partition) : ℕ :=
  #{φ : Fin μ.parts.card → Fin ν.parts.card |
    ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition ν).rowLen j}

theorem mergeCount_def (μ ν : n.Partition) :
    mergeCount μ ν = #{φ : Fin μ.parts.card → Fin ν.parts.card |
      ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition ν).rowLen j} :=
  (rfl)

/-- **The merges of `μ` into `ν`, in any alphabet.** Name the parts of `ν` by letters of an
alphabet `τ` through an injective map `g`, and let `w : τ → ℕ` give each letter the size of the
part it names, and `0` to the letters naming no part. Then the merges of `μ` into `ν` are the maps
from the parts of `μ` to `τ` whose fibre over each letter `k` has total size `w k`: since the parts
of `μ` are positive, such a map uses no letter of weight `0`. -/
theorem mergeCount_eq_card {τ : Type*} [Fintype τ] [DecidableEq τ] (μ ν : n.Partition)
    {g : Fin ν.parts.card → τ} (hg : Function.Injective g) {w : τ → ℕ}
    (hw : ∀ j, w (g j) = (ofPartition ν).rowLen j) (hw₀ : ∀ k, k ∉ Set.range g → w k = 0) :
    mergeCount μ ν =
      #{φ : Fin μ.parts.card → τ | ∀ k, ∑ i with φ i = k, (ofPartition μ).rowLen i = w k} := by
  rw [mergeCount_def]
  refine card_bij (fun ψ _ => g ∘ ψ) (fun ψ hψ => mem_filter.mpr ⟨mem_univ _, fun k => ?_⟩)
    (fun ψ₁ _ ψ₂ _ h => funext fun i => hg (congrFun h i)) fun φ hφ => ?_
  · -- `g ∘ ψ` puts the parts sent to `j` on the letter `g j`, and nothing on the other letters.
    replace hψ := (mem_filter.mp hψ).2
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hk
      simp only [Function.comp_apply, hg.eq_iff, hψ j, hw j]
    · rw [hw₀ k hk, sum_eq_zero_iff]
      exact fun i hi => absurd ⟨ψ i, (mem_filter.mp hi).2⟩ hk
  · -- Every letter used by `φ` names a part of `ν`, since its fibre has positive size.
    replace hφ := (mem_filter.mp hφ).2
    have hrange : ∀ i, φ i ∈ Set.range g := fun i => by
      by_contra hi
      have hsum := hφ (φ i)
      rw [hw₀ _ hi, sum_eq_zero_iff] at hsum
      exact (rowLen_ofPartition_pos_iff.mpr i.isLt).ne' (hsum i (mem_filter.mpr ⟨mem_univ _, rfl⟩))
    choose ψ hψ using hrange
    have hφψ : g ∘ ψ = φ := funext hψ
    refine ⟨ψ, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩, hφψ⟩
    rw [← hw j, ← hφ (g j)]
    simp only [← hφψ, Function.comp_apply, hg.eq_iff]

/-- The first `k` rows of the Young diagram of `μ` have the same total length as the rows among
them that are numbered inside the parts. -/
private theorem sum_range_rowLen_eq_sum_filter (μ : n.Partition) (k : ℕ) :
    ∑ i ∈ range k, (ofPartition μ).rowLen i =
      ∑ i ∈ univ.filter fun i : Fin μ.parts.card => (i : ℕ) < k, (ofPartition μ).rowLen i := by
  refine (sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm.trans (sum_map _ Fin.valEmbedding _)
  · obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (mem_filter.mp hi').2
  · -- A row numbered beyond the parts is empty.
    refine Nat.eq_zero_of_not_pos fun h => hi' (mem_map.mpr ⟨⟨i, ?_⟩, ?_, rfl⟩)
    · exact rowLen_ofPartition_pos_iff.mp h
    · exact mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩

/-- The rows of the Young diagram of `ν` numbered by a set of at most `k` parts have total length
at most that of the first `k` rows, the row lengths being decreasing. -/
private theorem sum_rowLen_le_sum_range (ν : n.Partition) {T : Finset (Fin ν.parts.card)} {k : ℕ}
    (hT : #T ≤ k) :
    ∑ j ∈ T, (ofPartition ν).rowLen j ≤ ∑ j ∈ range k, (ofPartition ν).rowLen j := by
  rw [show ∑ j ∈ T, (ofPartition ν).rowLen j =
      ∑ j ∈ T.map Fin.valEmbedding, (ofPartition ν).rowLen j from
      (sum_map T Fin.valEmbedding fun j => (ofPartition ν).rowLen j).symm]
  refine (sum_le_sum_range_card (fun i j h => (ofPartition ν).rowLen_anti i j h) _).trans ?_
  exact sum_le_sum_of_subset (range_subset_range.mpr (by rwa [card_map]))

/-- **Merging parts increases dominance**: if the parts of `μ` can be merged into those of `ν`,
then `ν` dominates `μ`. The first `k` parts of `μ` are merged into at most `k` parts of `ν`, whose
total is at most that of the first `k` parts of `ν`. -/
theorem dominates_of_mergeCount_ne_zero {μ ν : n.Partition} (h : mergeCount μ ν ≠ 0) :
    ν.Dominates μ := by
  rw [mergeCount_def, Finset.card_ne_zero] at h
  obtain ⟨φ, hφ⟩ := h
  replace hφ := (mem_filter.mp hφ).2
  refine dominates_iff.mpr fun k => ?_
  rw [← sum_range_rowLen_ofPartition, ← sum_range_rowLen_ofPartition,
    sum_range_rowLen_eq_sum_filter]
  set S := univ.filter fun i : Fin μ.parts.card => (i : ℕ) < k
  -- The first `k` parts of `μ` lie in the fibres of `φ` over the image `φ '' S`.
  calc ∑ i ∈ S, (ofPartition μ).rowLen i
      = ∑ j ∈ S.image φ, ∑ i ∈ S with φ i = j, (ofPartition μ).rowLen i :=
        (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem φ hi) _).symm
    _ ≤ ∑ j ∈ S.image φ, ∑ i with φ i = j, (ofPartition μ).rowLen i :=
        sum_le_sum fun j _ => sum_le_sum_of_subset (filter_subset_filter _ (subset_univ S))
    _ = ∑ j ∈ S.image φ, (ofPartition ν).rowLen j := sum_congr rfl fun j _ => hφ j
    _ ≤ ∑ j ∈ range k, (ofPartition ν).rowLen j := by
        refine sum_rowLen_le_sum_range ν (Finset.card_image_le.trans ?_)
        calc #S = #(S.map Fin.valEmbedding) := (card_map _).symm
          _ ≤ #(range k) := card_le_card fun i hi => by
              obtain ⟨i', hi', rfl⟩ := mem_map.mp hi
              exact mem_range.mpr (mem_filter.mp hi').2
          _ = k := card_range k

/-- A merge of `μ` into itself is a bijection sending each part to a part of the same size: each
part of `μ` is positive, so every fibre of the merge is nonempty. -/
private theorem bijective_and_rowLen_apply_of_merge_self {μ : n.Partition}
    {φ : Fin μ.parts.card → Fin μ.parts.card}
    (hφ : ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition μ).rowLen j) :
    Function.Bijective φ ∧ ∀ i, (ofPartition μ).rowLen (φ i) = (ofPartition μ).rowLen i := by
  have hsurj : Function.Surjective φ := fun j => by
    obtain ⟨i, hi, -⟩ := exists_ne_zero_of_sum_ne_zero
      ((hφ j).trans_ne (rowLen_ofPartition_pos_iff.mpr j.isLt).ne')
    exact ⟨i, (mem_filter.mp hi).2⟩
  have hinj : Function.Injective φ := Finite.injective_iff_surjective.mpr hsurj
  refine ⟨⟨hinj, hsurj⟩, fun i => ?_⟩
  -- The fibre over `φ i` is `{i}`.
  have hfib : ({i' | φ i' = φ i} : Finset (Fin μ.parts.card)) = {i} := by
    ext i'
    simp [hinj.eq_iff]
  rw [← hφ (φ i), hfib, sum_singleton]

/-- The merges of `μ` into itself are the permutations of its parts preserving their sizes. -/
private noncomputable def mergeSelfEquiv (μ : n.Partition) :
    {φ : Fin μ.parts.card → Fin μ.parts.card //
        ∀ j, ∑ i with φ i = j, (ofPartition μ).rowLen i = (ofPartition μ).rowLen j} ≃
      {g : Equiv.Perm (Fin μ.parts.card) //
        (fun i : Fin μ.parts.card => (ofPartition μ).rowLen i) ∘ g =
          fun i : Fin μ.parts.card => (ofPartition μ).rowLen i} where
  toFun φ := ⟨Equiv.ofBijective φ.val (bijective_and_rowLen_apply_of_merge_self φ.property).1,
    funext (bijective_and_rowLen_apply_of_merge_self φ.property).2⟩
  invFun g := ⟨g.val, fun j => by
    have hfib : ({i | g.val i = j} : Finset (Fin μ.parts.card)) = {g.val.symm j} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Equiv.eq_symm_apply]
    rw [hfib, sum_singleton]
    simpa using (congrFun g.property (g.val.symm j)).symm⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

/-- **The diagonal of the merge counts**: `mergeCount μ μ = ∏ⱼ mⱼ(μ)!`, where `mⱼ(μ)` is the
multiplicity of `j` as a part of `μ`. A merge of `μ` into itself permutes the parts of each size
among themselves. -/
theorem mergeCount_self (μ : n.Partition) :
    mergeCount μ μ = ∏ j ∈ μ.parts.toFinset, (μ.parts.count j)! := by
  classical
  set a : Fin μ.parts.card → ℕ := fun i => (ofPartition μ).rowLen i
  have ha : univ.val.map a = μ.parts := map_univ_rowLen_ofPartition μ
  rw [mergeCount_def, ← Fintype.card_subtype, Fintype.card_congr (mergeSelfEquiv μ),
    DomMulAct.stabilizer_card']
  have himage : univ.image a = μ.parts.toFinset := by
    ext j
    rw [mem_image, Multiset.mem_toFinset]
    conv_rhs => rw [← ha]
    simp
  refine prod_congr himage fun j _ => congrArg Nat.factorial ?_
  conv_rhs => rw [← ha]
  rw [Fintype.card_subtype, Multiset.count_map, card_def, filter_val]
  simp only [eq_comm]
  rfl

end Nat.Partition
