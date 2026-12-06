/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.Johnson
import Mathlib.Tactic.Module
import TauCeti.Combinatorics.Design.StronglyRegular

/-!
# Triangular graphs are strongly regular

The triangular graph `T(m)` is the Johnson graph `J(m, 2)` (`TauCeti.johnsonGraph α 2` with
`|α| = m`): its vertices are the `2`-subsets of an `m`-set, two of them adjacent when they share a
point. This file proves that it is strongly regular with parameters
`(m(m - 1)/2, 2(m - 2), m - 2, 4)`.

A `2`-subset `{a, b}` has the `2(m - 2)` neighbours `{a, z}` and `{b, z}` with `z ∉ {a, b}`; two
adjacent vertices `{a, b}` and `{a, c}` have the `m - 2` common neighbours `{a, z}` with
`z ∉ {a, b, c}` and `{b, c}`; two disjoint `2`-subsets have the `4` common neighbours that take one
point from each.

The parameters use truncated subtraction and hold for every finite `α`. For `m ≤ 3` the graph is
complete (it has at most three vertices), and the value `μ = 4` is vacuous.

## Main results

* `TauCeti.johnsonGraph_two_isSRGWith`: `T(m)` is strongly regular with parameters
  `(m(m - 1)/2, 2(m - 2), m - 2, 4)`.

## Implementation notes

Instead of counting common neighbours, the proof views the `2`-subsets of `α` as the blocks of a
`2`-`(m, 2, 1)` design (`TauCeti.Design.IsTwoDesign`) for `m ≥ 3`. Two distinct blocks meet in
`0` or `1` points, and `T(m)` is the block graph for intersection size `1`. With `N` the
incidence matrix and `A` the adjacency matrix, `Nᵀ N = 2 I + A` and the Gram identity give
`(Nᵀ N)² = (m - 2) Nᵀ N + 4 J`, so `A² = (m - 6) A + (2m - 8) I + 4 J`, the strongly regular
equation `SimpleGraph.isSRGWith_iff_adjMatrix_sq_eq` for these parameters.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 9.1.1 (x), p. 116.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, Section 1.1.7, p. 4.
-/

public section

open Finset Matrix SimpleGraph

namespace TauCeti

variable {α : Type*} [DecidableEq α]

/-- Two distinct `2`-subsets meet in at most one point. -/
private theorem card_inter_le_one {s t : {s : Finset α | s.card = 2}} (h : s ≠ t) :
    #((s : Finset α) ∩ t) ≤ 1 := by
  by_contra! h2
  have hs : #(s : Finset α) = 2 := s.property
  have ht : #(t : Finset α) = 2 := t.property
  have hss : (s : Finset α) ∩ t = s := eq_of_subset_of_card_le inter_subset_left (by omega)
  have htt : (s : Finset α) ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h (Subtype.ext (hss.symm.trans htt))

omit [DecidableEq α] in
/-- For `|α| ≥ 3`, the `2`-subsets of `α` are the blocks of a `2`-`(|α|, 2, 1)` design: two
distinct points lie together in exactly one `2`-subset. -/
private theorem isTwoDesign_mem [Fintype α] (hm : 2 < Fintype.card α) :
    Design.IsTwoDesign (fun (p : α) (s : {s : Finset α | s.card = 2}) ↦ p ∈ (s : Finset α))
      (Fintype.card α) 2 1 where
  card_points := Nat.card_eq_fintype_card
  card_points_of_block s := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact s.property
  card_pair p q hpq := by
    classical
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨{p, q}, card_pair hpq⟩, by simp, by simp⟩, fun ⟨s, hp, hq⟩ ↦ ?_⟩
    have hs : #(s : Finset α) = 2 := s.property
    refine Subtype.ext (Subtype.ext ?_)
    exact (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.2 hq))
      (by rw [card_pair hpq, hs])).symm
  two_le := le_rfl
  lt_card := hm
  pos := one_pos

/-- For `|α| ≥ 3`, the adjacency matrix `A` of `T(m) = J(m, 2)` satisfies the strongly regular
equation `A² = (ℓ - μ) A + (k - μ) I + μ J` for `(k, ℓ, μ) = (2(m - 2), m - 2, 4)`. -/
private theorem adjMatrix_johnsonGraph_two_sq [Fintype α] (hm : 2 < Fintype.card α) :
    (johnsonGraph α 2).adjMatrix ℤ ^ 2 =
      (((Fintype.card α - 2 : ℕ) : ℤ) - (4 : ℕ)) • (johnsonGraph α 2).adjMatrix ℤ +
        (((2 * (Fintype.card α - 2) : ℕ) : ℤ) - (4 : ℕ)) • (1 : Matrix _ _ ℤ) +
        ((4 : ℕ) : ℤ) • Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  set inc := fun (p : α) (s : {s : Finset α | s.card = 2}) ↦ p ∈ (s : Finset α)
  have hD : Design.IsTwoDesign inc (Fintype.card α) 2 1 := isTwoDesign_mem hm
  have hinter (s t : {s : Finset α | s.card = 2}) :
      #{p | inc p s ∧ inc p t} = #((s : Finset α) ∩ t) := by
    congr 1
    ext
    simp [inc]
  -- Two distinct `2`-subsets meet in `0` or `1` points, and `T(m)` is the block graph for `1`.
  have hq (s t : {s : Finset α | s.card = 2}) (h : s ≠ t) :
      #{p | inc p s ∧ inc p t} = 1 ∨ #{p | inc p s ∧ inc p t} = 0 := by
    have := card_inter_le_one h
    rw [hinter]
    omega
  have hA : (Design.blockGraph inc 1).adjMatrix ℤ = (johnsonGraph α 2).adjMatrix ℤ := by
    ext s t
    simp [adjMatrix_apply, hinter]
  have hMM := hD.transpose_incMatrix_mul_mul_self (R := ℤ)
  set N := Design.incMatrix ℤ inc
  set A := (johnsonGraph α 2).adjMatrix ℤ
  -- `Nᵀ N = 2 I + A`, so `A² = (Nᵀ N - 2 I)²` expands by `(Nᵀ N)² = (r - 1) Nᵀ N + 4 J`.
  have hAM : A = Nᵀ * N - (2 : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [hD.transpose_incMatrix_mul_eq hq, hA]
    simp
  have hr : (Design.replication (Fintype.card α) 2 1 : ℤ) = Fintype.card α - 1 := by
    rw [Design.replication_def]
    simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]
  rw [hAM, sq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hMM, hr]
  push_cast [Nat.cast_sub (by omega : 2 ≤ Fintype.card α)]
  module

/-- **Triangular graphs.** The triangular graph `T(m) = J(m, 2)` on the `2`-subsets of an
`m`-set is strongly regular with parameters `(m(m - 1)/2, 2(m - 2), m - 2, 4)`, with truncated
subtraction. For `m ≤ 3` it is complete and `μ = 4` is vacuous. -/
theorem johnsonGraph_two_isSRGWith (α : Type*) [Fintype α] [DecidableEq α] :
    (johnsonGraph α 2).IsSRGWith ((Fintype.card α).choose 2) (2 * (Fintype.card α - 2))
      (Fintype.card α - 2) 4 := by
  have hcard : Fintype.card {s : Finset α | s.card = 2} = (Fintype.card α).choose 2 :=
    Fintype.card_finset_len 2
  rcases le_or_gt (Fintype.card α) 2 with hm | hm
  · -- At most one vertex: every condition is vacuous or reads `0 = 0`.
    have : Subsingleton {s : Finset α | s.card = 2} := by
      rw [← Fintype.card_le_one_iff_subsingleton, hcard]
      exact (Nat.choose_le_choose 2 hm).trans_eq (Nat.choose_self 2)
    refine ⟨hcard, fun v ↦ ?_, fun v w h ↦ (h.ne (Subsingleton.elim v w)).elim,
      fun v w hne ↦ (hne (Subsingleton.elim v w)).elim⟩
    rw [← card_neighborFinset_eq_degree, show 2 * (Fintype.card α - 2) = 0 by omega,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w
    simp [Subsingleton.elim w v]
  exact (isSRGWith_iff_adjMatrix_sq_eq (R := ℤ)).2 ⟨hcard, adjMatrix_johnsonGraph_two_sq hm⟩

end TauCeti
