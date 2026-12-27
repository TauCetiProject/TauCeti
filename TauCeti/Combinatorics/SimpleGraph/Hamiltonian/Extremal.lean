/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fintype.Fin
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Sorted
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness
import TauCeti.Data.Fintype.Sort

/-!
# Chvátal's extremal non-Hamiltonian graphs

For `1 ≤ m` and `2 * m < n`, Chvátal's graph `C(m, n)` on `Fin n` is the join of a complete
graph on the `m` vertices `n - m, …, n - 1` with the disjoint union of the `m` isolated vertices
`0, …, m - 1` and a complete graph on the `n - 2 * m` vertices `m, …, n - m - 1`. Its degrees are
`m` on the first block, `n - m - 1` on the middle block and `n - 1` on the last block.

Deleting the last block leaves `m + 1` components, so `C(m, n)` is not Hamiltonian by the
toughness bound. Its degrees violate Chvátal's condition at `m` and at no other admissible index,
so none of the tests can be omitted. Conversely, these graphs are the only obstructions
up to degree majorisation: a degree function on `n` vertices with values below `n` fails
Chvátal's condition exactly when it is bounded, vertex by vertex under some bijection with
`Fin n`, by the degrees of some `C(m, n)` with `1 ≤ m` and `2 * m < n`. With Chvátal's theorem
this shows that every non-Hamiltonian graph on at least three vertices is degree-majorised by
some `C(m, n)`.

## Main definitions

* `TauCeti.chvatalGraph m n`: the graph `C(m, n)` on `Fin n`, in which distinct `i` and `j` are
  adjacent when one of them is at least `n - m` or both are at least `m`.

## Main results

* `TauCeti.chvatalGraph_degree`: the degrees of `C(m, n)`.
* `TauCeti.minDegree_chvatalGraph`, `TauCeti.maxDegree_chvatalGraph`: the minimum degree is
  `m` for `1 ≤ m < n`, and the maximum degree is always `n - 1`.
* `TauCeti.not_isHamiltonian_chvatalGraph`: `C(m, n)` is not Hamiltonian for `1 ≤ m` and
  `2 * m < n`.
* `TauCeti.chvatalCondition_failure_degree_chvatalGraph_iff`: an admissible index fails exactly
  when it equals `m`.
* `TauCeti.forall_isHamiltonian_of_chvatalCondition_on_iff`: on `n ≥ 3` vertices, a set of indices
  suffices to force Hamiltonicity exactly when it contains every admissible index.
* `TauCeti.not_chvatalCondition_iff_exists_chvatalGraph`: a degree function with values below
  `n` fails Chvátal's condition if and only if it is majorised by the degrees of some `C(m, n)`.
* `SimpleGraph.exists_chvatalGraph_degree_majorizes`: every non-Hamiltonian graph on `n ≥ 3`
  vertices is degree-majorised by some `C(m, n)` with `1 ≤ m` and `2 * m < n`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.6, pp. 58–59.
* R. Diestel, *Graph Theory*, sixth edition, proof of Theorem 10.2.1 and Figure 10.2.1.
* V. Chvátal, *On Hamilton's ideals*, Journal of Combinatorial Theory, Series B 12 (1972),
  163–168.
-/

public section

open Finset

namespace TauCeti

/-- Chvátal's graph `C(m, n)` on `Fin n`: distinct vertices `i` and `j` are adjacent when one of
them is at least `n - m` (written `n ≤ i + m`) or both are at least `m`. For `1 ≤ m` and
`2 * m < n` it is the join of a complete graph on `m` vertices with the disjoint union of `m`
isolated vertices and a complete graph on `n - 2 * m` vertices. -/
def chvatalGraph (m n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => n ≤ (i : ℕ) + m ∨ (m ≤ (i : ℕ) ∧ m ≤ (j : ℕ))

variable {m n : ℕ}

/-- Adjacency in Chvátal's graph, with the symmetry of the defining relation made explicit. -/
@[simp]
theorem chvatalGraph_adj {i j : Fin n} :
    (chvatalGraph m n).Adj i j ↔
      i ≠ j ∧ (n ≤ (i : ℕ) + m ∨ n ≤ (j : ℕ) + m ∨ (m ≤ (i : ℕ) ∧ m ≤ (j : ℕ))) := by
  simp only [chvatalGraph, SimpleGraph.fromRel_adj]
  tauto

instance : DecidableRel (chvatalGraph m n).Adj :=
  fun _ _ => decidable_of_iff' _ chvatalGraph_adj

/-- `C(0, n)` is the complete graph. -/
@[simp]
theorem chvatalGraph_zero : chvatalGraph 0 n = ⊤ := by
  ext i j
  simp

/-- The degrees of Chvátal's graph: `n - 1` on the vertices `i` with `n ≤ i + m`, `n - m - 1` on
the remaining vertices with `m ≤ i`, and `m` on the others. -/
theorem chvatalGraph_degree (i : Fin n) :
    (chvatalGraph m n).degree i =
      if n ≤ (i : ℕ) + m then n - 1 else if m ≤ (i : ℕ) then n - m - 1 else m := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with h₁ h₂
  · have : (chvatalGraph m n).neighborFinset i = univ.erase i := by
      ext j
      simp [h₁, eq_comm]
    rw [this, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  · have : (chvatalGraph m n).neighborFinset i =
        (univ.filter fun j : Fin n => m ≤ (j : ℕ)).erase i := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, chvatalGraph_adj, mem_erase, mem_filter,
        mem_univ, true_and, ne_comm (a := i), Fin.ne_iff_vne]
      omega
    rw [this, card_erase_of_mem (by simpa using h₂), Fin.card_filter_le_val]
  · have : (chvatalGraph m n).neighborFinset i =
        univ.filter fun j : Fin n => n ≤ (j : ℕ) + m := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, chvatalGraph_adj, mem_filter, mem_univ,
        true_and, Fin.ne_iff_vne]
      omega
    rw [this, Fin.card_filter_le_val_add]
    omega

/-- The vertices `i` with `i < m` and `i + m < n` of Chvátal's graph have degree `m`. -/
theorem chvatalGraph_degree_of_lt {i : Fin n} (hi : (i : ℕ) < m) (hin : (i : ℕ) + m < n) :
    (chvatalGraph m n).degree i = m := by
  rw [chvatalGraph_degree]
  split_ifs <;> omega

/-- The vertices `i` with `m ≤ i` and `i + m < n` of Chvátal's graph have degree `n - m - 1`. -/
theorem chvatalGraph_degree_of_le_of_lt {i : Fin n} (hi : m ≤ (i : ℕ)) (hin : (i : ℕ) + m < n) :
    (chvatalGraph m n).degree i = n - m - 1 := by
  rw [chvatalGraph_degree]
  split_ifs <;> omega

/-- The vertices `i` with `n ≤ i + m` of Chvátal's graph are adjacent to every other vertex. -/
theorem chvatalGraph_degree_of_le {i : Fin n} (hi : n ≤ (i : ℕ) + m) :
    (chvatalGraph m n).degree i = n - 1 := by
  simp [chvatalGraph_degree, hi]

/-- **Chvátal's graphs are not Hamiltonian.** For `1 ≤ m` and `2 * m < n`, the graph `C(m, n)`
is not Hamiltonian: deleting its `m` vertices of degree `n - 1` leaves `m + 1` components. -/
theorem not_isHamiltonian_chvatalGraph (hm : 1 ≤ m) (hmn : 2 * m < n) :
    ¬(chvatalGraph m n).IsHamiltonian := by
  intro hG
  let S : Finset (Fin n) := {i | n ≤ (i : ℕ) + m}
  have hS : S.card = m := by simp only [S, Fin.card_filter_le_val_add]; omega
  have hS' (i : Fin n) : i ∈ (S : Set (Fin n))ᶜ ↔ (i : ℕ) + m < n := by simp [S]
  let H := (chvatalGraph m n).induce ((S : Set (Fin n))ᶜ)
  -- The vertices `0, …, m` survive the deletion.
  let w (k : Fin (m + 1)) : ((S : Set (Fin n))ᶜ : Set (Fin n)) :=
    ⟨⟨k, by omega⟩, (hS' _).mpr (by simp only; omega)⟩
  -- A surviving vertex below `m` has no neighbour in `H`, so it is reachable only from itself.
  have hiso : ∀ k k' : Fin (m + 1), (k : ℕ) < m → H.Reachable (w k) (w k') → k = k' := by
    intro k k' hk hr
    by_contra hkk'
    obtain ⟨x, h⟩ := hr.nonempty_neighborSet_left (by simpa [w, Fin.ext_iff] using hkk')
    have hx := (hS' x).mp x.property
    simp only [H, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      Function.Embedding.subtype_apply, chvatalGraph_adj, w] at h
    omega
  have hinj : Function.Injective fun k => H.connectedComponentMk (w k) := by
    intro k k' hkk'
    have hr := SimpleGraph.ConnectedComponent.eq.mp hkk'
    by_cases hk : (k : ℕ) < m
    · exact hiso k k' hk hr
    · by_cases hk' : (k' : ℕ) < m
      · exact (hiso k' k hk' hr.symm).symm
      · exact Fin.ext (by omega)
  have hle : Nat.card H.ConnectedComponent ≤ S.card :=
    hG.card_connectedComponent_induce_compl_le (card_pos.mp (by omega))
  have := Nat.card_le_card_of_injective _ hinj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

/-- The natural labelling of `C(m, n)` already lists the degrees in nondecreasing order. -/
theorem monotone_degree_chvatalGraph (m n : ℕ) :
    Monotone fun v => (chvatalGraph m n).degree v := by
  intro v w hvw
  simp only [chvatalGraph_degree]
  split_ifs <;> omega

/-- For `1 ≤ m < n`, the minimum degree of Chvátal's graph `C(m, n)` is `m`, attained at
the vertex `0`. -/
@[simp]
theorem minDegree_chvatalGraph (hm : 1 ≤ m) (hmn : m < n) :
    (chvatalGraph m n).minDegree = m := by
  have : NeZero n := ⟨by omega⟩
  have h : (chvatalGraph m n).degree 0 = m :=
    chvatalGraph_degree_of_lt (by simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hm)
      (by simpa using hmn)
  refine le_antisymm (((chvatalGraph m n).minDegree_le_degree 0).trans_eq h) ?_
  exact (chvatalGraph m n).le_minDegree_of_forall_le_degree _ fun i ↦
    h.ge.trans (monotone_degree_chvatalGraph m n (Fin.zero_le i))

/-- The maximum degree of Chvátal's graph on `n` vertices is `n - 1`. -/
@[simp]
theorem maxDegree_chvatalGraph : (chvatalGraph m n).maxDegree = n - 1 := by
  cases n with
  | zero => exact SimpleGraph.maxDegree_of_subsingleton _
  | succ n =>
    refine le_antisymm (Nat.le_of_lt_succ ?_) ?_
    · simpa using (chvatalGraph m (n + 1)).maxDegree_lt_card_verts
    · have h := (chvatalGraph m (n + 1)).degree_le_maxDegree (Fin.last n)
      rw [chvatalGraph_degree, Fin.val_last] at h
      split_ifs at h <;> omega

/-- **The unique obstruction in `C(m, n)`.** Among the indices tested by Chvátal's condition,
`i` witnesses failure for the degrees of `C(m, n)` exactly when `i = m`. -/
theorem chvatalCondition_failure_degree_chvatalGraph_iff {i : ℕ} (hi : 1 ≤ i) (hin : 2 * i < n) :
    (i ≤ #{v | (chvatalGraph m n).degree v ≤ i} ∧
      #{v | n ≤ (chvatalGraph m n).degree v + i} ≤ i) ↔ i = m := by
  rw [chvatalCondition_failure_iff_of_monotone (e := Equiv.refl _)
    (monotone_degree_chvatalGraph m n) hi (by omega)]
  rw [chvatalGraph_degree, chvatalGraph_degree]
  simp only [Equiv.refl_symm, Equiv.refl_apply, Fin.val_rev]
  grind

/-- For `1 ≤ m` and `2 * m < n`, the degrees of `C(m, n)` fail Chvátal's condition. -/
theorem not_chvatalCondition_degree_chvatalGraph (hm : 1 ≤ m) (hmn : 2 * m < n) :
    ¬ChvatalCondition fun i => (chvatalGraph m n).degree i := by
  rw [not_chvatalCondition_iff, Fintype.card_fin]
  exact ⟨m, hm, hmn, (chvatalCondition_failure_degree_chvatalGraph_iff hm hmn).mpr rfl⟩

/-- **Irredundancy of Chvátal's condition.** Testing only the admissible indices in `s` forces
Hamiltonicity for all graphs on `n ≥ 3` vertices if and only if `s` contains every admissible
index. In particular, even one missing index allows a non-Hamiltonian graph. -/
theorem forall_isHamiltonian_of_chvatalCondition_on_iff (hn : 3 ≤ n) (s : Set ℕ) :
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ i ∈ s, 1 ≤ i → 2 * i < n → i ≤ #{v | G.degree v ≤ i} →
        i + 1 ≤ #{v | n ≤ G.degree v + i}) → G.IsHamiltonian) ↔
      ∀ i, 1 ≤ i → 2 * i < n → i ∈ s := by
  constructor
  · intro h m hm hmn
    by_contra hms
    apply not_isHamiltonian_chvatalGraph hm hmn
    apply h
    intro i his hi hin hlo
    by_contra! hhi
    have him := (chvatalCondition_failure_degree_chvatalGraph_iff hi hin).mp
      ⟨hlo, Nat.le_of_lt_succ hhi⟩
    exact hms (him ▸ his)
  · intro hs G _ h
    apply SimpleGraph.isHamiltonian_of_chvatalCondition (by simpa using hn)
    rw [chvatalCondition_iff, Fintype.card_fin]
    exact fun i hi hin => h i (hs i hi hin) hi hin

variable {V : Type*} [Fintype V]

/-- A degree function with values below `n = Fintype.card V` that fails Chvátal's condition is
majorised by the degrees of some `C(m, n)` with `1 ≤ m` and `2 * m < n`, under some bijection of
the vertices with `Fin n`. -/
theorem exists_chvatalGraph_of_not_chvatalCondition {d : V → ℕ}
    (hdn : ∀ v, d v < Fintype.card V) (hd : ¬ChvatalCondition d) :
    ∃ m, 1 ≤ m ∧ 2 * m < Fintype.card V ∧ ∃ e : V ≃ Fin (Fintype.card V),
      ∀ v, d v ≤ (chvatalGraph m (Fintype.card V)).degree (e v) := by
  obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_monotone_comp_symm d
  rw [chvatalCondition_iff_of_monotone he] at hd
  push Not at hd
  obtain ⟨m, hm, hmn, hl, hh⟩ := hd
  refine ⟨m, hm, hmn, e, fun v => ?_⟩
  rw [chvatalGraph_degree]
  split_ifs
  · exact Nat.le_sub_one_of_lt (hdn v)
  · have h := he (a := e v) (b := Fin.rev ⟨m, by omega⟩) (by
      simp only [Fin.le_def, Fin.val_rev]
      omega)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
    omega
  · have h := he (a := e v) (b := ⟨m - 1, by omega⟩) (by simp only [Fin.le_def]; omega)
    simpa using h.trans hl

/-- **The graphs `C(m, n)` are the obstructions to Chvátal's condition.** A degree function with
values below `n = Fintype.card V` fails Chvátal's condition if and only if, under some bijection
with `Fin n`, it is bounded vertex by vertex by the degrees of some `C(m, n)` with `1 ≤ m` and
`2 * m < n`. -/
theorem not_chvatalCondition_iff_exists_chvatalGraph {d : V → ℕ}
    (hdn : ∀ v, d v < Fintype.card V) :
    ¬ChvatalCondition d ↔ ∃ m, 1 ≤ m ∧ 2 * m < Fintype.card V ∧
      ∃ e : V ≃ Fin (Fintype.card V),
        ∀ v, d v ≤ (chvatalGraph m (Fintype.card V)).degree (e v) := by
  refine ⟨exists_chvatalGraph_of_not_chvatalCondition hdn, ?_⟩
  rintro ⟨m, hm, hmn, e, he⟩ hd
  refine not_chvatalCondition_degree_chvatalGraph hm hmn ?_
  exact (chvatalCondition_comp_equiv e).mp (hd.mono he)

end TauCeti

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Chvátal's majorisation theorem.** Every non-Hamiltonian graph on `n ≥ 3` vertices is
degree-majorised by some `C(m, n)` with `1 ≤ m` and `2 * m < n`: some bijection `e` from its
vertices to `Fin n` has `G.degree v ≤ (chvatalGraph m n).degree (e v)` for every `v`. -/
theorem exists_chvatalGraph_degree_majorizes (hn : 3 ≤ Fintype.card V)
    (hG : ¬G.IsHamiltonian) :
    ∃ m, 1 ≤ m ∧ 2 * m < Fintype.card V ∧ ∃ e : V ≃ Fin (Fintype.card V),
      ∀ v, G.degree v ≤ (chvatalGraph m (Fintype.card V)).degree (e v) :=
  exists_chvatalGraph_of_not_chvatalCondition G.degree_lt_card_verts
    fun h => hG (isHamiltonian_of_chvatalCondition hn h)

end SimpleGraph
