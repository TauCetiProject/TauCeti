/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Data.Fintype.Fin
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Chvatal
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness

/-!
# Chvátal's extremal non-Hamiltonian graphs

For `1 ≤ m` and `2 * m < n`, Chvátal's graph `C(m, n)` on `Fin n` is the join of a complete
graph on the `m` vertices `n - m, …, n - 1` with the disjoint union of the `m` isolated vertices
`0, …, m - 1` and a complete graph on the `n - 2 * m` vertices `m, …, n - m - 1`. Its degrees are
`m` on the first block, `n - m - 1` on the middle block and `n - 1` on the last block.

Deleting the last block leaves `m + 1` components, so `C(m, n)` is not Hamiltonian by the
toughness bound. Conversely, these graphs are the only obstructions to Chvátal's degree condition
up to degree majorisation: a degree function on `n` vertices fails Chvátal's condition exactly
when it is bounded, vertex by vertex under some bijection with `Fin n`, by the degrees of some
`C(m, n)` with `1 ≤ m` and `2 * m < n`. With Chvátal's theorem this shows that every
non-Hamiltonian graph on at least three vertices is degree-majorised by some `C(m, n)`.

## Main definitions

* `TauCeti.chvatalGraph m n`: the graph `C(m, n)` on `Fin n`, in which distinct `i` and `j` are
  adjacent when one of them is at least `n - m` or both are at least `m`.

## Main results

* `TauCeti.chvatalGraph_degree`: the degrees of `C(m, n)`.
* `TauCeti.not_isHamiltonian_chvatalGraph`: `C(m, n)` is not Hamiltonian for `1 ≤ m` and
  `2 * m < n`.
* `TauCeti.not_chvatalCondition_iff_exists_chvatalGraph`: a degree function fails Chvátal's
  condition if and only if it is majorised by the degrees of some `C(m, n)`.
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
  let H := (chvatalGraph m n).induce ((S : Set (Fin n))ᶜ)
  -- The vertices `0, …, m` survive the deletion.
  let w (k : Fin (m + 1)) : ((S : Set (Fin n))ᶜ : Set (Fin n)) :=
    ⟨⟨k, by omega⟩, by simp only [S, Set.mem_compl_iff, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq]; omega⟩
  -- A surviving vertex below `m` has no neighbour in `H`, so it is reachable only from itself.
  have hiso : ∀ k k' : Fin (m + 1), (k : ℕ) < m → H.Reachable (w k) (w k') → k = k' := by
    intro k k' hk hr
    by_contra hkk'
    obtain ⟨x, h⟩ := hr.nonempty_neighborSet_left (by simpa [w, Fin.ext_iff] using hkk')
    have hx := x.property
    simp only [H, SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
      Function.Embedding.subtype_apply, chvatalGraph_adj, w] at h
    simp only [S, Set.mem_compl_iff, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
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

/-- For `1 ≤ m` and `2 * m < n`, the degrees of `C(m, n)` fail Chvátal's condition at the index
`m`: the `m` vertices below `m` have degree `m`, and only the `m` vertices `i` with `n ≤ i + m`
have degree at least `n - m`. -/
theorem not_chvatalCondition_degree_chvatalGraph (hm : 1 ≤ m) (hmn : 2 * m < n) :
    ¬ChvatalCondition fun i => (chvatalGraph m n).degree i := by
  rw [not_chvatalCondition_iff]
  refine ⟨m, hm, by simpa using hmn, ?_, ?_⟩
  · calc m = #{i : Fin n | (i : ℕ) < m} := by rw [Fin.card_filter_val_lt]; omega
      _ ≤ _ := card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        rw [chvatalGraph_degree_of_lt hi (by omega)]
  · calc _ ≤ #{i : Fin n | n ≤ (i : ℕ) + m} := card_le_card fun i hi => by
          simp only [mem_filter, mem_univ, true_and, Fintype.card_fin, chvatalGraph_degree] at hi ⊢
          split_ifs at hi <;> omega
      _ = m := by rw [Fin.card_filter_le_val_add]; omega

variable {V : Type*} [Fintype V]

/-- A degree function with values below `n = Fintype.card V` that fails Chvátal's condition is
majorised by the degrees of some `C(m, n)` with `1 ≤ m` and `2 * m < n`, under some bijection of
the vertices with `Fin n`. -/
theorem exists_chvatalGraph_of_not_chvatalCondition {d : V → ℕ}
    (hdn : ∀ v, d v < Fintype.card V) (hd : ¬ChvatalCondition d) :
    ∃ m, 1 ≤ m ∧ 2 * m < Fintype.card V ∧ ∃ e : V ≃ Fin (Fintype.card V),
      ∀ v, d v ≤ (chvatalGraph m (Fintype.card V)).degree (e v) := by
  obtain ⟨m, hm, hmn, hlo, hhi⟩ := not_chvatalCondition_iff.mp hd
  -- Relabel the vertices by `Fin n` so that `d` becomes the nondecreasing function `g`.
  let e₀ := Fintype.equivFin V
  let σ := Tuple.sort fun i => d (e₀.symm i)
  let e := e₀.trans σ.symm
  let g : Fin (Fintype.card V) → ℕ := fun i => d (e.symm i)
  have hg : Monotone g := Tuple.monotone_sort fun i => d (e₀.symm i)
  have hde (v : V) : d v = g (e v) := by simp [g]
  have hlo' : m ≤ #{i | g i ≤ m} := hlo.trans_eq (card_equiv e (by simp [hde]))
  have hhi' : #{i | Fintype.card V ≤ g i + m} ≤ m :=
    (card_equiv e (by simp [hde])).symm.trans_le hhi
  refine ⟨m, hm, hmn, e, fun v => ?_⟩
  rw [hde v, chvatalGraph_degree]
  split_ifs with h₁ h₂
  · have := hdn v
    rw [hde v] at this
    omega
  · -- At least `n - m` values of `g` are below `n - m`, and `g` is nondecreasing.
    have hsum := card_filter_add_card_filter_not (s := univ)
      (fun i : Fin (Fintype.card V) => g i < Fintype.card V - m)
    have hcompl : (univ.filter fun i => ¬g i < Fintype.card V - m) =
        univ.filter fun i => Fintype.card V ≤ g i + m := filter_congr fun i _ => by omega
    rw [hcompl, card_univ, Fintype.card_fin] at hsum
    have := (Tuple.lt_card_lt_iff_apply_lt_of_monotone hg (j := e v)
      (a := Fintype.card V - m)).mp (by omega)
    omega
  · exact (Tuple.lt_card_le_iff_apply_le_of_monotone hg).mp (by omega)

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
