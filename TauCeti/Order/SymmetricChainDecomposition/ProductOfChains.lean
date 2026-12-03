/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Hook
public import TauCeti.Order.SymmetricChainDecomposition.Sperner
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin

/-!
# The de Bruijn–Tengbergen–Kruyswijk decomposition of a product of chains

For `t : ι → ℕ`, the product of chains `(i : ι) → Fin (t i + 1)`, ordered pointwise and graded by
the coordinate sum `∑ i, (x i : ℕ)`, has a symmetric chain decomposition of total rank
`∑ i, t i`. For `ι = Fin n` it is given by an explicit construction of de Bruijn, van Ebbenhorst
Tengbergen and Kruyswijk, by induction on `n`: the decomposition of the first `n` coordinates is
multiplied by the chain of the last coordinate, each of its parts being cut into hooks
(`Finpartition.hookDecomposition`). For a general finite index type the decomposition is
transported along an enumeration of `ι`.

With the consequences of a symmetric chain decomposition, this gives the theorem of de Bruijn,
van Ebbenhorst Tengbergen and Kruyswijk: no antichain of a product of chains is larger than its
middle level `{x | ∑ i, (x i : ℕ) = (∑ i, t i) / 2}`. The rank numbers of the product are moreover
symmetric and unimodal, and the product has the strong Sperner property.

## Main definitions

* `TauCeti.deBruijnTengbergenKruyswijk n t`: the de Bruijn–Tengbergen–Kruyswijk decomposition of
  `(i : Fin n) → Fin (t i + 1)`.

## Main results

* `TauCeti.isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk`: it is a symmetric chain
  decomposition of total rank `∑ i, t i`.
* `TauCeti.exists_isSymmetricChainDecomposition_piFin`: a product of chains over any finite index
  type has a symmetric chain decomposition of total rank `∑ i, t i`.
* `TauCeti.card_le_of_isAntichain_piFin`: the Sperner property of a product of chains.
* `TauCeti.card_filter_sum_eq_sub_piFin`, `TauCeti.monotoneOn_card_filter_sum_eq_piFin` and
  `TauCeti.antitoneOn_card_filter_sum_eq_piFin`: symmetry and unimodality of its rank numbers.
* `TauCeti.card_le_sum_of_forall_isChain_piFin`: its strong Sperner property.

## References

* N. G. de Bruijn, C. van Ebbenhorst Tengbergen, D. Kruyswijk, *On the set of divisors of a
  number*, Nieuw Arch. Wiskunde (2) 23 (1951), 191–193.
* I. Anderson, *Combinatorics of Finite Sets*, Oxford University Press, 1987, Chapter 3.
-/

public section

open Finset

namespace TauCeti

/-- The order isomorphism between a product of `n + 1` chains and the product of its first `n`
factors with its last factor. -/
private def snocIso {n : ℕ} (t : Fin (n + 1) → ℕ) :
    ((i : Fin (n + 1)) → Fin (t i + 1)) ≃o
      ((i : Fin n) → Fin (t i.castSucc + 1)) × Fin (t (Fin.last n) + 1) :=
  (OrderIso.prodComm.trans (Fin.snocOrderIso fun i ↦ Fin (t i + 1))).symm

/-- `snocIso t` splits a point into its first `n` coordinates and its last coordinate. -/
private theorem snocIso_apply {n : ℕ} {t : Fin (n + 1) → ℕ}
    (x : (i : Fin (n + 1)) → Fin (t i + 1)) : snocIso t x = (Fin.init x, x (Fin.last n)) :=
  (rfl)

/-- Splitting off the last coordinate preserves the coordinate-sum grade. -/
private theorem grade_snocIso {n : ℕ} {t : Fin (n + 1) → ℕ}
    (x : (i : Fin (n + 1)) → Fin (t i + 1)) : grade ℕ (snocIso t x) = grade ℕ x := by
  simp only [snocIso_apply, Prod.grade_eq_add, Pi.grade_eq_sum, Fin.grade_eq_val, Fin.init,
    Fin.sum_univ_castSucc]

/-- The *de Bruijn–Tengbergen–Kruyswijk decomposition* of the product of chains
`(i : Fin n) → Fin (t i + 1)`. It is defined by induction on `n`: for `n = 0` the product is a
point; for `n + 1`, each part of the decomposition of the first `n` coordinates is multiplied by
the chain `Fin (t (Fin.last n) + 1)` of the last coordinate and cut into hooks
(`Finpartition.hookDecomposition`). -/
def deBruijnTengbergenKruyswijk :
    (n : ℕ) → (t : Fin n → ℕ) → Finpartition (univ : Finset ((i : Fin n) → Fin (t i + 1)))
  | 0, _ => Finpartition.indiscrete univ_nonempty.ne_empty
  | n + 1, t =>
    (((deBruijnTengbergenKruyswijk n fun i ↦ t i.castSucc).hookDecomposition
      (t (Fin.last n))).copy (image_univ_equiv (snocIso t).toEquiv).symm).comap
        (snocIso t).toEquiv

/-- **de Bruijn–Tengbergen–Kruyswijk.** The de Bruijn–Tengbergen–Kruyswijk decomposition of
`(i : Fin n) → Fin (t i + 1)` is a symmetric chain decomposition of total rank `∑ i, t i`. -/
theorem isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk :
    (n : ℕ) → (t : Fin n → ℕ) →
      (deBruijnTengbergenKruyswijk n t).IsSymmetricChainDecomposition (∑ i, t i)
  | 0, t => by
    -- The product of no chains is a point: its only part is a chain of grade `0`.
    rw [Finpartition.isSymmetricChainDecomposition_iff]
    intro c hc
    rw [deBruijnTengbergenKruyswijk, Finpartition.indiscrete_parts, mem_singleton] at hc
    subst hc
    refine ⟨Set.Subsingleton.isChain fun x _ y _ ↦ Subsingleton.elim x y, 0, ?_⟩
    rw [univ_unique, image_singleton, Fintype.sum_empty]
    simp [Pi.grade_eq_sum]
  | n + 1, t => by
    rw [deBruijnTengbergenKruyswijk, Fin.sum_univ_castSucc]
    exact ((isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk n
      fun i ↦ t i.castSucc).hookDecomposition _).comap_orderIso (snocIso t) grade_snocIso

/-- A product of chains `(i : ι) → Fin (t i + 1)` over a finite index type has a symmetric chain
decomposition of total rank `∑ i, t i`: the de Bruijn–Tengbergen–Kruyswijk decomposition,
transported along an enumeration of `ι`. -/
theorem exists_isSymmetricChainDecomposition_piFin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℕ) : ∃ P : Finpartition (univ : Finset ((i : ι) → Fin (t i + 1))),
      P.IsSymmetricChainDecomposition (∑ i, t i) := by
  let e := Fintype.equivFin ι
  -- Reindexing the coordinates along `e` is a grade-preserving order isomorphism.
  let f : ((i : ι) → Fin (t i + 1)) ≃o ((j : Fin (Fintype.card ι)) → Fin (t (e.symm j) + 1)) :=
    { Equiv.piCongrLeft' (fun i ↦ Fin (t i + 1)) e with
      map_rel_iff' := by
        intro x y
        simp only [Equiv.piCongrLeft'_apply, Pi.le_def]
        exact (e.symm.surjective.forall (p := fun i ↦ x i ≤ y i)).symm }
  have hf (x : (i : ι) → Fin (t i + 1)) : grade ℕ (f x) = grade ℕ x := by
    simp only [Pi.grade_eq_sum, Fin.grade_eq_val]
    exact e.symm.sum_comp fun i ↦ (x i : ℕ)
  rw [← e.symm.sum_comp t]
  exact ⟨_, (isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk _ _).comap_orderIso f hf⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℕ}

/-- The size of level `k` of a product of chains, for its natural grade, is the number of points
whose coordinates sum to `k`. -/
private theorem card_filter_grade_eq_piFin (k : ℕ) :
    #{x : (i : ι) → Fin (t i + 1) | grade ℕ x = k} =
      #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k} :=
  congrArg card <| filter_congr fun x _ ↦ by rw [Pi.grade_eq_sum]; simp only [Fin.grade_eq_val]

/-- **Sperner property of a product of chains** (de Bruijn–Tengbergen–Kruyswijk). An antichain of
`(i : ι) → Fin (t i + 1)` has at most as many elements as the middle level
`{x | ∑ i, (x i : ℕ) = (∑ i, t i) / 2}`. -/
theorem card_le_of_isAntichain_piFin {s : Finset ((i : ι) → Fin (t i + 1))}
    (hs : IsAntichain (· ≤ ·) (s : Set ((i : ι) → Fin (t i + 1)))) :
    #s ≤ #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = (∑ i, t i) / 2} := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [card_filter_grade_eq_piFin] using hP.card_le_of_isAntichain hs

/-- **Symmetry of the rank numbers of a product of chains.** For `k ≤ ∑ i, t i`, the levels `k`
and `∑ i, t i - k` of `(i : ι) → Fin (t i + 1)` have the same size. -/
theorem card_filter_sum_eq_sub_piFin {k : ℕ} (hk : k ≤ ∑ i, t i) :
    #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = ∑ i, t i - k} =
      #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k} := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [card_filter_grade_eq_piFin] using hP.card_filter_grade_eq_sub hk

/-- **Unimodality of the rank numbers of a product of chains, lower half.** The size of level `k`
of `(i : ι) → Fin (t i + 1)` is monotone in `k` for `k ≤ (∑ i, t i) / 2`. -/
theorem monotoneOn_card_filter_sum_eq_piFin :
    MonotoneOn (fun k ↦ #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k})
      (Set.Iic ((∑ i, t i) / 2)) := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [card_filter_grade_eq_piFin] using hP.monotoneOn_card_filter_grade_eq

/-- **Unimodality of the rank numbers of a product of chains, upper half.** The size of level `k`
of `(i : ι) → Fin (t i + 1)` is antitone in `k` for `k ≥ (∑ i, t i) / 2`. -/
theorem antitoneOn_card_filter_sum_eq_piFin :
    AntitoneOn (fun k ↦ #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k})
      (Set.Ici ((∑ i, t i) / 2)) := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [card_filter_grade_eq_piFin] using hP.antitoneOn_card_filter_grade_eq

/-- **Strong Sperner property of a product of chains.** A set `s` of `(i : ι) → Fin (t i + 1)`
containing no chain of `k + 1` elements has at most
`∑ j ∈ Icc 1 k, #{x | ∑ i, (x i : ℕ) = (∑ i, t i + 1 - j) / 2}` elements, the total size of the
`k` largest levels when `k ≤ ∑ i, t i + 1`. -/
theorem card_le_sum_of_forall_isChain_piFin {s : Finset ((i : ι) → Fin (t i + 1))} {k : ℕ}
    (hs : ∀ u ⊆ s, IsChain (· ≤ ·) (u : Set ((i : ι) → Fin (t i + 1))) → #u ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k,
      #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = (∑ i, t i + 1 - j) / 2} := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [card_filter_grade_eq_piFin] using hP.card_le_sum_of_forall_isChain hs

end TauCeti
