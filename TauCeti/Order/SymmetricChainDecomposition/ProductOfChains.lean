/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Hook
public import TauCeti.Order.SymmetricChainDecomposition.Sperner
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Order.Peck.Basic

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
* `TauCeti.card_le_of_isAntichain_piFin_of_forall_mem_uIcc`: the bound for an antichain by a level
  at least as central as each of its elements.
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
    (x : (i : Fin (n + 1)) → Fin (t i + 1)) : snocIso t x = (Fin.init x, x (Fin.last n)) := by
  simp [snocIso, Fin.snocOrderIso]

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

/-- The decomposition of a product with no factors is the one-part partition. -/
@[simp] theorem deBruijnTengbergenKruyswijk_zero (t : Fin 0 → ℕ) :
    deBruijnTengbergenKruyswijk 0 t = Finpartition.indiscrete univ_nonempty.ne_empty :=
  (rfl)

/-- Two points of a product with `n + 1` factors share a part exactly when splitting off their
last coordinates puts them in the same hook over the decomposition of the first `n` factors. -/
@[simp] theorem mem_part_deBruijnTengbergenKruyswijk_succ {n : ℕ} {t : Fin (n + 1) → ℕ}
    {x y : (i : Fin (n + 1)) → Fin (t i + 1)} :
    y ∈ (deBruijnTengbergenKruyswijk (n + 1) t).part x ↔
      (Fin.init y, y (Fin.last n)) ∈
        ((deBruijnTengbergenKruyswijk n fun i ↦ t i.castSucc).hookDecomposition
          (t (Fin.last n))).part (Fin.init x, x (Fin.last n)) := by
  rw [deBruijnTengbergenKruyswijk, Finpartition.part_comap_copy_equiv, mem_map_equiv]
  simp only [Equiv.symm_symm, OrderIso.coe_toEquiv, snocIso_apply]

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
      fun i ↦ t i.castSucc).hookDecomposition _).comap_orderIso (snocIso t) fun x ↦ by
        simp only [snocIso_apply, Prod.grade_eq_add, Pi.grade_eq_init_add_last x]

/-- Splitting off the last coordinate, the size of its hook is the size of the original
part plus the last chain's rank, less twice the hook index. -/
theorem card_part_deBruijnTengbergenKruyswijk_succ {n : ℕ} {t : Fin (n + 1) → ℕ}
    (x : (i : Fin (n + 1)) → Fin (t i + 1)) :
    #((deBruijnTengbergenKruyswijk (n + 1) t).part x) +
        2 * (deBruijnTengbergenKruyswijk n fun i ↦ t i.castSucc).hookIndex
          (Fin.init x, x (Fin.last n)) =
      #((deBruijnTengbergenKruyswijk n fun i ↦ t i.castSucc).part (Fin.init x)) +
        t (Fin.last n) := by
  rw [deBruijnTengbergenKruyswijk, Finpartition.part_comap_copy_equiv, card_map]
  simp only [OrderIso.coe_toEquiv, snocIso_apply]
  exact (isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk n fun i ↦ t i.castSucc)
    |>.card_part_hookDecomposition (x (Fin.last n))

/-- A product of chains `(i : ι) → Fin (t i + 1)` over a finite index type has a symmetric chain
decomposition of total rank `∑ i, t i`: the de Bruijn–Tengbergen–Kruyswijk decomposition,
transported along an enumeration of `ι`. -/
theorem exists_isSymmetricChainDecomposition_piFin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → ℕ) : ∃ P : Finpartition (univ : Finset ((i : ι) → Fin (t i + 1))),
      P.IsSymmetricChainDecomposition (∑ i, t i) := by
  let e := Fintype.equivFin ι
  rw [← e.symm.sum_comp t]
  exact ⟨_, (isSymmetricChainDecomposition_deBruijnTengbergenKruyswijk _ _).comap_orderIso
    (OrderIso.piCongrLeft' (fun i ↦ Fin (t i + 1)) e) (Pi.grade_piCongrLeft' e)⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι → ℕ}

/-- **Sperner property of a product of chains** (de Bruijn–Tengbergen–Kruyswijk). An antichain of
`(i : ι) → Fin (t i + 1)` has at most as many elements as the middle level
`{x | ∑ i, (x i : ℕ) = (∑ i, t i) / 2}`. -/
theorem card_le_of_isAntichain_piFin {s : Finset ((i : ι) → Fin (t i + 1))}
    (hs : IsAntichain (· ≤ ·) (s : Set ((i : ι) → Fin (t i + 1)))) :
    #s ≤ #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = (∑ i, t i) / 2} := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [grade_piFin] using hP.isPeck.card_le_of_isAntichain hs

/-- An antichain of `(i : ι) → Fin (t i + 1)` has at most as many elements as any level `k` that is
at least as central as each of its elements, in the sense that `k` lies between `∑ i, x i` and
`∑ i, t i - ∑ i, x i` for every element `x`. -/
theorem card_le_of_isAntichain_piFin_of_forall_mem_uIcc {s : Finset ((i : ι) → Fin (t i + 1))}
    {k : ℕ} (hs : IsAntichain (· ≤ ·) (s : Set ((i : ι) → Fin (t i + 1))))
    (hk : ∀ x ∈ s, k ∈ uIcc (∑ i, (x i : ℕ)) (∑ i, t i - ∑ i, (x i : ℕ))) :
    #s ≤ #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k} := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [grade_piFin] using
    hP.card_le_of_isAntichain_of_forall_mem_uIcc hs (by simpa only [grade_piFin] using hk)

/-- **Symmetry of the rank numbers of a product of chains.** For `k ≤ ∑ i, t i`, the levels `k`
and `∑ i, t i - k` of `(i : ι) → Fin (t i + 1)` have the same size. -/
theorem card_filter_sum_eq_sub_piFin {k : ℕ} (hk : k ≤ ∑ i, t i) :
    #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = ∑ i, t i - k} =
      #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k} := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [grade_piFin] using hP.card_filter_grade_eq_sub hk

/-- **Unimodality of the rank numbers of a product of chains, lower half.** The size of level `k`
of `(i : ι) → Fin (t i + 1)` is monotone in `k` for `k ≤ (∑ i, t i) / 2`. -/
theorem monotoneOn_card_filter_sum_eq_piFin :
    MonotoneOn (fun k ↦ #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k})
      (Set.Iic ((∑ i, t i) / 2)) := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [grade_piFin] using hP.monotoneOn_card_filter_grade_eq

/-- **Unimodality of the rank numbers of a product of chains, upper half.** The size of level `k`
of `(i : ι) → Fin (t i + 1)` is antitone in `k` for `k ≥ (∑ i, t i) / 2`. -/
theorem antitoneOn_card_filter_sum_eq_piFin :
    AntitoneOn (fun k ↦ #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = k})
      (Set.Ici ((∑ i, t i) / 2)) := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [grade_piFin] using hP.isPeck.antitoneOn_card_filter_grade_eq

/-- **Strong Sperner property of a product of chains.** A set `s` of `(i : ι) → Fin (t i + 1)`
containing no chain of `k + 1` elements has at most
`∑ j ∈ Icc 1 k, #{x | ∑ i, (x i : ℕ) = (∑ i, t i + 1 - j) / 2}` elements, the total size of the
`k` largest levels when `k ≤ ∑ i, t i + 1`. -/
theorem card_le_sum_of_forall_isChain_piFin {s : Finset ((i : ι) → Fin (t i + 1))} {k : ℕ}
    (hs : ∀ u ⊆ s, IsChain (· ≤ ·) (u : Set ((i : ι) → Fin (t i + 1))) → #u ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k,
      #{x : (i : ι) → Fin (t i + 1) | ∑ i, (x i : ℕ) = (∑ i, t i + 1 - j) / 2} := by
  obtain ⟨P, hP⟩ := exists_isSymmetricChainDecomposition_piFin t
  simpa only [grade_piFin] using hP.card_le_sum_of_forall_isChain hs

end TauCeti
