/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
public import TauCeti.Combinatorics.PermutationTriple.ComputedInvariants
public import TauCeti.Combinatorics.PermutationTriple.Decidable

/-!
# Counting planar maps by evaluation

Through the identity numbering, the planar combinatorial maps on `Fin n` are the permutation triples
of degree `n` whose second component is a perfect matching and that are connected of Euler
characteristic `2`. These conditions are decidable, so for a given small `n` the number of planar
maps on `Fin n`, and the total number of their vertices, are found by evaluation.

The same evaluation counts the planar maps with a further property that is decidable on their
permutation triples.

## Main statements

* `TauCeti.CombinatorialMap.natCard_isPlanar`: the number of planar maps on `Fin n`, as the
  cardinality of a decidable finset of permutation triples.
* `TauCeti.CombinatorialMap.natCard_isPlanar_and`: the number of planar maps on `Fin n` with a
  property that is read on their permutation triples.
* `TauCeti.CombinatorialMap.natCard_sigma_vertex_isPlanar`: the number of pairs of a planar map on
  `Fin n` and one of its vertices, as a sum over the same finset.
-/

open Equiv Finset

public section

namespace TauCeti

namespace CombinatorialMap

/-- The planar maps on `Fin n` are the permutation triples of degree `n` whose second component is a
perfect matching and that are connected of Euler characteristic `2`. -/
def isPlanarEquiv (n : ℕ) : {M : CombinatorialMap (Fin n) // M.IsPlanar} ≃
    {t : PermutationTriple n // IsPerfectMatching t.σ1 ∧ t.IsConnected ∧
      t.computedEulerChar = 2} :=
  ((equivMapTriple (Equiv.refl (Fin n))).subtypeEquiv fun M ↦ by
    rw [equivMapTriple_apply_coe, isConnected_toPermutationTriple_iff,
      PermutationTriple.computedEulerChar_eq, eulerChar_toPermutationTriple, isPlanar_iff]).trans <|
  (Equiv.subtypeSubtypeEquivSubtypeInter PermutationTriple.IsMapTriple fun t ↦
    t.IsConnected ∧ t.computedEulerChar = 2).trans <|
  Equiv.subtypeEquivRight fun _ ↦ by rw [PermutationTriple.isMapTriple_iff]

/-- A planar map is sent to its permutation triple through the identity numbering. -/
@[simp]
theorem coe_isPlanarEquiv_apply {n : ℕ} (M : {M : CombinatorialMap (Fin n) // M.IsPlanar}) :
    (isPlanarEquiv n M : PermutationTriple n) = M.val.toPermutationTriple (Equiv.refl _) := by
  simp [isPlanarEquiv]

/-- The number of planar maps on `Fin n`, as the cardinality of a decidable finset of permutation
triples. -/
theorem natCard_isPlanar (n : ℕ) :
    Nat.card {M : CombinatorialMap (Fin n) // M.IsPlanar} =
      #{t : PermutationTriple n | IsPerfectMatching t.σ1 ∧ t.IsConnected ∧
        t.computedEulerChar = 2} := by
  rw [Nat.card_congr (isPlanarEquiv n), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of planar maps on `Fin n` with a property `P`, as the cardinality of a finset of
permutation triples, when `P` is read on the permutation triple of a map as a decidable property
`Q`. -/
theorem natCard_isPlanar_and {n : ℕ} {P : CombinatorialMap (Fin n) → Prop}
    {Q : PermutationTriple n → Prop} [DecidablePred Q]
    (h : ∀ M, M.IsPlanar → (P M ↔ Q (M.toPermutationTriple (Equiv.refl _)))) :
    Nat.card {M : CombinatorialMap (Fin n) // M.IsPlanar ∧ P M} =
      #{t : PermutationTriple n | Q t ∧ IsPerfectMatching t.σ1 ∧ t.IsConnected ∧
        t.computedEulerChar = 2} := by
  let e := (Equiv.subtypeSubtypeEquivSubtypeInter _ P).symm.trans <|
    ((isPlanarEquiv n).subtypeEquiv (q := fun t ↦ Q t.val) fun M ↦ by
      rw [coe_isPlanarEquiv_apply, h _ M.property]).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ Q)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [and_comm]

/-- The number of pairs of a planar map on `Fin n` and one of its vertices, as a sum over a
decidable finset of permutation triples. -/
theorem natCard_sigma_vertex_isPlanar (n : ℕ) :
    Nat.card (Σ M : {M : CombinatorialMap (Fin n) // M.IsPlanar}, M.val.Vertex) =
      ∑ t : PermutationTriple n with IsPerfectMatching t.σ1 ∧ t.IsConnected ∧
        t.computedEulerChar = 2, t.computedCycleCounts.1 := by
  have := Fintype.ofFinite {M : CombinatorialMap (Fin n) // M.IsPlanar}
  rw [Nat.card_sigma, ← sum_subtype_eq_sum_filter, subtype_univ]
  refine Fintype.sum_equiv (isPlanarEquiv n) _ _ fun M ↦ ?_
  rw [natCard_vertex, coe_isPlanarEquiv_apply, PermutationTriple.computedCycleCounts_eq,
    PermutationTriple.cycleCounts_σ0, orbitCount_toPermutationTriple_σ0]

end CombinatorialMap

end TauCeti
