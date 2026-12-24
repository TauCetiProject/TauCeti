/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Codimension-one faces of combinatorial manifolds

In a combinatorial `n`-manifold `K`, the link of a face `σ` with `n` vertices is a combinatorial
`0`-sphere or `0`-ball, that is, two vertices or one vertex. The vertices of `link K σ` correspond
to the faces of `K` with `n + 1` vertices that contain `σ`
(`PreAbstractSimplicialComplex.ncard_setOf_singleton_mem_link`). Hence such a face lies in exactly
two top-dimensional faces when it is not on the boundary, and in exactly one when it is.

Counting incidences between the faces with `n` and with `n + 1` vertices then shows that a
combinatorial `n`-manifold with void boundary, `n ≥ 1`, satisfies
`2 · #{faces with n vertices} = (n + 1) · #{faces with n + 1 vertices}`. For a closed
combinatorial surface this is `2E = 3F`.

## Main results

* `PreAbstractSimplicialComplex.IsCombinatorialManifold.ncard_cofaces_eq_two`: a face with `n`
  vertices off the boundary lies in exactly two faces with `n + 1` vertices.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.ncard_cofaces_eq_one`: a face with `n`
  vertices on the boundary lies in exactly one face with `n + 1` vertices.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.two_mul_ncard_eq_mul_ncard`: the
  incidence count for combinatorial manifolds with void boundary.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.two_mul_ncard_edges_eq`: its surface
  case `2E = 3F`.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.even_ncard_top_faces`: in positive even
  dimension the number of top-dimensional faces is even.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Section 2.1.2,
  Definition 2.13 (the link of a simplex; in the hollow tetrahedron the link of an edge consists
  of the two vertices not on it).
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {n : ℕ}

/-- The vertices of the boundary of an edge are its two endpoints. -/
private theorem setOf_singleton_mem_simplexBoundary_pair {v w : ι} (hvw : v ≠ w) :
    {x | ({x} : Finset ι) ∈ simplexBoundary {v, w}} = {v, w} := by
  ext x
  rw [Set.mem_ofPred_eq, ← mem_faces, faces_simplexBoundary_pair hvw]
  simp

/-- In a combinatorial `n`-manifold, a face with `n` vertices that is not on the boundary is a
face of exactly two faces with `n + 1` vertices. -/
theorem IsCombinatorialManifold.ncard_cofaces_eq_two (hK : IsCombinatorialManifold K n)
    (hσ : σ ∈ K) (hcard : σ.card = n) (hb : σ ∉ manifoldBoundary K) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 2 := by
  have hs := (hK.notMem_manifoldBoundary_iff hσ hcard.le).mp hb
  rw [hcard, Nat.sub_self] at hs
  obtain ⟨v, w, hvw, hlink⟩ := isCombinatorialSphere_zero_iff.mp hs
  rw [← hcard, ← ncard_setOf_singleton_mem_link, hlink,
    setOf_singleton_mem_simplexBoundary_pair hvw, Set.ncard_pair hvw]

/-- In a combinatorial `n`-manifold, a face with `n` vertices on the boundary is a face of exactly
one face with `n + 1` vertices. -/
theorem IsCombinatorialManifold.ncard_cofaces_eq_one (hK : IsCombinatorialManifold K n)
    (hcard : σ.card = n) (hb : σ ∈ manifoldBoundary K) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 1 := by
  have hball := (hK.mem_manifoldBoundary_iff.mp hb).2
  rw [hcard, Nat.sub_self] at hball
  obtain ⟨u, hlink⟩ := isCombinatorialBall_zero_iff.mp hball
  have hverts : {x | ({x} : Finset ι) ∈ simplex {u}} = {u} := by
    ext x
    simp only [Set.mem_ofPred_eq, singleton_mem_simplex, Finset.mem_singleton,
      Set.mem_singleton_iff]
  rw [← hcard, ← ncard_setOf_singleton_mem_link, hlink, hverts, Set.ncard_singleton]

/-- In a combinatorial `n`-manifold with void boundary, `n ≥ 1`, the faces with `n` vertices are
finite exactly when the faces with `n + 1` vertices are: every face of the first kind lies in one
of the second kind, and every face of the second kind contains one of the first kind and has only
finitely many subsets. -/
private theorem IsCombinatorialManifold.finite_setOf_card_iff (hK : IsCombinatorialManifold K n)
    (hb : manifoldBoundary K = ⊥) (hn : 0 < n) :
    {σ | σ ∈ K ∧ σ.card = n}.Finite ↔ {τ | τ ∈ K ∧ τ.card = n + 1}.Finite := by
  have htwo : ∀ σ ∈ {σ | σ ∈ K ∧ σ.card = n},
      {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 2 := fun σ hσ =>
    hK.ncard_cofaces_eq_two hσ.1 hσ.2 (by rw [hb]; exact notMem_bot)
  constructor
  · intro hS
    refine (hS.biUnion (t := fun σ => {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}) fun σ hσ =>
      Set.finite_of_ncard_pos (s := {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1})
        (by rw [htwo σ hσ]; omega)).subset ?_
    rintro τ ⟨hτ, hτc⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
    have herase : (τ.erase v).card = n := by rw [Finset.card_erase_of_mem hv]; omega
    exact Set.mem_biUnion (x := τ.erase v)
      ⟨(K.isRelLowerSet_faces hτ).2 (Finset.erase_subset v τ)
        (Finset.card_pos.mp (by omega)), herase⟩
      ⟨hτ, Finset.erase_subset v τ, hτc⟩
  · intro hT
    refine (hT.biUnion fun τ _ => (τ.powerset : Set (Finset ι)).toFinite).subset ?_
    intro σ hσ
    obtain ⟨τ, hτ, hστ, hτc⟩ := Set.nonempty_of_ncard_ne_zero (s :=
      {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}) (by rw [htwo σ hσ]; omega)
    exact Set.mem_biUnion (x := τ) ⟨hτ, hτc⟩ (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hστ))

/-- In a combinatorial `n`-manifold with void boundary, `n ≥ 1`, each face with `n` vertices lies
in two faces with `n + 1` vertices and each of those has `n + 1` faces with `n` vertices, so
`2 · #{faces with n vertices} = (n + 1) · #{faces with n + 1 vertices}`. For a closed
combinatorial surface this is `2E = 3F`. Both counts are the junk value `0` when infinite. -/
theorem IsCombinatorialManifold.two_mul_ncard_eq_mul_ncard (hK : IsCombinatorialManifold K n)
    (hb : manifoldBoundary K = ⊥) (hn : 0 < n) :
    2 * {σ | σ ∈ K ∧ σ.card = n}.ncard = (n + 1) * {τ | τ ∈ K ∧ τ.card = n + 1}.ncard := by
  by_cases hS : {σ | σ ∈ K ∧ σ.card = n}.Finite
  · have hT := (hK.finite_setOf_card_iff hb hn).mp hS
    rw [Set.ncard_eq_toFinset_card _ hS, Set.ncard_eq_toFinset_card _ hT]
    have hcount : hS.toFinset.card * 2 = hT.toFinset.card * (n + 1) := by
      apply Finset.card_mul_eq_card_mul (r := fun σ τ : Finset ι => σ ⊆ τ)
      · intro σ hσ
        obtain ⟨hσK, hσc⟩ := hS.mem_toFinset.mp hσ
        rw [← hK.ncard_cofaces_eq_two hσK hσc (by rw [hb]; exact notMem_bot),
          ← Set.ncard_coe_finset]
        congr 1
        ext τ
        simp only [Finset.mem_coe, Finset.mem_bipartiteAbove,
          Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        tauto
      · intro τ hτ
        obtain ⟨hτK, hτc⟩ := hT.mem_toFinset.mp hτ
        have hbelow : hS.toFinset.bipartiteBelow (fun σ τ : Finset ι => σ ⊆ τ) τ =
            τ.powersetCard n := by
          ext σ
          simp only [Finset.mem_bipartiteBelow, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨-, hσc⟩, hστ⟩
            exact ⟨hστ, hσc⟩
          · rintro ⟨hστ, hσc⟩
            exact ⟨⟨(K.isRelLowerSet_faces hτK).2 hστ (Finset.card_pos.mp (by omega)), hσc⟩,
              hστ⟩
        rw [hbelow, Finset.card_powersetCard, hτc, Nat.choose_succ_self_right]
    exact (mul_comm _ _).trans (hcount.trans (mul_comm _ _))
  · have hT : ¬{τ | τ ∈ K ∧ τ.card = n + 1}.Finite := fun hT =>
      hS ((hK.finite_setOf_card_iff hb hn).mpr hT)
    simp [Set.Infinite.ncard hS, Set.Infinite.ncard hT]

/-- A closed combinatorial surface satisfies `2E = 3F`: twice its number of edges is three times
its number of triangles. -/
theorem IsCombinatorialManifold.two_mul_ncard_edges_eq
    (hK : IsCombinatorialManifold K 2) (hb : manifoldBoundary K = ⊥) :
    2 * {σ | σ ∈ K ∧ σ.card = 2}.ncard = 3 * {τ | τ ∈ K ∧ τ.card = 3}.ncard :=
  hK.two_mul_ncard_eq_mul_ncard hb two_pos

/-- A combinatorial manifold of positive even dimension `n` with void boundary has an even number
of faces with `n + 1` vertices; for instance a closed combinatorial surface has an even number of
triangles. -/
theorem IsCombinatorialManifold.even_ncard_top_faces (hK : IsCombinatorialManifold K n)
    (hb : manifoldBoundary K = ⊥) (hn : 0 < n) (hev : Even n) :
    Even {τ | τ ∈ K ∧ τ.card = n + 1}.ncard := by
  rw [even_iff_two_dvd]
  have hdvd : 2 ∣ (n + 1) * {τ | τ ∈ K ∧ τ.card = n + 1}.ncard :=
    ⟨_, (hK.two_mul_ncard_eq_mul_ncard hb hn).symm⟩
  exact (Nat.coprime_two_left.mpr hev.add_one).dvd_mul_left.mp hdvd

/-- In a combinatorial `n`-manifold, `n ≥ 1`, with finitely many faces with `n` vertices, each such
face lies in two faces with `n + 1` vertices, or in one when it is on the boundary, so
`2 · #{faces with n vertices} = (n + 1) · #{faces with n + 1 vertices} + #{boundary faces with n
vertices}`. Finiteness is needed: a triangulated half-infinite cylinder has infinitely many edges
and triangles but finitely many boundary edges. -/
theorem IsCombinatorialManifold.two_mul_ncard_eq_mul_ncard_add_ncard_manifoldBoundary
    (hK : IsCombinatorialManifold K n) (hn : 0 < n) (hS : {σ | σ ∈ K ∧ σ.card = n}.Finite) :
    2 * {σ | σ ∈ K ∧ σ.card = n}.ncard = (n + 1) * {τ | τ ∈ K ∧ τ.card = n + 1}.ncard +
      {σ | σ ∈ manifoldBoundary K ∧ σ.card = n}.ncard := by
  classical
  have hcof : ∀ σ ∈ {σ | σ ∈ K ∧ σ.card = n},
      {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard =
        if σ ∈ manifoldBoundary K then 1 else 2 := fun σ hσ => by
    split_ifs with hb
    · exact hK.ncard_cofaces_eq_one hσ.2 hb
    · exact hK.ncard_cofaces_eq_two hσ.1 hσ.2 hb
  have hT : {τ | τ ∈ K ∧ τ.card = n + 1}.Finite := by
    refine (hS.biUnion (t := fun σ => {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}) fun σ hσ =>
      Set.finite_of_ncard_pos (s := {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1})
        (by rw [hcof σ hσ]; split_ifs <;> omega)).subset ?_
    rintro τ ⟨hτ, hτc⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
    have herase : (τ.erase v).card = n := by rw [Finset.card_erase_of_mem hv]; omega
    exact Set.mem_biUnion (x := τ.erase v)
      ⟨(K.isRelLowerSet_faces hτ).2 (Finset.erase_subset v τ)
        (Finset.card_pos.mp (by omega)), herase⟩
      ⟨hτ, Finset.erase_subset v τ, hτc⟩
  have hB : {σ | σ ∈ manifoldBoundary K ∧ σ.card = n} =
      ↑(hS.toFinset.filter (· ∈ manifoldBoundary K)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨⟨manifoldBoundary_le h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [hB, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ hS, Set.ncard_eq_toFinset_card _ hT]
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun σ τ : Finset ι => σ ⊆ τ) (s := hS.toFinset) (t := hT.toFinset)
  have habove : ∀ σ ∈ hS.toFinset, #(hT.toFinset.bipartiteAbove (fun σ τ => σ ⊆ τ) σ) +
      (if σ ∈ manifoldBoundary K then 1 else 0) = 2 := by
    intro σ hσ
    have hσ' := hS.mem_toFinset.mp hσ
    rw [← Set.ncard_coe_finset]
    have hset : (↑(hT.toFinset.bipartiteAbove (fun σ τ : Finset ι => σ ⊆ τ) σ) :
        Set (Finset ι)) = {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1} := by
      ext τ
      simp only [Finset.mem_coe, Finset.mem_bipartiteAbove, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      tauto
    rw [hset, hcof σ hσ']
    split_ifs <;> rfl
  have hbelow : ∀ τ ∈ hT.toFinset,
      #(hS.toFinset.bipartiteBelow (fun σ τ : Finset ι => σ ⊆ τ) τ) = n + 1 := by
    intro τ hτ
    obtain ⟨hτK, hτc⟩ := hT.mem_toFinset.mp hτ
    have : hS.toFinset.bipartiteBelow (fun σ τ : Finset ι => σ ⊆ τ) τ = τ.powersetCard n := by
      ext σ
      simp only [Finset.mem_bipartiteBelow, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨-, hσc⟩, hστ⟩
        exact ⟨hστ, hσc⟩
      · rintro ⟨hστ, hσc⟩
        exact ⟨⟨(K.isRelLowerSet_faces hτK).2 hστ (Finset.card_pos.mp (by omega)), hσc⟩, hστ⟩
    rw [this, Finset.card_powersetCard, hτc, Nat.choose_succ_self_right]
  rw [Finset.sum_congr rfl hbelow, Finset.sum_const, smul_eq_mul] at hdouble
  have hsum := Finset.sum_congr rfl habove
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hdouble, ← Finset.card_filter]
    at hsum
  linarith

end PreAbstractSimplicialComplex
