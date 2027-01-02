/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Boundary
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Codimension-one faces of combinatorial manifolds

In a combinatorial `n`-manifold `K`, the link of a face `σ` with `n` vertices is a combinatorial
`0`-sphere or `0`-ball, that is, two vertices or one vertex. The vertices of `link K σ` correspond
to the faces of `K` with `n + 1` vertices that contain `σ`
(`PreAbstractSimplicialComplex.ncard_setOf_singleton_mem_link`). Hence such a face lies in exactly
two top-dimensional faces when it is not on the boundary, and in exactly one when it is.
Every boundary face is contained in a ridge with exactly one top-dimensional coface.

Counting incidences between the faces with `n` and with `n + 1` vertices then shows that a
combinatorial `n`-manifold with void boundary, `n ≥ 1`, satisfies
`2 · #{faces with n vertices} = (n + 1) · #{faces with n + 1 vertices}`. For a closed
combinatorial surface this is `2E = 3F`. With boundary and finitely many faces with `n` vertices,
the right-hand side also counts the boundary faces with `n` vertices.

## Main results

* `PreAbstractSimplicialComplex.IsCombinatorialManifold.ncard_cofaces_eq_two`: a face with `n`
  vertices off the boundary lies in exactly two faces with `n + 1` vertices.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.ncard_cofaces_eq_one`: a face with `n`
  vertices on the boundary lies in exactly one face with `n + 1` vertices.
* `IsCombinatorialManifold.mem_manifoldBoundary_iff_exists_boundary_ridge`: a nonempty finset
  lies in the boundary exactly when it is contained in a ridge with one top-dimensional coface.
* `IsCombinatorialManifold.two_mul_ncard_eq_mul_ncard_add_ncard_manifoldBoundary`: the
  incidence count with a boundary-face term for a finite set of faces with `n` vertices.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.two_mul_ncard_eq_mul_ncard`: the
  incidence count for combinatorial manifolds with void boundary.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.two_mul_ncard_edges_eq`: its surface
  case `2E = 3F`.
* `PreAbstractSimplicialComplex.IsCombinatorialManifold.even_ncard_top_faces`: a combinatorial
  manifold of positive even dimension with void boundary has an even number of top-dimensional
  faces when that set is finite.

## References

* W. B. R. Lickorish, *Simplicial moves on complexes and manifolds*, Geom. Topol. Monogr. 2
  (1999), §3, Definition 3.1 and Lemma 3.2(1) (stellar manifolds and links of faces).
* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Section 2.1.2,
  Definition 2.13 (the link of a simplex; in the hollow tetrahedron the link of an edge consists
  of the two vertices not on it).
-/

public section

open Finset

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι} {n : ℕ}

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

/-- For `n ≥ 1`, a face with `n + 1` vertices contains exactly `n + 1` faces with `n` vertices. -/
private theorem card_bipartiteBelow_subset (hn : 0 < n) (hS : {σ | σ ∈ K ∧ σ.card = n}.Finite)
    (hT : {τ | τ ∈ K ∧ τ.card = n + 1}.Finite)
    {τ : Finset ι} (hτ : τ ∈ hT.toFinset) :
    #(hS.toFinset.bipartiteBelow (fun σ τ : Finset ι => σ ⊆ τ) τ) = n + 1 := by
  obtain ⟨hτK, hτc⟩ := hT.mem_toFinset.mp hτ
  rw [← Set.ncard_coe_finset, Finset.coe_bipartiteBelow]
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  simpa only [and_assoc, and_left_comm, and_comm, hτc, Nat.choose_succ_self_right] using
    ncard_subfaces hn hτK

open scoped Classical in
/-- In a combinatorial `n`-manifold, the number of faces with `n + 1` vertices containing a
face `σ` with `n` vertices is one if `σ` lies on the boundary and two otherwise. -/
theorem IsCombinatorialManifold.ncard_cofaces (hK : IsCombinatorialManifold K n)
    (hσ : σ ∈ K) (hcard : σ.card = n) :
    {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard =
      if σ ∈ manifoldBoundary K then 1 else 2 := by
  split_ifs with hb
  · exact hK.ncard_cofaces_eq_one hcard hb
  · exact hK.ncard_cofaces_eq_two hσ hcard hb

/-- A nonempty finset lies in the boundary of a combinatorial `n`-manifold exactly when it is
contained in a face with `n` vertices and exactly one top-dimensional coface. -/
theorem IsCombinatorialManifold.mem_manifoldBoundary_iff_exists_boundary_ridge
    (hK : IsCombinatorialManifold K n) {s : Finset ι} (hs : s.Nonempty) :
    s ∈ manifoldBoundary K ↔
      ∃ σ ∈ K, s ⊆ σ ∧ σ.card = n ∧
        {τ | τ ∈ K ∧ σ ⊆ τ ∧ τ.card = n + 1}.ncard = 1 := by
  cases n with
  | zero =>
    rw [hK.manifoldBoundary_eq_bot_of_zero]
    refine iff_of_false notMem_bot ?_
    rintro ⟨σ, _, hsub, hcard, _⟩
    exact (hs.mono hsub).card_pos.ne' hcard
  | succ n =>
    classical
    rw [hK.mem_manifoldBoundary_iff_exists_link_eq_simplex_singleton, and_iff_right hs]
    refine exists_congr fun σ => and_congr_right fun hσ =>
      and_congr_right fun _ => and_congr_right fun hcard => ?_
    rw [← isCombinatorialBall_zero_iff, hK.ncard_cofaces hσ hcard,
      hK.mem_manifoldBoundary_iff, and_iff_right hσ, hcard, Nat.sub_self]
    simp

/-- In a combinatorial `n`-manifold, `n ≥ 1`, with finitely many faces with `n` vertices,
`2 · #{faces with n vertices} = (n + 1) · #{faces with n + 1 vertices} + #{boundary faces with n
vertices}`. Finiteness matters: a triangulated half-infinite cylinder has infinitely many edges
and triangles and finitely many boundary edges. -/
theorem IsCombinatorialManifold.two_mul_ncard_eq_mul_ncard_add_ncard_manifoldBoundary
    (hK : IsCombinatorialManifold K n) (hn : 0 < n) (hS : {σ | σ ∈ K ∧ σ.card = n}.Finite) :
    2 * {σ | σ ∈ K ∧ σ.card = n}.ncard = (n + 1) * {τ | τ ∈ K ∧ τ.card = n + 1}.ncard +
      {σ | σ ∈ manifoldBoundary K ∧ σ.card = n}.ncard := by
  classical
  have hT := (hK.isPure.finite_setOf_card_iff hn (Nat.le_succ n)).mp hS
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
    obtain ⟨hσK, hσc⟩ := hS.mem_toFinset.mp hσ
    rw [← Set.ncard_coe_finset, Finset.coe_bipartiteAbove]
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hcofaces := hK.ncard_cofaces hσK hσc
    simp only [and_left_comm, and_comm] at hcofaces ⊢
    rw [hcofaces]
    split_ifs <;> rfl
  have hbelow : ∀ τ ∈ hT.toFinset,
      #(hS.toFinset.bipartiteBelow (fun σ τ : Finset ι => σ ⊆ τ) τ) = n + 1 :=
    fun τ hτ => card_bipartiteBelow_subset hn hS hT hτ
  rw [Finset.sum_congr rfl hbelow, Finset.sum_const, smul_eq_mul] at hdouble
  have hsum := Finset.sum_congr rfl habove
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hdouble, ← Finset.card_filter]
    at hsum
  linarith

/-- A combinatorial `n`-manifold with void boundary, `n ≥ 1`, satisfies
`2 · #{faces with n vertices} = (n + 1) · #{faces with n + 1 vertices}`. For a closed
combinatorial surface this is `2E = 3F`. Both `ncard` values are zero when the sets are infinite. -/
theorem IsCombinatorialManifold.two_mul_ncard_eq_mul_ncard (hK : IsCombinatorialManifold K n)
    (hb : manifoldBoundary K = ⊥) (hn : 0 < n) :
    2 * {σ | σ ∈ K ∧ σ.card = n}.ncard = (n + 1) * {τ | τ ∈ K ∧ τ.card = n + 1}.ncard := by
  by_cases hS : {σ | σ ∈ K ∧ σ.card = n}.Finite
  · simpa [hb] using hK.two_mul_ncard_eq_mul_ncard_add_ncard_manifoldBoundary hn hS
  · have hT : ¬{τ | τ ∈ K ∧ τ.card = n + 1}.Finite := fun hT =>
      hS ((hK.isPure.finite_setOf_card_iff hn (Nat.le_succ n)).mpr hT)
    simp [Set.Infinite.ncard hS, Set.Infinite.ncard hT]

/-- A closed combinatorial surface satisfies `2E = 3F`: twice its number of edges is three times
its number of triangles when its triangle set is finite. For an infinite set of top faces,
`ncard` is zero. -/
theorem IsCombinatorialManifold.two_mul_ncard_edges_eq
    (hK : IsCombinatorialManifold K 2) (hb : manifoldBoundary K = ⊥) :
    2 * {σ | σ ∈ K ∧ σ.card = 2}.ncard = 3 * {τ | τ ∈ K ∧ τ.card = 3}.ncard :=
  hK.two_mul_ncard_eq_mul_ncard hb two_pos

/-- A combinatorial manifold of positive even dimension `n` with void boundary has an even number
of faces with `n + 1` vertices when that face set is finite. For instance a closed combinatorial
surface with finitely many triangles has an even number of triangles. For an infinite set of top
faces, `ncard` is zero. -/
theorem IsCombinatorialManifold.even_ncard_top_faces (hK : IsCombinatorialManifold K n)
    (hb : manifoldBoundary K = ⊥) (hn : 0 < n) (hev : Even n) :
    Even {τ | τ ∈ K ∧ τ.card = n + 1}.ncard := by
  rw [even_iff_two_dvd]
  have hdvd : 2 ∣ (n + 1) * {τ | τ ∈ K ∧ τ.card = n + 1}.ncard :=
    ⟨_, (hK.two_mul_ncard_eq_mul_ncard hb hn).symm⟩
  exact (Nat.coprime_two_left.mpr hev.add_one).dvd_mul_left.mp hdvd

end PreAbstractSimplicialComplex
