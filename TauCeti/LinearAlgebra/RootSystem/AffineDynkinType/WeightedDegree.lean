/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Bipartite
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.IntegralNullVector

/-!
# Vectors of weighted degree `n` on an affine diagram

Let `t` be an affine simply-laced Dynkin diagram with marks `δ`. A vector `a` of natural numbers on
the nodes has *weighted degree* `∑ᵢ δᵢ aᵢ`. This is the shape of the intersection numbers of a
curve with the components of a reducible fibre of a genus-one fibration on a surface: if the fibre
has components `Cᵢ`, of type `t` and multiplicities `δᵢ`, and `D` is a curve not contained in it,
then `aᵢ = D · Cᵢ ≥ 0` and `∑ᵢ δᵢ aᵢ = D · (∑ᵢ δᵢ Cᵢ)` is the intersection number of `D` with
the fibre. A half-fibre of a second pencil meeting a simple fibre gives weighted degree two.

This file introduces the finite set `TauCeti.AffineDynkinType.weightedDegreeVectors t n` of such
vectors, shows that the automorphisms of the diagram preserve the marks and therefore act on it,
and determines it for weighted degree two on the affine diagrams `D₈` (Kodaira type `I₄*`) and
`E₇` (Kodaira type `III*`), together with the orbits of the full automorphism group of the
diagram.

* On `D₈` there are fifteen vectors in six orbits, represented by a single `1` at node `1`, `2`
  or `3`, by ones at the two leaves `0` and `7` of the same fork, by ones at the leaves `0` and `8`
  of opposite forks, and by a `2` at node `0`.
* On `E₇` there are six vectors in four orbits, represented by a single `1` at node `1` (the end
  of the short arm), by ones at the two ends `4` and `7` of the long arms, by a single `1` at
  node `3`, and by a `2` at node `4`.

Uniqueness of the orbit is proved with an invariant of graph automorphisms: the multiset of the
triples `(aᵢ, deg i, ∑_{j ∼ i} aⱼ)`.

In Schröer's numbering of the `I₄*` fibre, `C₀ + C₁ + 2 (C₂ + ⋯ + C₆) + C₇ + C₈`, the component
`Cᵢ` is the node `0, 7, 1, 2, 3, 4, 5, 6, 8` of `D 8` for `i = 0, …, 8`, and the six
representatives above are a single incidence at `C₂`, `C₃` or `C₄`, incidences at `{C₀, C₁}` or
`{C₀, C₈}`, and a double incidence at `C₀`. In his numbering of the `III*` fibre (weights
`1, 2, 2, 3, 4, 3, 2, 1` on `C₀, …, C₇`, with `C₂` the end of the short arm) the component `Cᵢ`
is the node `4, 3, 1, 2, 0, 5, 6, 7` of `E7`, and the four representatives are a single
incidence at `C₂`, incidences at `{C₀, C₇}`, a single incidence at `C₁`, and a double incidence
at `C₀`.

## Main definitions

* `TauCeti.AffineDynkinType.weightedDegreeVectors`: the natural-number vectors on the nodes of
  weighted degree `n`.
* `TauCeti.AffineDynkinType.degreeTwoRepD8`, `TauCeti.AffineDynkinType.degreeTwoRepE7`: the orbit
  representatives in weighted degree two on `D₈` and `E₇`.

## Main results

* `TauCeti.AffineDynkinType.marks_comp_iso`: graph automorphisms of an affine diagram preserve its
  marks.
* `TauCeti.AffineDynkinType.comp_mem_weightedDegreeVectors`: graph automorphisms act on the
  vectors of weighted degree `n`.
* `TauCeti.AffineDynkinType.weightedDegreeVectors_D8_two`,
  `TauCeti.AffineDynkinType.card_weightedDegreeVectors_D8_two`: the fifteen vectors of weighted
  degree two on `D₈`.
* `TauCeti.AffineDynkinType.existsUnique_comp_eq_degreeTwoRepD8`: each of them lies in the
  automorphism orbit of exactly one of the six representatives.
* `TauCeti.AffineDynkinType.weightedDegreeVectors_E7_two`,
  `TauCeti.AffineDynkinType.card_weightedDegreeVectors_E7_two` and
  `TauCeti.AffineDynkinType.existsUnique_comp_eq_degreeTwoRepE7`: the six vectors of weighted
  degree two on `E₇`, in four orbits.

## References

* S. Schröer, *There is no Enriques surface over the integers*, Annals of Mathematics 197 (2023),
  §12, proof of Proposition 12.1, and §13, proof of Proposition 13.2.
-/

public section

open Finset

namespace TauCeti.AffineDynkinType

/-! ## Graph automorphisms preserve the marks -/

/-- **Graph automorphisms of an affine diagram preserve its marks.** For a valid graphical diagram
the marks are the unique primitive positive null vector, and away from that range they are
constant. -/
theorem marks_comp_iso {t : AffineDynkinType} (σ : t.graph ≃g t.graph) : t.marks ∘ σ = t.marks := by
  by_cases h : t.Valid ∧ t.IsGraphical
  · obtain ⟨ht, hg⟩ := h
    have hc (j : Fin t.nodes) : ((t.marks j).toNat : ℤ) = t.marks j :=
      Int.toNat_of_nonneg (t.marks_pos j).le
    have ha (i : Fin t.nodes) :
        ∑ j ∈ t.graph.neighborFinset i, (t.marks j).toNat = 2 * (t.marks i).toNat := by
      have hs := sum_marks_neighborFinset_eq_two_mul ht hg i
      zify
      simpa only [hc] using hs
    have key := σ.eq_gcd_smul_marks_comp ht hg ha
    simp only [hc] at key
    set g : ℤ := ((univ.gcd fun i ↦ (t.marks i).toNat : ℕ) : ℤ)
    -- Summing `δ = g • (δ ∘ σ)` over the nodes gives `∑ δ = g * ∑ δ`, and `∑ δ > 0`, so `g = 1`.
    have hi (i : Fin t.nodes) : t.marks i = g * t.marks (σ i) := by
      simpa using congrFun key i
    have hsum : ∑ i, t.marks i = g * ∑ i, t.marks i := by
      calc ∑ i, t.marks i = ∑ i, g * t.marks (σ i) := sum_congr rfl fun i _ ↦ hi i
        _ = g * ∑ i, t.marks i := by
          rw [← mul_sum]
          exact congrArg (g * ·) (Equiv.sum_comp σ.toEquiv t.marks)
    have hpos : 0 < ∑ i, t.marks i := sum_pos (fun i _ ↦ t.marks_pos i) univ_nonempty
    have hg1 : g = 1 := mul_right_cancel₀ hpos.ne' (hsum.symm.trans (one_mul _).symm)
    funext i
    simpa [hg1] using (hi i).symm
  · funext i
    cases t with
    | A n => simp only [Function.comp_apply, marks_A_apply]
    | D n =>
      have hn : n < 4 := by simpa [isGraphical_D] using h
      simp only [Function.comp_apply, marks_D_apply]
      split_ifs <;> omega
    | E6 => simp [isGraphical_E6] at h
    | E7 => simp [isGraphical_E7] at h
    | E8 => simp [isGraphical_E8] at h

/-! ## Vectors of weighted degree `n` -/

/-- **The vectors of weighted degree `n`** on an affine diagram `t`: the natural-number vectors
`a` on the nodes with `∑ᵢ δᵢ aᵢ = n`, where `δ` are the marks
(`TauCeti.AffineDynkinType.mem_weightedDegreeVectors`). They are the possible intersection
numbers with the components of a fibre of type `t` of a curve not contained in that fibre and
meeting it with intersection number `n`. Since every mark is at least one, the coordinates of
such a vector sum to at most `n`, which makes the set finite. -/
def weightedDegreeVectors (t : AffineDynkinType) (n : ℕ) : Finset (Fin t.nodes → ℕ) :=
  ((range (n + 1)).biUnion (Nat.antidiagonalTuple t.nodes)).filter
    fun a ↦ ∑ i, t.marks i * a i = n

/-- A vector has weighted degree `n` exactly when the sum of its coordinates weighted by the marks
is `n`. -/
@[simp]
theorem mem_weightedDegreeVectors {t : AffineDynkinType} {n : ℕ} {a : Fin t.nodes → ℕ} :
    a ∈ t.weightedDegreeVectors n ↔ ∑ i, t.marks i * a i = n := by
  simp only [weightedDegreeVectors, mem_filter, mem_biUnion, mem_range,
    Nat.mem_antidiagonalTuple]
  refine ⟨And.right, fun h ↦ ⟨⟨∑ i, a i, ?_, rfl⟩, h⟩⟩
  have hle : ((∑ i, a i : ℕ) : ℤ) ≤ n := by
    rw [← h]
    push_cast
    exact sum_le_sum fun i _ ↦
      le_mul_of_one_le_left (Int.natCast_nonneg _) (Int.add_one_le_of_lt (t.marks_pos i))
  omega

/-- **Graph automorphisms act on the vectors of weighted degree `n`**, by relabelling the nodes. -/
theorem comp_mem_weightedDegreeVectors {t : AffineDynkinType} {n : ℕ} (σ : t.graph ≃g t.graph)
    {a : Fin t.nodes → ℕ} : a ∘ σ ∈ t.weightedDegreeVectors n ↔ a ∈ t.weightedDegreeVectors n := by
  simp only [mem_weightedDegreeVectors, Function.comp_apply]
  rw [← Equiv.sum_comp σ.toEquiv (fun i ↦ t.marks i * (a i : ℤ))]
  have hσ (i : Fin t.nodes) : t.marks (σ i) = t.marks i := congrFun (marks_comp_iso σ) i
  simp only [RelIso.coe_fn_toEquiv, hσ]

/-! ## An invariant of graph automorphisms -/

/-- The multiset of the triples `(aᵢ, deg i, ∑_{j ∼ i} aⱼ)` over the vertices of a graph. The degree
and the neighbour sum are written as sums over all vertices, which evaluate by `decide` on the
explicit diagrams. -/
private def localProfile {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℕ) : Multiset (ℕ × ℕ × ℕ) :=
  univ.val.map fun i ↦
    (a i, ∑ j, if G.Adj i j then 1 else 0, ∑ j, if G.Adj i j then a j else 0)

/-- Relabelling by a graph automorphism does not change `localProfile`. -/
private theorem localProfile_comp {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G ≃g G) (a : V → ℕ) : localProfile G (a ∘ σ) = localProfile G a := by
  have h (i : V) (b : V → ℕ) :
      ∑ j, (if G.Adj i j then b (σ j) else 0) = ∑ j, if G.Adj (σ i) j then b j else 0 := by
    rw [← Equiv.sum_comp σ.toEquiv (fun j ↦ if G.Adj (σ i) j then b j else 0)]
    simp only [RelIso.coe_fn_toEquiv, σ.map_adj_iff]
  rw [localProfile, localProfile]
  conv_rhs => rw [← Multiset.map_univ_val_equiv σ.toEquiv, Multiset.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, RelIso.coe_fn_toEquiv]
  exact Prod.ext rfl (Prod.ext (by simpa using h i fun _ ↦ 1) (h i a))

/-- If a family of vectors has pairwise distinct `localProfile`s, then a vector lies in the
automorphism orbit of at most one member of the family. -/
private theorem eq_of_comp_eq_of_injective {V ι : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ι → V → ℕ} (hr : Function.Injective fun j ↦ localProfile G (r j))
    {a : V → ℕ} {j k : ι} {σ τ : G ≃g G} (hj : a ∘ σ = r j) (hk : a ∘ τ = r k) : j = k :=
  hr <| by simp only [← hj, ← hk, localProfile_comp]

/-- A permutation of the nodes preserving adjacency, as a graph automorphism. -/
private def isoOfPerm {t : AffineDynkinType} (σ : Equiv.Perm (Fin t.nodes))
    (h : ∀ i j, t.graph.Adj (σ i) (σ j) ↔ t.graph.Adj i j) : t.graph ≃g t.graph :=
  ⟨σ, h _ _⟩

/-! ## Weighted degree two on `D₈` -/

/-- The marks of `D₈`: `2` on the interior nodes `1, …, 5` of the path, `1` on the four leaves. -/
private theorem marks_D8 : (D 8).marks = ![1, 2, 2, 2, 2, 2, 1, 1, 1] := by
  funext i
  rw [marks_D_apply]
  fin_cases i <;> rfl

/-- **The fifteen vectors of weighted degree two on `D₈`**: a single `1` at one of the five
interior nodes `1, …, 5`, a `2` at one of the four leaves `0, 6, 7, 8`, or ones at two distinct
leaves. -/
theorem weightedDegreeVectors_D8_two : (D 8).weightedDegreeVectors 2 =
    {Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, Pi.single 4 1, Pi.single 5 1,
      Pi.single 0 2, Pi.single 6 2, Pi.single 7 2, Pi.single 8 2,
      Pi.single 0 1 + Pi.single 6 1, Pi.single 0 1 + Pi.single 7 1, Pi.single 0 1 + Pi.single 8 1,
      Pi.single 6 1 + Pi.single 7 1, Pi.single 6 1 + Pi.single 8 1,
      Pi.single 7 1 + Pi.single 8 1} := by
  rw [weightedDegreeVectors, marks_D8]
  decide +kernel

/-- There are fifteen vectors of weighted degree two on `D₈`. -/
theorem card_weightedDegreeVectors_D8_two : #((D 8).weightedDegreeVectors 2) = 15 := by
  rw [weightedDegreeVectors_D8_two]
  rfl

/-- **The six orbit representatives in weighted degree two on `D₈`**: a single `1` at node `1`,
`2` or `3`; ones at the leaves `0` and `7` of the same fork; ones at the leaves `0` and `8` of
opposite forks; a `2` at node `0`. -/
def degreeTwoRepD8 : Fin 6 → Fin (D 8).nodes → ℕ :=
  ![Pi.single 1 1, Pi.single 2 1, Pi.single 3 1, Pi.single 0 1 + Pi.single 7 1,
    Pi.single 0 1 + Pi.single 8 1, Pi.single 0 2]

/-- Each representative `TauCeti.AffineDynkinType.degreeTwoRepD8 j` has weighted degree two. -/
theorem degreeTwoRepD8_mem_weightedDegreeVectors (j : Fin 6) :
    degreeTwoRepD8 j ∈ (D 8).weightedDegreeVectors 2 := by
  rw [weightedDegreeVectors_D8_two]
  revert j
  decide

/-- Adjacency in `D₈` on node numbers, read on the node type `Fin (D 8).nodes` so that it applies
where `TauCeti.AffineDynkinType.graph_D_adj`, stated on `Fin (n + 1)`, does not match. -/
private theorem graph_D8_adj (i j : Fin (D 8).nodes) :
    (D 8).graph.Adj i j ↔
      ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) ≤ 6) ∨ ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) ≤ 6) ∨
        ((i : ℕ) = 1 ∧ (j : ℕ) = 7) ∨ ((j : ℕ) = 1 ∧ (i : ℕ) = 7) ∨
          ((i : ℕ) = 5 ∧ (j : ℕ) = 8) ∨ ((j : ℕ) = 5 ∧ (i : ℕ) = 8) :=
  graph_D_adj (by norm_num)

/-- The automorphism of `D₈` exchanging the two leaves `0` and `7` at node `1`. -/
private def swapLeavesD8Left : (D 8).graph ≃g (D 8).graph :=
  isoOfPerm (Equiv.swap 0 7) (by simp only [graph_D8_adj]; decide)

/-- The automorphism of `D₈` exchanging the two leaves `6` and `8` at node `5`. -/
private def swapLeavesD8Right : (D 8).graph ≃g (D 8).graph :=
  isoOfPerm (Equiv.swap 6 8) (by simp only [graph_D8_adj]; decide)

/-- The reversal of `D₈` on node numbers. -/
private theorem coe_reverseD_eight :
    ⇑(reverseD (n := 8) (by norm_num)) = ![6, 5, 4, 3, 2, 1, 0, 8, 7] := by
  funext i
  apply Fin.ext
  rw [val_reverseD]
  fin_cases i <;> rfl

/-- The six representatives on `D₈` have pairwise distinct `localProfile`s. -/
private theorem injective_localProfile_degreeTwoRepD8 :
    Function.Injective fun j ↦ localProfile (D 8).graph (degreeTwoRepD8 j) := by
  simp only [localProfile, graph_D8_adj]
  decide +kernel

/-- **Every vector of weighted degree two on `D₈` lies in the automorphism orbit of exactly one of
the six representatives `TauCeti.AffineDynkinType.degreeTwoRepD8`.** -/
theorem existsUnique_comp_eq_degreeTwoRepD8 {a : Fin (D 8).nodes → ℕ}
    (ha : a ∈ (D 8).weightedDegreeVectors 2) :
    ∃! j : Fin 6, ∃ σ : (D 8).graph ≃g (D 8).graph, a ∘ σ = degreeTwoRepD8 j := by
  refine existsUnique_of_exists_of_unique ?_ fun j k ⟨σ, hj⟩ ⟨τ, hk⟩ ↦
    eq_of_comp_eq_of_injective injective_localProfile_degreeTwoRepD8 hj hk
  let r := reverseD (n := 8) (by norm_num)
  let s := swapLeavesD8Left
  let s' := swapLeavesD8Right
  have hr : ⇑r = ![6, 5, 4, 3, 2, 1, 0, 8, 7] := coe_reverseD_eight
  have hs : ⇑s = Equiv.swap 0 7 := rfl
  have hs' : ⇑s' = Equiv.swap 6 8 := rfl
  rw [weightedDegreeVectors_D8_two] at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  -- single incidences at the interior nodes `1, …, 5`
  · exact ⟨0, RelIso.refl _, by decide⟩
  · exact ⟨1, RelIso.refl _, by decide⟩
  · exact ⟨2, RelIso.refl _, by decide⟩
  · exact ⟨1, r, by rw [hr]; decide⟩
  · exact ⟨0, r, by rw [hr]; decide⟩
  -- double incidences at the leaves `0, 6, 7, 8`
  · exact ⟨5, RelIso.refl _, by decide⟩
  · exact ⟨5, r, by rw [hr]; decide⟩
  · exact ⟨5, s, by rw [hs]; decide⟩
  · exact ⟨5, r.trans s', by rw [show ⇑(r.trans s') = s' ∘ r from rfl, hr, hs']; decide⟩
  -- incidences at two distinct leaves
  · exact ⟨4, s', by rw [hs']; decide⟩
  · exact ⟨3, RelIso.refl _, by decide⟩
  · exact ⟨4, RelIso.refl _, by decide⟩
  · exact ⟨4, s.trans s', by rw [show ⇑(s.trans s') = s' ∘ s from rfl, hs, hs']; decide⟩
  · exact ⟨3, r, by rw [hr]; decide⟩
  · exact ⟨4, s, by rw [hs]; decide⟩

/-! ## Weighted degree two on `E₇` -/

/-- **The six vectors of weighted degree two on `E₇`**: a single `1` at one of the nodes `1, 3, 6`
of mark two, a `2` at one of the two ends `4, 7` of the long arms, or ones at both of them. -/
theorem weightedDegreeVectors_E7_two : E7.weightedDegreeVectors 2 =
    {Pi.single 1 1, Pi.single 3 1, Pi.single 6 1, Pi.single 4 2, Pi.single 7 2,
      Pi.single 4 1 + Pi.single 7 1} := by
  rw [weightedDegreeVectors, marks_E7]
  decide +kernel

/-- There are six vectors of weighted degree two on `E₇`. -/
theorem card_weightedDegreeVectors_E7_two : #(E7.weightedDegreeVectors 2) = 6 := by
  rw [weightedDegreeVectors_E7_two]
  rfl

/-- **The four orbit representatives in weighted degree two on `E₇`**: a single `1` at the end `1`
of the short arm; ones at the ends `4` and `7` of the long arms; a single `1` at node `3`; a `2` at
node `4`. -/
def degreeTwoRepE7 : Fin 4 → Fin E7.nodes → ℕ :=
  ![Pi.single 1 1, Pi.single 4 1 + Pi.single 7 1, Pi.single 3 1, Pi.single 4 2]

/-- Each representative `TauCeti.AffineDynkinType.degreeTwoRepE7 j` has weighted degree two. -/
theorem degreeTwoRepE7_mem_weightedDegreeVectors (j : Fin 4) :
    degreeTwoRepE7 j ∈ E7.weightedDegreeVectors 2 := by
  rw [weightedDegreeVectors_E7_two]
  revert j
  decide

/-- The permutation of the nodes of `E₇` exchanging its two long arms. -/
private def swapArmsE7Perm : Equiv.Perm (Fin E7.nodes) :=
  Equiv.swap 2 5 * Equiv.swap 3 6 * Equiv.swap 4 7

/-- The automorphism of `E₇` exchanging its two long arms `2, 3, 4` and `5, 6, 7`. -/
private def swapArmsE7 : E7.graph ≃g E7.graph :=
  isoOfPerm swapArmsE7Perm (by simp only [graph_E7_adj]; decide)

/-- The four representatives on `E₇` have pairwise distinct `localProfile`s. -/
private theorem injective_localProfile_degreeTwoRepE7 :
    Function.Injective fun j ↦ localProfile E7.graph (degreeTwoRepE7 j) := by
  simp only [localProfile, graph_E7_adj]
  decide +kernel

/-- **Every vector of weighted degree two on `E₇` lies in the automorphism orbit of exactly one of
the four representatives `TauCeti.AffineDynkinType.degreeTwoRepE7`.** -/
theorem existsUnique_comp_eq_degreeTwoRepE7 {a : Fin E7.nodes → ℕ}
    (ha : a ∈ E7.weightedDegreeVectors 2) :
    ∃! j : Fin 4, ∃ σ : E7.graph ≃g E7.graph, a ∘ σ = degreeTwoRepE7 j := by
  refine existsUnique_of_exists_of_unique ?_ fun j k ⟨σ, hj⟩ ⟨τ, hk⟩ ↦
    eq_of_comp_eq_of_injective injective_localProfile_degreeTwoRepE7 hj hk
  have hs : ⇑swapArmsE7 = ⇑swapArmsE7Perm := rfl
  rw [weightedDegreeVectors_E7_two] at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, RelIso.refl _, by decide⟩
  · exact ⟨2, RelIso.refl _, by decide⟩
  · exact ⟨2, swapArmsE7, by rw [hs]; decide⟩
  · exact ⟨3, RelIso.refl _, by decide⟩
  · exact ⟨3, swapArmsE7, by rw [hs]; decide⟩
  · exact ⟨1, RelIso.refl _, by decide⟩

end TauCeti.AffineDynkinType
