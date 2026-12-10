/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.DistanceTransitive
public import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Hamming graphs are distance-regular

The Hamming graph `H(d, q)` (`SimpleGraph.hammingGraph d Q`, on the words `Fin d → Q`) is
distance-transitive for every nonempty alphabet `Q`. For a finite alphabet of size `q`, it is
therefore distance-regular. Its graph distance is the Hamming distance. The proof constructs its
automorphism witness by permuting the coordinates and then permuting the letters at each
coordinate. For a finite alphabet with `q ≥ 2` letters its diameter is `d` and its intersection
array is `b_i = (d - i)(q - 1)`, `c_i = i` for `i ≤ d`: a neighbour of `y` farther from `x` changes
one of the `d - i` coordinates where `x` and `y` agree to one of the `q - 1` other letters, and a
neighbour closer to `x` copies one of the `i` coordinates where they differ.

## Main results

* `SimpleGraph.hammingGraph_isDistanceTransitive_of_nonempty`: distance-transitivity for any
  nonempty alphabet.
* `SimpleGraph.hammingGraph_isDistanceTransitive`: for a finite nonempty alphabet, `H(d, q)` is
  distance-transitive and distance-regular.
* `SimpleGraph.intersection_hammingGraph`: for `q ≥ 2`, the diameter is `d`, and
  `b_i = (d - i)(q - 1)`, `c_i = i` for `i ≤ d`.
* `SimpleGraph.hammingGraph_isVertexTransitive`, `SimpleGraph.hammingGraph_isArcTransitive`:
  `H(d, q)` is vertex- and arc-transitive for every alphabet.
* `TauCeti.exists_equiv_hammingDist_eq`: for words indexed by any finite type, two pairs at the
  same Hamming distance are related by a bijection preserving Hamming distances.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer (2012), §12.4.1, p. 178.

The proof of distance-transitivity is adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/AssociationSchemesAndDistanceRegularGraphs/DistanceRegular.lean`
(`hammingGraph_isDistanceTransitive`).
-/

public section

open Finset

namespace SimpleGraph

variable {d : ℕ} {Q : Type*} [DecidableEq Q]

/-- The Hamming graph is distance-transitive over any nonempty alphabet. -/
theorem hammingGraph_isDistanceTransitive_of_nonempty [Nonempty Q] :
    (hammingGraph d Q).IsDistanceTransitive := by
  classical
  refine ⟨hammingGraph_connected d Q, fun {x y x' y'} h ↦ ?_⟩
  rw [hammingGraph_dist, hammingGraph_dist, hammingDist, hammingDist] at h
  -- a permutation `σ` of the coordinates matching the coordinates where the words differ
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h
  have hmatch (u : Fin d) : x u = y u ↔ x' (σ u) = y' (σ u) := by
    have hmem := Iff.of_eq (congrArg (fun s : Finset (Fin d) ↦ σ u ∈ s) hσ)
    simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_filter, mem_univ, true_and,
      not_not] using not_congr hmem
  -- at each coordinate, a permutation `τ u` of the alphabet carrying the two letters along
  have hτ (u : Fin d) : ∃ τ : Equiv.Perm Q, τ (x u) = x' (σ u) ∧ τ (y u) = y' (σ u) := by
    obtain ⟨τ, -, hτ⟩ := TauCeti.exists_perm_apply_eq_of_eq_iff (fun _ : Q ↦ ())
      (a := ![x u, y u]) (b := ![x' (σ u), y' (σ u)]) (fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [hmatch u, eq_comm (a := y u), eq_comm (a := y' (σ u))]) fun _ ↦ rfl
    exact ⟨τ, by simpa using hτ 0, by simpa using hτ 1⟩
  choose τ hx hy using hτ
  let e : (Fin d → Q) ≃ (Fin d → Q) := σ.piCongr τ
  have he (u : Fin d → Q) (i : Fin d) : e u (σ i) = τ i (u i) := Equiv.piCongr_apply_apply ..
  refine ⟨⟨e, fun {u v} ↦ by
    simp only [hammingGraph_adj, e, Equiv.hammingDist_piCongr]⟩, funext fun j ↦ ?_,
    funext fun j ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := σ.surjective j
    exact (he x i).trans (hx i)
  · obtain ⟨i, rfl⟩ := σ.surjective j
    exact (he y i).trans (hy i)

/-- For a finite nonempty alphabet, the Hamming graph is distance-transitive and
distance-regular. -/
theorem hammingGraph_isDistanceTransitive [Fintype Q] [Nonempty Q] :
    (hammingGraph d Q).IsDistanceTransitive ∧ IsDistanceRegular (hammingGraph d Q) := by
  have ht := hammingGraph_isDistanceTransitive_of_nonempty (d := d) (Q := Q)
  exact ⟨ht, ht.isDistanceRegular⟩

/-- **The intersection array of `H(d, q)`.** For a finite alphabet with at least two letters the
diameter is `d`, and `b_i = (d - i)(q - 1)` and `c_i = i` for `i ≤ d`. -/
theorem intersection_hammingGraph [Fintype Q] [Nontrivial Q] :
    (hammingGraph d Q).diam = d ∧ ∀ i ≤ d,
      (hammingGraph d Q).intersectionB i = (d - i) * (Fintype.card Q - 1) ∧
        (hammingGraph d Q).intersectionC i = i := by
  refine ⟨hammingGraph_diam, fun i hi ↦ ?_⟩
  have hG := (hammingGraph_isDistanceTransitive (d := d) (Q := Q)).2
  obtain ⟨x, y, hxy⟩ := exists_dist_eq_of_le_diam
    (G := hammingGraph d Q) (by simpa only [hammingGraph_diam] using hi)
  rw [hammingGraph_dist] at hxy
  have hB := hG.card_adj_dist_eq_add_one_eq_intersectionB x y
  have hC := hG.card_adj_dist_eq_sub_one_eq_intersectionC x y
  simp only [hammingGraph_dist] at hB hC
  rw [card_hammingGraph_adj_hammingDist_eq_add_one, hxy] at hB
  have hc := ncard_hammingGraph_adj_hammingDist_eq_sub_one x y
  rw [← Set.ncard_coe_finset] at hC
  simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hC
  rw [hc, hxy] at hC
  exact ⟨hB.symm, hC.symm⟩

variable (d Q) in
/-- **Hamming graphs are vertex-transitive**: `H(d, q)` is vertex-transitive for every alphabet
`Q`, including the empty one. -/
theorem hammingGraph_isVertexTransitive : (hammingGraph d Q).IsVertexTransitive := by
  -- A nonempty alphabet follows from distance-transitivity; for the empty one, `H(d, 0)` has at
  -- most one vertex.
  cases isEmpty_or_nonempty Q
  · exact isVertexTransitive_iff.2 fun x y => ⟨Iso.refl, Subsingleton.elim x y⟩
  · exact hammingGraph_isDistanceTransitive_of_nonempty.isVertexTransitive

variable (d Q) in
/-- **Hamming graphs are arc-transitive**: `H(d, q)` is arc-transitive for every alphabet `Q`,
including the empty one. -/
theorem hammingGraph_isArcTransitive : (hammingGraph d Q).IsArcTransitive := by
  -- A nonempty alphabet follows from distance-transitivity; for the empty one, `H(d, 0)` has no
  -- edge.
  cases isEmpty_or_nonempty Q
  · exact isArcTransitive_iff.2 fun x y _ _ h => (h.ne (Subsingleton.elim x y)).elim
  · exact hammingGraph_isDistanceTransitive_of_nonempty.isArcTransitive

end SimpleGraph

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- **Hamming space is two-point homogeneous.** Two pairs of words at the same Hamming distance are
related by a bijection of the words that preserves Hamming distances. The coordinates may be
indexed by any finite type, and the alphabet may be infinite. -/
theorem exists_equiv_hammingDist_eq {x y x' y' : ι → α}
    (h : hammingDist x y = hammingDist x' y') :
    ∃ ψ : (ι → α) ≃ (ι → α),
      (∀ u v, hammingDist (ψ u) (ψ v) = hammingDist u v) ∧ ψ x = x' ∧ ψ y = y' := by
  rcases isEmpty_or_nonempty α with hα | hα
  · -- Without letters there is at most one word, of length `0`.
    have : IsEmpty ι := isEmpty_or_nonempty ι |>.resolve_right fun ⟨i⟩ ↦ hα.false (x i)
    exact ⟨Equiv.refl _, fun _ _ ↦ rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  -- Relabel the coordinates by `Fin n` and use an automorphism of the Hamming graph.
  let e : (ι → α) ≃ (Fin (Fintype.card ι) → α) :=
    (Fintype.equivFin ι).arrowCongr (Equiv.refl α)
  have he_apply (w : ι → α) : e w = w ∘ (Fintype.equivFin ι).symm :=
    funext fun _ ↦ by simp only [e, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  have he (u v : ι → α) : hammingDist (e u) (e v) = hammingDist u v := by
    rw [he_apply, he_apply]
    exact Equiv.hammingDist_comp (Fintype.equivFin ι).symm u v
  have hdist : (SimpleGraph.hammingGraph _ α).dist (e x) (e y) =
      (SimpleGraph.hammingGraph _ α).dist (e x') (e y') := by
    rw [SimpleGraph.hammingGraph_dist, SimpleGraph.hammingGraph_dist, he, he, h]
  obtain ⟨φ, hx, hy⟩ :=
    SimpleGraph.hammingGraph_isDistanceTransitive_of_nonempty.exists_iso_of_dist_eq hdist
  refine ⟨e.trans (φ.toEquiv.trans e.symm), fun u v ↦ ?_, ?_, ?_⟩
  · have hφ := φ.dist_eq (e u) (e v)
    rw [SimpleGraph.hammingGraph_dist, SimpleGraph.hammingGraph_dist, he] at hφ
    simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
    -- `e` preserves Hamming distances, so conjugating `φ` by `e` does too.
    calc hammingDist (e.symm (φ (e u))) (e.symm (φ (e v)))
        _ = hammingDist (e (e.symm (φ (e u)))) (e (e.symm (φ (e v)))) := (he _ _).symm
        _ = hammingDist (φ (e u)) (φ (e v)) := by simp only [Equiv.apply_symm_apply]
        _ = hammingDist u v := hφ
  · simp [hx]
  · simp [hy]

end TauCeti
