/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.DistanceTransitive
public import TauCeti.Combinatorics.SimpleGraph.Hamming
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fintype
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Hamming graphs are distance-regular

The Hamming graph `H(d, q)` (`SimpleGraph.hammingGraph d Q`, on the words `Fin d → Q`) is
distance-transitive for every nonempty alphabet `Q`, hence distance-regular. Its graph distance is
the Hamming distance, and a permutation of the coordinates together with a permutation of the
alphabet at each coordinate is an automorphism; such automorphisms carry any pair of words to any
other pair at the same distance. For `q ≥ 2` letters its diameter is `d` and its intersection
array is `b_i = (d - i)(q - 1)`, `c_i = i` for `i ≤ d`: a neighbour of `y` farther from `x` changes
one of the `d - i` coordinates where `x` and `y` agree to one of the `q - 1` other letters, and a
neighbour closer to `x` copies one of the `i` coordinates where they differ.

## Main results

* `SimpleGraph.hammingGraph_isDistanceTransitive`: `H(d, q)` is distance-transitive and
  distance-regular.
* `SimpleGraph.intersection_hammingGraph`: for `q ≥ 2`, the diameter is `d`, and
  `b_i = (d - i)(q - 1)`, `c_i = i` for `i ≤ d`.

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

variable {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **Hamming graphs are distance-transitive and distance-regular.** For a nonempty alphabet `Q`,
the Hamming graph `H(d, q)` is distance-transitive, hence distance-regular: permuting the
coordinates, and the alphabet at each coordinate, carries any pair of words to any other pair at the
same Hamming distance. -/
theorem hammingGraph_isDistanceTransitive [Nonempty Q] :
    (hammingGraph d Q).IsDistanceTransitive ∧ IsDistanceRegular (hammingGraph d Q) := by
  have ht : (hammingGraph d Q).IsDistanceTransitive := by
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
  exact ⟨ht, ht.isDistanceRegular⟩

/-- **The intersection array of `H(d, q)`.** For an alphabet with at least two letters the
diameter is `d`, and `b_i = (d - i)(q - 1)` and `c_i = i` for `i ≤ d`. -/
theorem intersection_hammingGraph [Nontrivial Q] :
    (hammingGraph d Q).diam = d ∧ ∀ i ≤ d,
      (hammingGraph d Q).intersectionB i = (d - i) * (Fintype.card Q - 1) ∧
        (hammingGraph d Q).intersectionC i = i := by
  refine ⟨hammingGraph_diam, fun i hi ↦ ?_⟩
  have hG := (hammingGraph_isDistanceTransitive (d := d) (Q := Q)).2
  -- a pair of words at Hamming distance `i`
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  set x : Fin d → Q := fun _ ↦ a
  set y : Fin d → Q := fun j ↦ if (j : ℕ) < i then b else a
  have hxy : hammingDist x y = i := by
    have hset : ({j | x j ≠ y j} : Finset (Fin d)) = ({j | (j : ℕ) < i} : Finset (Fin d)) := by
      ext j
      by_cases h : (j : ℕ) < i <;> simp [x, y, h, hab]
    rw [hammingDist, hset, Fin.card_filter_val_lt, min_eq_right hi]
  have hB := hG.card_adj_dist_eq_add_one_eq_intersectionB x y
  have hC := hG.card_adj_dist_eq_sub_one_eq_intersectionC x y
  simp only [hammingGraph_dist] at hB hC
  rw [card_hammingGraph_adj_hammingDist_eq_add_one, hxy] at hB
  rw [card_hammingGraph_adj_hammingDist_eq_sub_one, hxy] at hC
  exact ⟨hB.symm, hC.symm⟩

end SimpleGraph
