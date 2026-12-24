/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Order.Grade.PolygonFace
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Data.Fin.Basic

/-!
# The face poset of a polygon is Eulerian

For `m ≥ 2`, the Möbius function of the face poset `TauCeti.PolygonFace m` of an `m`-gon is
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for all `s ≤ t`, where `ρ` is the grade. A graded poset with this
property is called *Eulerian*. The case `m = 2` is the digon. For `m = 1` the poset is a chain with
four elements, which is not Eulerian.

## Main results

* `TauCeti.PolygonFace.mu_eq_neg_one_pow`: the face poset of an `m`-gon with `m ≥ 2` is Eulerian.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16 and §3.17.
* C. Defant, [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  `EnumerativeCombinatorics/Poset/Eulerian/PolygonFaces.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), theorem
  `Polygon.isEulerian_of_three_le`. The proof is adapted from there.
-/

public section

namespace TauCeti.PolygonFace

open Finset IncidenceAlgebra

variable {m : ℕ} [NeZero m]

private theorem Ico_bot_edge (i : Fin m) :
    Ico ⊥ (edge i) = {⊥, vertex i, vertex (i + 1)} := by
  ext x
  cases x <;> simp [bot_lt_iff_ne_bot]

private theorem Ico_vertex_top (i : Fin m) :
    Ico (vertex i) ⊤ = {vertex i, edge i, edge (i - 1)} := by
  ext x
  cases x <;> simp [lt_top_iff_ne_top, eq_comm, eq_sub_iff_add_eq]

variable {𝕜 : Type*} [Ring 𝕜]

private theorem mu_bot_edge (hm : 2 ≤ m) (i : Fin m) : mu 𝕜 ⊥ (edge i) = 1 := by
  have hi : i ≠ i + 1 := (add_one_ne_self hm i).symm
  rw [mu_eq_neg_sum_Ico_of_ne (bot_ne_edge i), Ico_bot_edge]
  simp [hi]

private theorem mu_vertex_top (hm : 2 ≤ m) (i : Fin m) : mu 𝕜 (vertex i) ⊤ = 1 := by
  have hi : i ≠ i - 1 := by
    rw [ne_eq, eq_sub_iff_add_eq]
    exact add_one_ne_self hm i
  rw [mu_eq_neg_sum_Ico_of_ne (vertex_ne_top i), Ico_vertex_top]
  simp [hi]

private theorem mu_bot_top (hm : 2 ≤ m) : mu 𝕜 (⊥ : PolygonFace m) ⊤ = -1 := by
  have h := sum_Icc_mu_right (𝕜 := 𝕜) (⊥ : PolygonFace m) ⊤
  rw [Icc_bot_top, sum_univ] at h
  simpa [mu_bot_edge hm, add_eq_zero_iff_eq_neg'] using h

/-- The face poset of an `m`-gon with `m ≥ 2` is Eulerian: its Möbius function is
`μ(s, t) = (-1) ^ (ρ(t) - ρ(s))` for `s ≤ t`. -/
theorem mu_eq_neg_one_pow (hm : 2 ≤ m) {s t : PolygonFace m} (hst : s ≤ t) :
    mu 𝕜 s t = (-1) ^ (grade ℕ t - grade ℕ s) := by
  obtain rfl | hlt := hst.eq_or_lt
  · simp
  cases s <;> cases t <;> try (simp at hlt; done)
  case bot.vertex i => simp
  case bot.edge i => simp [mu_bot_edge hm]
  case bot.top => simp [mu_bot_top hm, pow_succ]
  case vertex.edge i j => simp [vertex_covBy_edge.2 (vertex_lt_edge.1 hlt)]
  case vertex.top i => simp [mu_vertex_top hm]
  case edge.top i => simp

end TauCeti.PolygonFace
