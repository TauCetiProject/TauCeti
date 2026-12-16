/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Edges
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Fiedler's lower bound for the algebraic connectivity

For a finite simple graph `G` on `n` vertices with edge connectivity `κ'`, the algebraic
connectivity satisfies `2 κ' (1 - cos (π / n)) ≤ a(G)`, with equality for the path `Pₙ`.

Number the vertices so that a vector `u` is nondecreasing along the numbering. Each gap between
consecutive values of `u` is crossed by at least `κ'` edges, and the square of the difference of
`u` along an edge is at least the sum of the squares of the gaps it crosses. So the quadratic form
of the Laplacian of `G` at `u` is at least `κ'` times that of the Laplacian of the path along the
numbering. For `∑ v, u v = 0` the latter is at least `2 (1 - cos (π / n))` times the squared norm
of `u`, by the Laplacian spectrum of the path.

## Main results

* `SimpleGraph.dotProduct_mulVec_lapMatrix_pathGraph`: the quadratic form of the Laplacian of the
  path on `m + 1` vertices is the sum of the squares of the `m` consecutive differences.
* `SimpleGraph.edgeConnectivity_mul_sum_sq_le_dotProduct_mulVec_lapMatrix`: the comparison of the
  quadratic forms of `G` and of the path along a monotone numbering.
* `TauCeti.two_mul_one_sub_cos_mul_sum_sq_le_sum_sq_sub`: the discrete Wirtinger
  inequality: `2 (1 - cos (π / (m + 1))) ∑ x² ≤ ∑ (xₖ₊₁ - xₖ)²` for `m + 1` real numbers with
  sum `0`.
* `SimpleGraph.two_mul_edgeConnectivity_mul_le_algebraicConnectivity`: Fiedler's lower bound.
* `SimpleGraph.two_mul_edgeConnectivity_mul_eq_algebraicConnectivity_pathGraph`: equality for the
  path.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973), 298–305.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press, 2010, Remarks 7.4.8, p. 199.
-/

public section

open Finset Matrix Real

namespace SimpleGraph

/-- The quadratic form of the Laplacian of the path on `m + 1` vertices is the sum of the squares
of the `m` consecutive differences. -/
theorem dotProduct_mulVec_lapMatrix_pathGraph {R : Type*} [Ring R] {m : ℕ} (x : Fin (m + 1) → R) :
    x ⬝ᵥ ((pathGraph (m + 1)).lapMatrix R *ᵥ x) = ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
  rw [dotProduct_mulVec_lapMatrix_self, sum_edgeFinset_pathGraph_add_one]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Sym2.lift_mk, ← neg_sub, neg_sq]

/-- For a nondecreasing sequence, the sum of the squares of the consecutive differences between
two indices is at most the square of the difference of the values at these indices. -/
private theorem sum_ite_sq_sub_le {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {m : ℕ} {g : Fin (m + 1) → R} (hg : Monotone g) (i j : Fin (m + 1)) :
    ∑ k : Fin m, (if i ≤ k.castSucc ∧ k.succ ≤ j then (g k.succ - g k.castSucc) ^ 2 else 0) ≤
      (g i - g j) ^ 2 := by
  rcases lt_or_ge j i with hij | hij
  · refine (sum_eq_zero fun k _ ↦ ite_eq_right ?_).trans_le (sq_nonneg _)
    rintro ⟨h₁, h₂⟩
    exact (h₁.trans (k.castSucc_le_succ.trans h₂)).not_gt hij
  -- Clamp the index between `i` and `j`: the differences that remain telescope to `g j - g i`.
  let c : Fin (m + 1) → R := fun k ↦ g (max i (min j k))
  have hc : Monotone c := fun k l hkl ↦ hg (by gcongr)
  have htel : ∑ k : Fin m, (c k.succ - c k.castSucc) = g j - g i := by
    rw [Fin.sum_univ_succ_sub_castSucc]
    simp [c, Fin.le_last, hij]
  calc
    _ ≤ ∑ k : Fin m, (c k.succ - c k.castSucc) ^ 2 := by
      refine sum_le_sum fun k _ ↦ ?_
      split_ifs with h
      · have h₁ : max i (min j k.succ) = k.succ := by grind
        have h₂ : max i (min j k.castSucc) = k.castSucc := by grind
        simp only [c, h₁, h₂, le_refl]
      · exact sq_nonneg _
    _ ≤ (∑ k : Fin m, (c k.succ - c k.castSucc)) ^ 2 :=
      sum_sq_le_sq_sum_of_nonneg fun k _ ↦ sub_nonneg.2 (hc k.castSucc_le_succ)
    _ = (g i - g j) ^ 2 := by rw [htel, ← neg_sub, neg_sq]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Comparison with the path.** If the vertices of `G` are numbered so that `u` is nondecreasing
along the numbering, then the quadratic form of the Laplacian of `G` at `u` is at least the edge
connectivity times the sum of the squares of the consecutive differences of `u`. -/
theorem edgeConnectivity_mul_sum_sq_le_dotProduct_mulVec_lapMatrix {R : Type*} [CommRing R]
    [LinearOrder R] [IsOrderedRing R] {m : ℕ} (σ : Fin (m + 1) ≃ V) {u : V → R}
    (hu : Monotone (u ∘ σ)) :
    (G.edgeConnectivity.toNat : R) * ∑ k : Fin m, (u (σ k.succ) - u (σ k.castSucc)) ^ 2 ≤
      u ⬝ᵥ (G.lapMatrix R *ᵥ u) := by
  classical
  let S (k : Fin m) : Finset V := (Iic k.castSucc).map σ.toEmbedding
  have hS (k : Fin m) (i : Fin (m + 1)) : σ i ∈ S k ↔ i ≤ k.castSucc := by simp [S]
  have hcut (k : Fin m) :
      (G.edgeConnectivity.toNat : R) ≤ #{e ∈ G.edgeFinset | e.Crosses (S k : Set V)} := by
    have hle : G.edgeConnectivity ≤ G.unitCutCapacity (S k) := by
      refine G.edgeConnectivity_le_unitCutCapacity ⟨σ 0, (hS k 0).2 (Fin.zero_le _)⟩ fun h ↦ ?_
      have hlast : σ k.succ ∈ S k := mem_coe.1 (h ▸ Set.mem_univ _)
      exact (Fin.castSucc_lt_succ).not_ge ((hS k _).1 hlast)
    rw [unitCutCapacity_eq_ncard] at hle
    have hset : G.edgeSet ∩ {e | e.Crosses (S k : Set V)} =
        ({e ∈ G.edgeFinset | e.Crosses (S k : Set V)} : Finset (Sym2 V)) := by
      ext e; simp
    rw [hset, Set.ncard_coe_finset] at hle
    exact Nat.mono_cast (ENat.toNat_le_of_le_natCast hle)
  calc
    _ ≤ ∑ k : Fin m, ∑ e ∈ G.edgeFinset,
        if e.Crosses (S k : Set V) then (u (σ k.succ) - u (σ k.castSucc)) ^ 2 else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun k _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcut k) (sq_nonneg _)
    _ ≤ u ⬝ᵥ (G.lapMatrix R *ᵥ u) := by
      rw [sum_comm, dotProduct_mulVec_lapMatrix_self]
      refine sum_le_sum fun e he ↦ ?_
      clear he
      induction e using Sym2.ind with | _ x y => ?_
      obtain ⟨i, rfl⟩ := σ.surjective x
      obtain ⟨j, rfl⟩ := σ.surjective y
      wlog hij : i ≤ j generalizing i j
      · simpa only [Sym2.eq_swap (a := σ i), Sym2.lift_mk, sub_sq_comm (u (σ i))] using
          this j i (le_of_not_ge hij)
      refine (sum_le_sum fun k _ ↦ ?_).trans (sum_ite_sq_sub_le hu i j)
      have hiff : s(σ i, σ j).Crosses (S k : Set V) ↔ i ≤ k.castSucc ∧ k.succ ≤ j := by
        simp only [Sym2.crosses_mk_iff, mem_coe, hS, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.le_def.1 hij
        omega
      simp only [hiff, Function.comp_apply, le_refl]

/-- The algebraic connectivity of the path is at least `2 (1 - cos (π / n))`. -/
private theorem two_mul_one_sub_cos_le_algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    2 * (1 - cos (π / n)) ≤ (pathGraph n).algebraicConnectivity := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hpos := ((pathGraph n).algebraicConnectivity_pos_iff_connected hcard).2
    (connected_pathGraph.2 (by omega))
  have hmem : (pathGraph n).algebraicConnectivity ∈ (pathGraph n).lapSpectrum := by
    rw [lapSpectrum_eq_map_lapEigenvalues, algebraicConnectivity_of_two_le _ hcard]
    exact Multiset.mem_map_of_mem _ (mem_univ_val _)
  rw [lapSpectrum_pathGraph] at hmem
  obtain ⟨j, hj, hja⟩ := Multiset.mem_map.1 hmem
  rw [Multiset.mem_range] at hj
  rw [← hja] at hpos ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : 1 ≤ j := by
    by_contra! h
    simp [Nat.lt_one_iff.1 h] at hpos
  have hcos : cos (π * j / n) ≤ cos (π / n) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hn0]
      gcongr
    · gcongr
      exact le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hj0)
  linarith

end SimpleGraph

/-- **The discrete Wirtinger inequality.** For `m + 1` real numbers `x₀, …, xₘ` with sum `0`,
`2 (1 - cos (π / (m + 1))) ∑ xₖ² ≤ ∑ (xₖ₊₁ - xₖ)²`. -/
theorem TauCeti.two_mul_one_sub_cos_mul_sum_sq_le_sum_sq_sub {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : ∑ k, x k = 0) :
    2 * (1 - cos (π / (m + 1))) * ∑ k, x k ^ 2 ≤
      ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp_all
  have hsq : ∑ k, x k ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  rw [hsq, ← SimpleGraph.dotProduct_mulVec_lapMatrix_pathGraph]
  refine le_trans ?_
    ((SimpleGraph.pathGraph (m + 1)).algebraicConnectivity_mul_dotProduct_self_le hx)
  gcongr
  exact_mod_cast SimpleGraph.two_mul_one_sub_cos_le_algebraicConnectivity_pathGraph
    (n := m + 1) (by omega)

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Fiedler's lower bound.** A graph on `n` vertices with edge connectivity `κ'` has algebraic
connectivity at least `2 κ' (1 - cos (π / n))`. For `n ≤ 1` both sides are `0`. -/
theorem two_mul_edgeConnectivity_mul_le_algebraicConnectivity :
    2 * G.edgeConnectivity.toNat * (1 - cos (π / Fintype.card V)) ≤ G.algebraicConnectivity := by
  rcases lt_or_ge (Fintype.card V) 2 with hn | hn
  · have := Fintype.card_le_one_iff_subsingleton.1 (Nat.le_of_lt_succ hn)
    simp [G.algebraicConnectivity_of_lt_two hn]
  obtain ⟨x, hx0, hx, hle⟩ := G.exists_dotProduct_mulVec_le_algebraicConnectivity_mul hn
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  let e : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq hm).symm
  -- Number the vertices so that `x` is nondecreasing.
  let σ : Fin (m + 1) ≃ V := (Tuple.sort (x ∘ e)).trans e
  have hσ : Monotone (x ∘ σ) := Tuple.monotone_sort (x ∘ e)
  have hsum : ∑ k, (x ∘ σ) k = 0 := (Equiv.sum_comp σ x).trans hx
  have hsq : ∑ k, (x ∘ σ) k ^ 2 = x ⬝ᵥ x := by
    simpa only [Function.comp_apply, dotProduct, sq] using Equiv.sum_comp σ fun v ↦ x v * x v
  have hpos : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.mpr hx0
  have hW := TauCeti.two_mul_one_sub_cos_mul_sum_sq_le_sum_sq_sub hsum
  rw [hsq] at hW
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    _ = G.edgeConnectivity.toNat * (2 * (1 - cos (π / (m + 1))) * (x ⬝ᵥ x)) := by
      rw [hm]; push_cast; ring
    _ ≤ G.edgeConnectivity.toNat * ∑ k : Fin m, (x (σ k.succ) - x (σ k.castSucc)) ^ 2 := by
      gcongr
      exact hW
    _ ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) :=
      G.edgeConnectivity_mul_sum_sq_le_dotProduct_mulVec_lapMatrix σ hσ
    _ ≤ G.algebraicConnectivity * (x ⬝ᵥ x) := hle

/-- **Equality in Fiedler's lower bound for the path.** For `n ≥ 2` the edge connectivity of `Pₙ`
is `1`, so this says that its algebraic connectivity is `2 (1 - cos (π / n))`; for `n ≤ 1` both
sides are `0`. -/
theorem two_mul_edgeConnectivity_mul_eq_algebraicConnectivity_pathGraph (n : ℕ) :
    2 * (pathGraph n).edgeConnectivity.toNat * (1 - cos (π / n)) =
      (pathGraph n).algebraicConnectivity := by
  refine le_antisymm (by simpa using
    (pathGraph n).two_mul_edgeConnectivity_mul_le_algebraicConnectivity) ?_
  rcases lt_or_ge n 2 with hn | hn
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    simp [(pathGraph n).algebraicConnectivity_of_lt_two (by simpa using hn)]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hone : 1 ≤ (pathGraph n).edgeConnectivity.toNat := by
    rw [← ENat.toNat_one]
    refine ENat.toNat_le_toNat ?_ (by
      rwa [ne_eq, edgeConnectivity_eq_top_iff, not_subsingleton_iff_nontrivial])
    exact isEdgeConnected_iff_le_edgeConnectivity.1 (isEdgeConnected_one.2
      (preconnected_pathGraph n))
  have hcos := cos_le_one (π / n)
  -- The first cosine vector is a test vector.
  set x := TauCeti.pathCosVec n 1
  have hx0 : x ≠ 0 := TauCeti.pathCosVec_ne_zero (by omega)
  have hL : (pathGraph n).lapMatrix ℝ *ᵥ x = (2 * (1 - cos (π / n))) • x := by
    simpa [mul_sub] using lapMatrix_pathGraph_mulVec_pathCosVec n 1
  have hval : 0 < 2 * (1 - cos (π / n)) := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlt : cos (π / n) < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
    rw [cos_zero] at hlt
    linarith
  have hx : ∑ k, x k = 0 := by
    have h0 : (1 : Fin n → ℝ) ⬝ᵥ ((pathGraph n).lapMatrix ℝ *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ((pathGraph n).isSymm_lapMatrix (R := ℝ)).eq,
        (pathGraph n).lapMatrix_mulVec_one_eq_zero (R := ℝ), zero_dotProduct]
    rw [hL, dotProduct_smul, one_dotProduct, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hval.ne'
  have hpos : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.mpr hx0
  have hle := (pathGraph n).algebraicConnectivity_mul_dotProduct_self_le hx
  rw [hL, dotProduct_smul, smul_eq_mul] at hle
  refine (le_of_mul_le_mul_right hle hpos).trans ?_
  have : (1 : ℝ) ≤ (pathGraph n).edgeConnectivity.toNat := by exact_mod_cast hone
  nlinarith

end SimpleGraph
