/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.EdgeDegreeSum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Data.Matrix.DotProduct

/-!
# Degree bounds on the largest Laplacian eigenvalue

For a finite simple graph `G` with at least one edge, the largest Laplacian eigenvalue
`ν₁ = SimpleGraph.largestLapEigenvalue G` is controlled by the degrees on both sides.

* **Anderson–Morley.** Every Laplacian eigenvalue `μ` satisfies `μ ≤ d(x) + d(y)` for some edge
  `xy` (`SimpleGraph.exists_adj_le_degree_add_degree_of_lapMatrix_mulVec_eq_smul`); in
  particular `ν₁ ≤ d(x) + d(y)` for some edge `xy`
  (`SimpleGraph.exists_adj_largestLapEigenvalue_le`). The uniform bound
  `ν₁ ≤ G.maxEdgeDegreeSum` (`SimpleGraph.largestLapEigenvalue_le_maxEdgeDegreeSum`)
  also holds on edgeless graphs.
* **Grone–Merris.** Every vertex `v` that is not isolated has `d(v) + 1 ≤ ν₁`
  (`SimpleGraph.degree_add_one_le_largestLapEigenvalue`), so `Δ + 1 ≤ ν₁` for the maximum
  degree `Δ` (`SimpleGraph.maxDegree_add_one_le`).

## Proof outline

For the upper bound, let `Lψ = μψ` with `ψ ≠ 0`, and let the edge `xy` maximize
`M = |ψ(x) - ψ(y)|` among the edges. The rows of `Lψ = μψ` at `x` and `y` give
`μ (ψ(x) - ψ(y)) = ∑_{w ~ x} (ψ(x) - ψ(w)) - ∑_{w ~ y} (ψ(y) - ψ(w))`, a sum of `d(x) + d(y)`
terms of absolute value at most `M`, so `μ M ≤ (d(x) + d(y)) M`. If `M = 0`, then `ψ` is
constant along the edges, `Lψ = 0` and `μ = 0`. This replaces the passage of Brouwer and
Haemers through the line graph and the signless Laplacian by the same row estimate applied
directly to the edge differences of `ψ`.

For the lower bound, the vector `x` equal to `d(v)` at `v`, to `-1` at the neighbours of `v` and to
`0` elsewhere has `xᵀx = d(v) (d(v) + 1)` and `xᵀLx = d(v) (d(v) + 1)² + b`, where `b`
counts edges leaving the closed neighbourhood of `v`. Keeping this term in the Rayleigh bound
gives a strict inequality whenever such an edge exists.

The existential upper bound and the lower bound need an edge: an edgeless graph has
`ν₁ = 0` and no edge to choose, and on a single vertex `ν₁ = 0 < 1 = Δ + 1`. The star `K_{1,Δ}`
attains both, with `ν₁ = Δ + 1`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Corollary 3.9.2 (Anderson and Morley) and Proposition 3.9.3 (Grone and Merris), p. 58.
* W. N. Anderson and T. D. Morley, *Eigenvalues of the Laplacian of a graph*, Linear and
  Multilinear Algebra 18 (1985), 141–145.
* R. Grone and R. Merris, *The Laplacian spectrum of a graph II*, SIAM J. Discrete Math. 7
  (1994), 221–229.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The Anderson–Morley bound -/

/-- If every edge difference of `ψ` at `u` is at most `M` in absolute value, then
`|(Lψ)(u)| ≤ d(u) M`. -/
private theorem abs_lapMatrix_mulVec_apply_le {ψ : V → ℝ} {M : ℝ} {u : V}
    (hM : ∀ w, G.Adj u w → |ψ u - ψ w| ≤ M) :
    |(G.lapMatrix ℝ *ᵥ ψ) u| ≤ G.degree u * M := by
  rw [lapMatrix_mulVec_apply', ← card_neighborFinset_eq_degree, ← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ _ fun w hw ↦ hM w ((mem_neighborFinset G u w).mp hw))

/-- **The Anderson–Morley bound for every Laplacian eigenvalue.** If `Lψ = μψ` for a nonzero
`ψ` and `G` has an edge, then `μ ≤ d(x) + d(y)` for some edge `xy`. -/
theorem exists_adj_le_degree_add_degree_of_lapMatrix_mulVec_eq_smul (hG : G ≠ ⊥) {μ : ℝ}
    {ψ : V → ℝ} (hψ : ψ ≠ 0) (hLψ : G.lapMatrix ℝ *ᵥ ψ = μ • ψ) :
    ∃ x y, G.Adj x y ∧ μ ≤ G.degree x + G.degree y := by
  -- Choose an edge `xy` maximizing the edge difference `M = |ψ x - ψ y|`.
  have hne : ({p : V × V | G.Adj p.1 p.2} : Finset (V × V)).Nonempty := by
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hG
    exact ⟨(a, b), by simpa using hab⟩
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := exists_max_image _ (fun p : V × V ↦ |ψ p.1 - ψ p.2|) hne
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hxy hmax
  refine ⟨x, y, hxy, ?_⟩
  have hdeg : (0 : ℝ) ≤ G.degree x + G.degree y := by positivity
  rcases (abs_nonneg (ψ x - ψ y)).eq_or_lt with hM | hM
  · -- `ψ` is constant along the edges, so `Lψ = 0` and `μ = 0`.
    have hL : G.lapMatrix ℝ *ᵥ ψ = 0 := by
      ext u
      simpa [← hM] using G.abs_lapMatrix_mulVec_apply_le (u := u) fun w hw ↦ hmax u w hw
    rw [hL, eq_comm, smul_eq_zero] at hLψ
    exact (hLψ.resolve_right hψ).symm ▸ hdeg
  · -- Otherwise the rows of `Lψ = μψ` at `x` and `y` give `|μ| M ≤ (d(x) + d(y)) M`.
    have hrow : μ * (ψ x - ψ y) = (G.lapMatrix ℝ *ᵥ ψ) x - (G.lapMatrix ℝ *ᵥ ψ) y := by
      simp [hLψ, mul_sub]
    have hx := G.abs_lapMatrix_mulVec_apply_le (u := x) fun w hw ↦ hmax x w hw
    have hy := G.abs_lapMatrix_mulVec_apply_le (u := y) fun w hw ↦ hmax y w hw
    have hμ : |μ| * |ψ x - ψ y| ≤ (G.degree x + G.degree y) * |ψ x - ψ y| := by
      rw [← abs_mul, hrow, add_mul]
      exact (abs_sub _ _).trans (add_le_add hx hy)
    exact (le_abs_self μ).trans (le_of_mul_le_mul_right hμ hM)

/-- **The Anderson–Morley bound** (Brouwer–Haemers, Corollary 3.9.2): a graph with an edge has
an edge `xy` with `ν₁ ≤ d(x) + d(y)`. -/
theorem exists_adj_largestLapEigenvalue_le [Nonempty V] (hG : G ≠ ⊥) :
    ∃ x y, G.Adj x y ∧ G.largestLapEigenvalue ≤ G.degree x + G.degree y := by
  obtain ⟨u, hu⟩ :=
    (G.isHermitian_lapMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  let j : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  refine G.exists_adj_le_degree_add_degree_of_lapMatrix_mulVec_eq_smul hG (ψ := (u j).ofLp) ?_ ?_
  · intro h
    apply u.orthonormal.ne_zero j
    ext i
    simpa using congrFun h i
  · rw [largestLapEigenvalue_def, lapEigenvalues_def]
    simpa only [RCLike.ofReal_real_eq_id, id] using hu j

/-- The Anderson–Morley bound, with both sides zero on edgeless graphs. -/
theorem largestLapEigenvalue_le_maxEdgeDegreeSum [Nonempty V] :
    G.largestLapEigenvalue ≤ G.maxEdgeDegreeSum := by
  by_cases h : G = ⊥
  · have hle := G.lapEigenvalues_le_two_mul_maxDegree ⟨0, Fintype.card_pos⟩
    rw [(G.maxDegree_eq_zero_iff).mpr h, Nat.cast_zero, mul_zero] at hle
    rw [largestLapEigenvalue_def]
    exact hle.trans (Nat.cast_nonneg _)
  obtain ⟨x, y, hxy, hle⟩ := G.exists_adj_largestLapEigenvalue_le h
  exact hle.trans (by exact_mod_cast hxy.degree_add_degree_le_maxEdgeDegreeSum)

/-! ### The Grone–Merris bound -/

/-- The gap above the Grone–Merris lower bound at `v`, multiplied by `d(v) (d(v) + 1)`, is at
least the number of edges leaving its closed neighbourhood. -/
theorem card_interedges_insert_neighborFinset_le [Nonempty V] (v : V) :
    (#(G.interedges (insert v (G.neighborFinset v)) (insert v (G.neighborFinset v))ᶜ) : ℝ) ≤
      (G.largestLapEigenvalue - (G.degree v + 1)) * G.degree v * (G.degree v + 1) := by
  let S := insert v (G.neighborFinset v)
  let d : ℝ := G.degree v
  let u : V → ℝ := (S : Set V).indicator 1
  let e : V → ℝ := Pi.single v 1
  have hv : v ∈ S := mem_insert_self _ _
  have huu : u ⬝ᵥ u = d + 1 := by
    rw [indicator_one_dotProduct_self S]
    simp [S, d, G.notMem_neighborFinset_self]
  -- All neighbours of v lie in S, so the cross terms vanish.
  have heu : e ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = 0 := by
    have hempty : {w ∈ Sᶜ | G.Adj v w} = ∅ := by
      ext w
      simp [S]
    simp [e, u, G.lapMatrix_mulVec_indicator_apply_of_mem hv, hempty]
  have hue := (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm (x := u) (y := e)
  have hee : e ⬝ᵥ (G.lapMatrix ℝ *ᵥ e) = d := by simp [e, d]
  let x := (d + 1) • e - u
  have hxx : x ⬝ᵥ x = d * (d + 1) := by
    have huv : u v = 1 := by simp [u, hv]
    simp only [x, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, huu]
    simp [e, huv]
    ring
  have hxLx : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      d * (d + 1) ^ 2 + #(G.interedges S Sᶜ) := by
    simp only [x, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hue, heu, hee, smul_eq_mul]
    rw [G.dotProduct_mulVec_lapMatrix_indicator S]
    ring
  have h := G.dotProduct_mulVec_lapMatrix_le x
  rw [hxLx, hxx] at h
  linarith only [h]

/-- **The Grone–Merris bound at a vertex**: a vertex `v` that is not isolated has
`d(v) + 1 ≤ ν₁`. -/
theorem degree_add_one_le_largestLapEigenvalue [Nonempty V] {v : V} (hv : 0 < G.degree v) :
    (G.degree v : ℝ) + 1 ≤ G.largestLapEigenvalue := by
  have h := (Nat.cast_nonneg _).trans (G.card_interedges_insert_neighborFinset_le v)
  have hd : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hv
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left h (by positivity)) hd)

/-- **The Grone–Merris bound** (Brouwer–Haemers, Proposition 3.9.3): a graph with an edge and
maximum degree `Δ` has `Δ + 1 ≤ ν₁`. -/
theorem maxDegree_add_one_le [Nonempty V] (hG : G ≠ ⊥) :
    (G.maxDegree : ℝ) + 1 ≤ G.largestLapEigenvalue := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp hG
  have ha : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
  rw [hv]
  exact G.degree_add_one_le_largestLapEigenvalue (ha.trans_le (hv ▸ G.degree_le_maxDegree a))

end SimpleGraph
