/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Stanley's bound on the largest adjacency eigenvalue

Let `G` be a finite simple graph on a nonempty vertex type, with `m` edges and largest adjacency
eigenvalue `θ₁ = SimpleGraph.largestEigenvalue G`. Stanley's bound is
`θ₁ ≤ (√(8m + 1) - 1) / 2`, with equality exactly when the edges of `G` form a complete graph on
some set `s` of vertices (the other vertices are isolated; `s` can be empty).

## Main statements

* `SimpleGraph.largestEigenvalue_sq_add_largestEigenvalue_le_two_mul_card_edgeFinset`:
  `θ₁² + θ₁ ≤ 2m`.
* `SimpleGraph.largestEigenvalue_sq_add_largestEigenvalue_eq_two_mul_card_edgeFinset_iff`:
  `θ₁² + θ₁ = 2m` if and only if `G` is a complete graph on some `s : Finset V` together with
  isolated vertices.
* `SimpleGraph.largestEigenvalue_le_stanley`: `θ₁ ≤ (√(8m + 1) - 1) / 2`, with equality if and
  only if `G` is a complete graph on some `s : Finset V` together with isolated vertices.

## Implementation notes

Take an eigenvector `x` for `θ₁`. Cauchy-Schwarz over the neighbourhood of each vertex `i` gives
`θ₁² x_i² ≤ d(i) ∑_{j ∼ i} x_j² ≤ d(i) (∑_j x_j² - x_i²)`. The sum over `i` is
`θ₁² ∑ x_j² ≤ 2m ∑ x_j² - ∑ d(i) x_i²`, and `∑ d(i) x_i² = θ₁ ∑ x_j² + xᵀ L x` with the
Laplacian `L`. As `xᵀ L x ≥ 0`, this gives `θ₁² + θ₁ ≤ 2m`, which is the bound. In the case of
equality, the two error terms vanish: `x` is constant on each edge, and each vertex of positive
degree is adjacent to each other vertex where `x` is not zero.

## References

* [CRS] D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Remark 8.1.27, p. 241.
* [St] Z. Stanić, *Inequalities for Graph Eigenvalues*, Corollary 2.21, p. 45.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cauchy-Schwarz over the neighbourhood of `i`: if `A x = μ x`, then
`μ² x_i² + d(i) ∑_{j ∉ N[i]} x_j² ≤ d(i) (∑_j x_j² - x_i²)`, where `N[i]` is the closed
neighbourhood of `i`. -/
private theorem sq_mul_sq_add_degree_mul_le {μ : ℝ} {x : V → ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = μ • x) (i : V) :
    μ ^ 2 * x i ^ 2 + G.degree i * ∑ j ∈ (insert i (G.neighborFinset i))ᶜ, x j ^ 2 ≤
      G.degree i * (∑ j, x j ^ 2 - x i ^ 2) := by
  have hrow : μ * x i = ∑ j ∈ G.neighborFinset i, x j := by
    rw [← adjMatrix_mulVec_apply, hx, Pi.smul_apply, smul_eq_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset i) (f := x)
  rw [← hrow, card_neighborFinset_eq_degree] at hcs
  rw [← sum_add_sum_compl (insert i (G.neighborFinset i)),
    sum_insert (G.notMem_neighborFinset_self i)]
  rw [mul_pow] at hcs
  linarith

/-- Stanley's inequality with its two error terms: if `A x = μ x`, then
`(μ² + μ) ∑ x_j² + xᵀ L x + ∑_i d(i) ∑_{j ∉ N[i]} x_j² ≤ 2m ∑ x_j²`, where `L` is the Laplacian
and `N[i]` is the closed neighbourhood of `i`. -/
private theorem sq_add_mul_sum_sq_add_le {μ : ℝ} {x : V → ℝ}
    (hx : G.adjMatrix ℝ *ᵥ x = μ • x) :
    (μ ^ 2 + μ) * ∑ j, x j ^ 2 + (toLinearMap₂' ℝ (G.lapMatrix ℝ) x x +
      ∑ i, G.degree i * ∑ j ∈ (insert i (G.neighborFinset i))ᶜ, x j ^ 2) ≤
      2 * (#G.edgeFinset : ℝ) * ∑ j, x j ^ 2 := by
  have hq : toLinearMap₂' ℝ (G.lapMatrix ℝ) x x =
      ∑ i, G.degree i * x i ^ 2 - μ * ∑ j, x j ^ 2 := by
    rw [toLinearMap₂'_apply', lapMatrix, sub_mulVec, dotProduct_sub, dotProduct_mulVec_degMatrix,
      hx, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, sq, mul_assoc]
  have hdeg : ∑ i, (G.degree i : ℝ) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦ G.sq_mul_sq_add_degree_mul_le hx i
  simp only [sum_add_distrib, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, hdeg] at hsum
  rw [hq]
  linarith

/-- On a nonempty vertex type, some nonzero vector `v` satisfies Stanley's inequality for `θ₁`
with two nonnegative error terms: `0 ≤ vᵀ L v`, `0 ≤ ∑_i d(i) ∑_{j ∉ N[i]} v_j²` and
`(θ₁² + θ₁) ∑ v_j² + vᵀ L v + ∑_i d(i) ∑_{j ∉ N[i]} v_j² ≤ 2m ∑ v_j²`. -/
private theorem exists_ne_zero_sq_add_mul_sum_sq_add_le [Nonempty V] :
    ∃ v : V → ℝ, v ≠ 0 ∧ 0 ≤ toLinearMap₂' ℝ (G.lapMatrix ℝ) v v ∧
      0 ≤ ∑ i, (G.degree i : ℝ) * ∑ j ∈ (insert i (G.neighborFinset i))ᶜ, v j ^ 2 ∧
      (G.largestEigenvalue ^ 2 + G.largestEigenvalue) * ∑ j, v j ^ 2 +
          (toLinearMap₂' ℝ (G.lapMatrix ℝ) v v +
            ∑ i, G.degree i * ∑ j ∈ (insert i (G.neighborFinset i))ᶜ, v j ^ 2) ≤
        2 * (#G.edgeFinset : ℝ) * ∑ j, v j ^ 2 := by
  -- An eigenvector for `θ₁`, from the spectrum of the adjacency matrix.
  obtain ⟨v, hv0, hv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1
    (G.adjEigenvalues_mem_spectrum ⟨0, Fintype.card_pos⟩)
  rw [← largestEigenvalue_def] at hv
  refine ⟨v, hv0, ?_, by positivity, G.sq_add_mul_sum_sq_add_le hv⟩
  rw [lapMatrix_toLinearMap₂']
  positivity

/-- On a nonempty vertex type with `m` edges, the largest adjacency eigenvalue satisfies
`θ₁² + θ₁ ≤ 2m`. -/
theorem largestEigenvalue_sq_add_largestEigenvalue_le_two_mul_card_edgeFinset [Nonempty V] :
    G.largestEigenvalue ^ 2 + G.largestEigenvalue ≤ 2 * #G.edgeFinset := by
  obtain ⟨v, hv0, hq, hR, hkey⟩ := G.exists_ne_zero_sq_add_mul_sum_sq_add_le
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hS : 0 < ∑ j, v j ^ 2 := sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨j, mem_univ j, (sq_nonneg _).lt_of_ne (pow_ne_zero 2 hj).symm⟩
  exact le_of_mul_le_mul_right (by linarith) hS

/-- If `θ₁² + θ₁ = 2m`, the edges of `G` form a complete graph on the vertices of positive
degree. -/
private theorem exists_adj_iff_of_sq_add_largestEigenvalue_eq [Nonempty V]
    (h : G.largestEigenvalue ^ 2 + G.largestEigenvalue = 2 * #G.edgeFinset) :
    ∃ s : Finset V, ∀ x y, G.Adj x y ↔ x ≠ y ∧ x ∈ s ∧ y ∈ s := by
  obtain ⟨v, hv0, hq0, hR0, hkey⟩ := G.exists_ne_zero_sq_add_mul_sum_sq_add_le
  rw [h] at hkey
  -- Both error terms vanish: `v` is constant on edges, and outside the closed neighbourhood of
  -- a vertex of positive degree `v` is zero.
  have hadj := (lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj ℝ G v).1 (by linarith)
  have hzero (i : V) (hi : 0 < G.degree i) (j : V) (hji : j ≠ i) (hij : ¬G.Adj i j) :
      v j = 0 := by
    have hRi := (sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1
      (le_antisymm (by linarith) hR0) i (mem_univ i)
    rw [mul_eq_zero, Nat.cast_eq_zero] at hRi
    have hsq := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).1
      (hRi.resolve_left hi.ne') j (by simp [hji, hij])
    exact pow_eq_zero_iff two_ne_zero |>.1 hsq
  have hpos (i : V) (hi : 0 < G.degree i) : v i ≠ 0 := by
    intro hvi
    refine hv0 (funext fun j ↦ ?_)
    by_cases hji : j = i
    · rw [hji, hvi, Pi.zero_apply]
    by_cases hij : G.Adj i j
    · rw [← hadj i j hij, hvi, Pi.zero_apply]
    exact hzero i hi j hji hij
  refine ⟨({i | 0 < G.degree i} : Finset V), fun a b ↦ ⟨fun hab ↦ ?_, fun ⟨hne, ha, hb⟩ ↦ ?_⟩⟩
  · simp only [mem_filter, mem_univ, true_and, degree_pos_iff_exists_adj]
    exact ⟨hab.ne, ⟨b, hab⟩, ⟨a, hab.symm⟩⟩
  · simp only [mem_filter, mem_univ, true_and] at ha hb
    by_contra hab
    exact hpos b hb (hzero a ha b hne.symm hab)

/-- If the edges of `G` form a complete graph on `s`, then `2m ≤ θ₁² + θ₁`. -/
private theorem two_mul_card_edgeFinset_le_of_adj_iff [Nonempty V] {s : Finset V}
    (hs : ∀ x y, G.Adj x y ↔ x ≠ y ∧ x ∈ s ∧ y ∈ s) :
    2 * (#G.edgeFinset : ℝ) ≤ G.largestEigenvalue ^ 2 + G.largestEigenvalue := by
  set w : V → ℝ := fun i ↦ if i ∈ s then 1 else 0
  have hdeg (i : V) : (G.degree i : ℝ) = (#s - 1) * w i := by
    by_cases hi : i ∈ s
    · have hN : G.neighborFinset i = s.erase i := by
        ext j
        simp [hs, hi, ne_comm]
      rw [← card_neighborFinset_eq_degree, hN, card_erase_of_mem hi,
        Nat.cast_pred (card_pos.2 ⟨i, hi⟩)]
      simp [w, hi]
    · have hN : G.neighborFinset i = ∅ := by
        ext j
        simp [hs, hi]
      rw [← card_neighborFinset_eq_degree, hN]
      simp [w, hi]
  have h2m : 2 * (#G.edgeFinset : ℝ) = (#s - 1) * #s := by
    have hcard : ∑ i, w i = #s := by simp [w]
    calc 2 * (#G.edgeFinset : ℝ) = ∑ i, (G.degree i : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
      _ = (#s - 1) * #s := by rw [sum_congr rfl fun i _ ↦ hdeg i, ← mul_sum, hcard]
  have hAw : G.adjMatrix ℝ *ᵥ w = ((#s : ℝ) - 1) • w := by
    funext i
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ← hdeg,
      ← card_neighborFinset_eq_degree, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun j hj ↦ ?_
    simp [w, ((hs i j).1 ((G.mem_neighborFinset i j).1 hj)).2.2]
  have hww : w ⬝ᵥ w = #s := by simp [dotProduct, w]
  have hθ := G.dotProduct_mulVec_adjMatrix_le w
  rw [hAw, dotProduct_smul, smul_eq_mul, hww] at hθ
  have h0 := G.largestEigenvalue_nonneg
  rcases Nat.eq_zero_or_pos #s with hs0 | hs0
  · rw [h2m, hs0, Nat.cast_zero, mul_zero]
    positivity
  · have hk : (#s : ℝ) - 1 ≤ G.largestEigenvalue :=
      le_of_mul_le_mul_right hθ (by exact_mod_cast hs0)
    rw [h2m]
    -- `θ₁² + θ₁ - (k - 1) k = (θ₁ - (k - 1)) (θ₁ + k)`
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (add_nonneg h0 (by positivity : (0 : ℝ) ≤ #s))]

/-- On a nonempty vertex type with `m` edges, `θ₁² + θ₁ = 2m` if and only if, for some set `s`
of vertices, `G` is the complete graph on `s` and each vertex outside `s` is isolated. -/
theorem largestEigenvalue_sq_add_largestEigenvalue_eq_two_mul_card_edgeFinset_iff [Nonempty V] :
    G.largestEigenvalue ^ 2 + G.largestEigenvalue = 2 * #G.edgeFinset ↔
      ∃ s : Finset V, ∀ x y, G.Adj x y ↔ x ≠ y ∧ x ∈ s ∧ y ∈ s :=
  ⟨G.exists_adj_iff_of_sq_add_largestEigenvalue_eq, fun ⟨_, hs⟩ ↦
    (G.largestEigenvalue_sq_add_largestEigenvalue_le_two_mul_card_edgeFinset).antisymm
      (G.two_mul_card_edgeFinset_le_of_adj_iff hs)⟩

/-- **Stanley's bound.** Let `G` have `m` edges and largest adjacency eigenvalue `θ₁`. Then
`θ₁ ≤ (√(8m+1) - 1)/2`. Equality holds if and only if, for some set `s` of vertices, `G` is the
complete graph on `s` and each vertex outside `s` is isolated (`s = ∅` gives the edgeless graph). -/
theorem largestEigenvalue_le_stanley [Nonempty V] :
    largestEigenvalue G ≤ (√(8 * G.edgeFinset.card + 1) - 1) / 2 ∧
      (largestEigenvalue G = (√(8 * G.edgeFinset.card + 1) - 1) / 2 ↔
        ∃ s : Finset V, ∀ x y, G.Adj x y ↔ x ≠ y ∧ x ∈ s ∧ y ∈ s) := by
  have hb := G.largestEigenvalue_sq_add_largestEigenvalue_le_two_mul_card_edgeFinset
  have h0 := G.largestEigenvalue_nonneg
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ two_pos, le_sub_iff_add_le, Real.le_sqrt (by positivity) (by positivity)]
    linarith
  · rw [eq_div_iff two_ne_zero, eq_sub_iff_add_eq, eq_comm,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      ← G.largestEigenvalue_sq_add_largestEigenvalue_eq_two_mul_card_edgeFinset_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end SimpleGraph
