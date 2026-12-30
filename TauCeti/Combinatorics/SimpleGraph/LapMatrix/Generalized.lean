/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Weighted
import Mathlib.LinearAlgebra.Matrix.IsDiag
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Generalized Laplacians of a graph

A *generalized Laplacian* of a simple graph `G` on a vertex type `V` is a real symmetric matrix
`M : Matrix V V ℝ` with `M x y < 0` whenever `x` and `y` are adjacent and `M x y = 0` whenever `x`
and `y` are distinct and not adjacent; the diagonal is arbitrary
(`SimpleGraph.IsGeneralizedLaplacian`). Naderi and Pankrashkin call these matrices weighted Laplace
matrices. They are the matrices for which the discrete nodal domain theorems hold, and over which
the Colin de Verdière invariant of `G` is defined.

The off-diagonal sign pattern of a generalized Laplacian is the adjacency of `G`, so a generalized
Laplacian is block diagonal over the connected components of `G`. The negated
weight matrix of positive edge weights is a generalized Laplacian, and so are `-A` for the
adjacency matrix `A`, the Laplacian `L` and the weighted Laplacian of positive edge weights. The
class is closed under sums, under positive scaling and under adding a diagonal matrix, and a
generalized Laplacian restricts along an induced embedding of graphs. The generalized Laplacians of
the edgeless graph are the diagonal matrices.

Let `M ψ = θ ψ`, and let `a` take equal values at adjacent vertices where `ψ` has the same strict
sign. Then the form of `M` at the entrywise product `a ψ` is at most `θ` times its squared norm
(`SimpleGraph.IsGeneralizedLaplacian.mul_dotProduct_mulVec_mul_le`). The difference is half of
`-∑_{x,y} M_xy (a_x - a_y)² ψ_x ψ_y` (`Matrix.IsSymm.sum_sum_mul_sub_sq_mul_mul`, the identity of
Duval and Reiner), and every term of that sum is nonnegative: it vanishes on the diagonal, at
nonadjacent pairs and at adjacent pairs where `ψ` has the same strict sign, and otherwise `M_xy < 0`
and `ψ_x ψ_y ≤ 0`. This is the inequality behind the nodal domain theorems. In the case of equality
every term vanishes, so `a` takes equal values at any two adjacent vertices where `ψ` does not
vanish (`SimpleGraph.IsGeneralizedLaplacian.eq_of_adj_of_dotProduct_mulVec_mul_eq`).

## Main definitions

* `SimpleGraph.IsGeneralizedLaplacian`: generalized Laplacians of `G`.

## Main results

* `SimpleGraph.IsGeneralizedLaplacian.adj_iff_apply_neg`: distinct vertices are adjacent exactly
  when the entry of a generalized Laplacian at them is negative.
* `SimpleGraph.IsGeneralizedLaplacian.apply_nonpos_of_ne`: the off-diagonal entries are nonpositive.
* `SimpleGraph.IsGeneralizedLaplacian.apply_eq_zero_of_not_reachable`: a generalized Laplacian is
  block diagonal over the connected components.
* `SimpleGraph.isGeneralizedLaplacian_neg_weightMatrix`,
  `SimpleGraph.isGeneralizedLaplacian_neg_adjMatrix`,
  `SimpleGraph.isGeneralizedLaplacian_lapMatrix`,
  `SimpleGraph.isGeneralizedLaplacian_laplacian_weightMatrix`: examples.
* `SimpleGraph.IsGeneralizedLaplacian.add`, `SimpleGraph.IsGeneralizedLaplacian.smul`,
  `SimpleGraph.IsGeneralizedLaplacian.add_diagonal`: closure properties.
* `SimpleGraph.IsGeneralizedLaplacian.submatrix`: restriction along an induced embedding.
* `SimpleGraph.isGeneralizedLaplacian_bot_iff`: the edgeless graph.
* `SimpleGraph.IsGeneralizedLaplacian.mul_dotProduct_mulVec_mul_le`: the form at `a ψ` for an
  eigenvector `ψ`, and `SimpleGraph.IsGeneralizedLaplacian.eq_of_adj_of_dotProduct_mulVec_mul_eq`:
  its equality case.

## References

* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Compact Textbooks in
  Mathematics, Birkhäuser, 2025, Definition 3.3.1 and Lemma 3.3.4.
* A. M. Duval and V. Reiner, *Perron–Frobenius type results and discrete versions of nodal domain
  theorems*, Linear Algebra Appl. 294 (1999), 259–268.
* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §7.3, p. 102.
* The definition also appears in B. Braams, `lean-ASGT`, `ASGT/LaplacianSpectra/NodalDomains.lean`
  (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Finset Matrix TauCeti.WeightedGraph

namespace SimpleGraph

variable {V W : Type*} (G : SimpleGraph V)

/-- A **generalized Laplacian** of `G`: a real symmetric matrix whose entries are negative at
adjacent vertices and zero at distinct nonadjacent vertices. The diagonal is arbitrary. -/
structure IsGeneralizedLaplacian (M : Matrix V V ℝ) : Prop where
  /-- A generalized Laplacian is symmetric. -/
  isHermitian : M.IsHermitian
  /-- The entries of a generalized Laplacian at adjacent vertices are negative. -/
  neg_of_adj : ∀ ⦃x y : V⦄, G.Adj x y → M x y < 0
  /-- The entries of a generalized Laplacian at distinct nonadjacent vertices vanish. -/
  eq_zero_of_not_adj : ∀ ⦃x y : V⦄, x ≠ y → ¬G.Adj x y → M x y = 0

variable {G} {M N : Matrix V V ℝ}

namespace IsGeneralizedLaplacian

/-- A generalized Laplacian is symmetric. -/
theorem isSymm (hM : G.IsGeneralizedLaplacian M) : M.IsSymm :=
  hM.isHermitian.isSymm

/-- Distinct vertices are adjacent exactly when the entry of a generalized Laplacian at them is
negative; so a generalized Laplacian determines its graph. -/
theorem adj_iff_apply_neg (hM : G.IsGeneralizedLaplacian M) {x y : V} (hxy : x ≠ y) :
    G.Adj x y ↔ M x y < 0 :=
  ⟨fun h ↦ hM.neg_of_adj h, fun h ↦ by_contra fun h' ↦ h.ne (hM.eq_zero_of_not_adj hxy h')⟩

/-- The off-diagonal entries of a generalized Laplacian are nonpositive. -/
theorem apply_nonpos_of_ne (hM : G.IsGeneralizedLaplacian M) {x y : V} (hxy : x ≠ y) :
    M x y ≤ 0 := by
  by_cases h : G.Adj x y
  · exact (hM.neg_of_adj h).le
  · exact (hM.eq_zero_of_not_adj hxy h).le

/-- A generalized Laplacian is block diagonal over the connected components of `G`: its entries
vanish at vertices in different components. -/
theorem apply_eq_zero_of_not_reachable (hM : G.IsGeneralizedLaplacian M) {x y : V}
    (h : ¬G.Reachable x y) : M x y = 0 :=
  hM.eq_zero_of_not_adj (fun hxy ↦ h (hxy ▸ Reachable.refl x)) fun hxy ↦ h hxy.reachable

/-- The sum of two generalized Laplacians is a generalized Laplacian. -/
theorem add (hM : G.IsGeneralizedLaplacian M) (hN : G.IsGeneralizedLaplacian N) :
    G.IsGeneralizedLaplacian (M + N) where
  isHermitian := hM.isHermitian.add hN.isHermitian
  neg_of_adj _ _ h := by simpa using add_neg (hM.neg_of_adj h) (hN.neg_of_adj h)
  eq_zero_of_not_adj _ _ hxy h := by
    simp [hM.eq_zero_of_not_adj hxy h, hN.eq_zero_of_not_adj hxy h]

/-- A positive multiple of a generalized Laplacian is a generalized Laplacian. -/
theorem smul (hM : G.IsGeneralizedLaplacian M) {c : ℝ} (hc : 0 < c) :
    G.IsGeneralizedLaplacian (c • M) where
  isHermitian := hM.isHermitian.smul (.all c)
  neg_of_adj _ _ h := by simpa using mul_neg_of_pos_of_neg hc (hM.neg_of_adj h)
  eq_zero_of_not_adj _ _ hxy h := by simp [hM.eq_zero_of_not_adj hxy h]

/-- Adding a diagonal matrix to a generalized Laplacian gives a generalized Laplacian. -/
theorem add_diagonal [DecidableEq V] (hM : G.IsGeneralizedLaplacian M) (p : V → ℝ) :
    G.IsGeneralizedLaplacian (M + diagonal p) where
  isHermitian := hM.isHermitian.add (isHermitian_diagonal p)
  neg_of_adj _ _ h := by simpa [diagonal_apply_ne _ h.ne] using hM.neg_of_adj h
  eq_zero_of_not_adj _ _ hxy h := by simp [diagonal_apply_ne _ hxy, hM.eq_zero_of_not_adj hxy h]

/-- Restricting a generalized Laplacian along an induced embedding of graphs (for instance an
isomorphism, or the inclusion of an induced subgraph) gives a generalized Laplacian. -/
theorem submatrix {H : SimpleGraph W} {M : Matrix W W ℝ} (hM : H.IsGeneralizedLaplacian M)
    (e : G ↪g H) : G.IsGeneralizedLaplacian (M.submatrix e e) where
  isHermitian := hM.isHermitian.submatrix e
  neg_of_adj _ _ h := hM.neg_of_adj (e.map_adj_iff.2 h)
  eq_zero_of_not_adj _ _ hne h :=
    hM.eq_zero_of_not_adj (e.injective.ne hne) (e.map_adj_iff.not.2 h)

end IsGeneralizedLaplacian

/-- The generalized Laplacians of the edgeless graph are the diagonal matrices. -/
theorem isGeneralizedLaplacian_bot_iff [DecidableEq V] :
    (⊥ : SimpleGraph V).IsGeneralizedLaplacian M ↔ ∃ d : V → ℝ, M = diagonal d := by
  refine ⟨fun h ↦ ⟨M.diag, (IsDiag.diagonal_diag fun x y hxy ↦
    h.eq_zero_of_not_adj hxy (by simp)).symm⟩, ?_⟩
  rintro ⟨d, rfl⟩
  exact ⟨isHermitian_diagonal d, by simp, fun x y hxy _ ↦ isDiag_diagonal d hxy⟩

variable (G)

/-- The negated weight matrix of positive edge weights is a generalized Laplacian. -/
theorem isGeneralizedLaplacian_neg_weightMatrix [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : G.IsGeneralizedLaplacian (-G.weightMatrix w) where
  isHermitian := isHermitian_iff_isSymm.mpr (isSymm_weightMatrix w).neg
  neg_of_adj _ _ h := by simpa [weightMatrix_apply_of_adj h] using hw _ h
  eq_zero_of_not_adj _ _ _ h := by simp [weightMatrix_apply_of_not_adj h]

/-- The negated adjacency matrix is a generalized Laplacian. -/
theorem isGeneralizedLaplacian_neg_adjMatrix [DecidableRel G.Adj] :
    G.IsGeneralizedLaplacian (-G.adjMatrix ℝ) := by
  simpa using G.isGeneralizedLaplacian_neg_weightMatrix (w := 1) fun _ _ ↦ one_pos

/-- The Laplacian is a generalized Laplacian. -/
theorem isGeneralizedLaplacian_lapMatrix [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.IsGeneralizedLaplacian (G.lapMatrix ℝ) := by
  rw [lapMatrix, degMatrix, sub_eq_neg_add]
  exact G.isGeneralizedLaplacian_neg_adjMatrix.add_diagonal _

/-- The weighted Laplacian of positive edge weights is a generalized Laplacian. -/
theorem isGeneralizedLaplacian_laplacian_weightMatrix [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    G.IsGeneralizedLaplacian (laplacian (G.weightMatrix w)) := by
  rw [laplacian_def, sub_eq_neg_add]
  exact (G.isGeneralizedLaplacian_neg_weightMatrix hw).add_diagonal _

variable {G}

/-- Let `M ψ = θ ψ` for a generalized Laplacian `M`, and let `a` take equal values at adjacent
vertices where `ψ` has the same strict sign. Then `M_xy (a_x - a_y)² ψ_x ψ_y` is at most twice the
difference between `θ` times the squared norm of `a ψ` and the form of `M` at `a ψ`. -/
private theorem IsGeneralizedLaplacian.mul_sub_sq_mul_mul_le [Fintype V]
    (hM : G.IsGeneralizedLaplacian M) {ψ a : V → ℝ} {θ : ℝ} (hψ : M *ᵥ ψ = θ • ψ)
    (ha : ∀ ⦃x y⦄, G.Adj x y → 0 < ψ x * ψ y → a x = a y) (x y : V) :
    M x y * (a x - a y) ^ 2 * (ψ x * ψ y) ≤
      2 * (θ * ((a * ψ) ⬝ᵥ (a * ψ)) - (a * ψ) ⬝ᵥ (M *ᵥ (a * ψ))) := by
  have hθ : (a * a * ψ) ⬝ᵥ (M *ᵥ ψ) = θ * ((a * ψ) ⬝ᵥ (a * ψ)) := by
    rw [hψ, dotProduct_smul, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun v _ ↦ by simp only [Pi.mul_apply]; ring
  -- The right side is the sum of these terms over all pairs, and every term is nonnegative.
  have hnonneg (x y : V) : 0 ≤ M x y * (a x - a y) ^ 2 * (ψ x * ψ y) := by
    by_cases hxy : x = y
    · simp [hxy]
    rcases lt_or_ge 0 (ψ x * ψ y) with hp | hp
    · by_cases hadj : G.Adj x y
      · simp [ha hadj hp]
      · simp [hM.eq_zero_of_not_adj hxy hadj]
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (hM.apply_nonpos_of_ne hxy) (sq_nonneg _)) hp
  rw [← hθ, ← hM.isSymm.sum_sum_mul_sub_sq_mul_mul]
  exact (single_le_sum (fun y _ ↦ hnonneg x y) (mem_univ y)).trans
    (single_le_sum (f := fun x ↦ ∑ y, M x y * (a x - a y) ^ 2 * (ψ x * ψ y))
      (fun x _ ↦ sum_nonneg fun y _ ↦ hnonneg x y) (mem_univ x))

/-- **The form of a generalized Laplacian at a product with an eigenvector.** Let `M ψ = θ ψ` for a
generalized Laplacian `M`, and let `a` take equal values at adjacent vertices where `ψ` has the
same strict sign. Then the form of `M` at `a ψ` is at most `θ` times the squared norm of `a ψ`. -/
theorem IsGeneralizedLaplacian.mul_dotProduct_mulVec_mul_le [Fintype V]
    (hM : G.IsGeneralizedLaplacian M) {ψ a : V → ℝ} {θ : ℝ} (hψ : M *ᵥ ψ = θ • ψ)
    (ha : ∀ ⦃x y⦄, G.Adj x y → 0 < ψ x * ψ y → a x = a y) :
    (a * ψ) ⬝ᵥ (M *ᵥ (a * ψ)) ≤ θ * ((a * ψ) ⬝ᵥ (a * ψ)) := by
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr h =>
    obtain ⟨x⟩ := h
    have := hM.mul_sub_sq_mul_mul_le hψ ha x x
    rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_mul] at this
    linarith

/-- **The equality case of the form at a product with an eigenvector.** Let `M ψ = θ ψ` for a
generalized Laplacian `M`, and let `a` take equal values at adjacent vertices where `ψ` has the
same strict sign. If the form of `M` at `a ψ` equals `θ` times the squared norm of `a ψ`, then `a`
takes equal values at any two adjacent vertices where `ψ` does not vanish. -/
theorem IsGeneralizedLaplacian.eq_of_adj_of_dotProduct_mulVec_mul_eq [Fintype V]
    (hM : G.IsGeneralizedLaplacian M) {ψ a : V → ℝ} {θ : ℝ} (hψ : M *ᵥ ψ = θ • ψ)
    (ha : ∀ ⦃x y⦄, G.Adj x y → 0 < ψ x * ψ y → a x = a y)
    (heq : (a * ψ) ⬝ᵥ (M *ᵥ (a * ψ)) = θ * ((a * ψ) ⬝ᵥ (a * ψ))) {x y : V} (hxy : G.Adj x y)
    (hx : ψ x ≠ 0) (hy : ψ y ≠ 0) : a x = a y := by
  rcases (mul_ne_zero hx hy).lt_or_gt with hneg | hpos
  · by_contra hne
    have h := hM.mul_sub_sq_mul_mul_le hψ ha x y
    rw [heq, sub_self, mul_zero] at h
    exact h.not_gt (mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (hM.neg_of_adj hxy) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hneg)
  · exact ha hxy hpos

end SimpleGraph
