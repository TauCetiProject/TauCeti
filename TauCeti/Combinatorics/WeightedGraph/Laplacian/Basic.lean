/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Algebra.BigOperators.Sym
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Weighted graphs and their Laplacians

A weighted graph on a vertex type `V` is a real matrix `W : Matrix V V ℝ` that is symmetric with
nonnegative entries (`TauCeti.IsWeightedGraph`). Loops, `0 < W i i`, are allowed; a loop counts
once in the degree. This file defines the weighted degree and the three Laplacians of a weight
matrix, together with the simple graph of its positive weights, and identifies the combinatorial
Laplacian of the adjacency matrix of a simple graph with Mathlib's `SimpleGraph.lapMatrix`. The
predicate `TauCeti.IsWeightedGraph` and the graph `TauCeti.WeightedGraph.positiveGraph` make sense
on an arbitrary vertex type; the degree and the Laplacians require `[Fintype V]`.

## Main definitions

* `TauCeti.IsWeightedGraph W`: `W` is symmetric with nonnegative entries.
* `TauCeti.WeightedGraph.degree W i = ∑ j, W i j`, the weighted degree.
* `TauCeti.WeightedGraph.laplacian W = D - W`, the combinatorial Laplacian, where `D` is the
  diagonal matrix of the degrees.
* `TauCeti.WeightedGraph.normalizedLaplacian W = D^{-1/2} L D^{-1/2}`, with the convention
  `(√0)⁻¹ = 0`, so a vertex of degree `0` gives a zero row and column.
* `TauCeti.WeightedGraph.randomWalkLaplacian W = D⁻¹ L`, again with `0⁻¹ = 0`.
* `TauCeti.WeightedGraph.positiveGraph W`: the simple graph with an edge between distinct `i` and
  `j` when `0 < W i j` or `0 < W j i`; loops are dropped.
* `TauCeti.WeightedGraph.offDiagVecMulVec p = vecMulVec p p - diagonal (p ^ 2)`, the weight
  matrix of the off-diagonal products `p_i p_j` of a vector `p`.

## Main results

* `TauCeti.WeightedGraph.normalizedLaplacian_mulVec_sqrt_degree`: with positive degrees, the
  vector of square roots of the degrees lies in the kernel of the normalized Laplacian.
* `TauCeti.WeightedGraph.sqrt_mul_dotProduct_sqrt_mul`: with nonnegative degrees, the
  substitution `u = D^{1/2} Y` carries the degree-weighted inner product `∑ᵢ dᵢ Yᵢ Zᵢ` to the dot
  product.
* `TauCeti.WeightedGraph.dotProduct_laplacian_mulVec_inv_sqrt_mul` and
  `TauCeti.WeightedGraph.dotProduct_normalizedLaplacian_mulVec_sqrt_mul`: the substitutions
  `f = D^{-1/2} u` and `u = D^{1/2} g` carry the quadratic forms of `L` and `𝓛` to each other.
* `TauCeti.WeightedGraph.normalizedLaplacian_apply_self_of_nonneg`: at a vertex of nonnegative
  degree, the diagonal entry is `(dᵢ - Wᵢᵢ) / dᵢ`.
* `TauCeti.WeightedGraph.trace_normalizedLaplacian_le`: the trace of the normalized Laplacian
  of a weighted graph is at most the number of vertices.
* `TauCeti.WeightedGraph.trace_normalizedLaplacian_eq_card`: without loops and with positive
  degrees, the trace of the normalized Laplacian equals the number of vertices.
* `TauCeti.WeightedGraph.isHermitian_normalizedLaplacian`: the normalized Laplacian of a
  symmetric weight matrix is symmetric.
* `TauCeti.WeightedGraph.apply_eq_zero_of_degree_eq_zero`: a vertex of degree `0` with
  nonnegative weights has only zero weights; in a weighted graph it is isolated in the graph of
  positive weights (`TauCeti.WeightedGraph.not_positiveGraph_adj_of_degree_eq_zero`).
* `TauCeti.WeightedGraph.degree_pos_of_ne_zero`, `TauCeti.WeightedGraph.sqrt_degree_pos_of_ne_zero`:
  with nonnegative weights, a nonzero degree and its square root are positive.
* `TauCeti.WeightedGraph.supp_nontrivial_iff_degree_ne_zero`: without loops, the connected
  component of a vertex in the graph of positive weights is nontrivial exactly when the vertex
  has nonzero degree.
* `SimpleGraph.laplacian_adjMatrix`: for a simple graph `G`, the Laplacian of its adjacency
  matrix is Mathlib's `G.lapMatrix ℝ`.
* `TauCeti.WeightedGraph.laplacian_mulVec_apply`: `(L f) i = ∑ j, W i j * (f i - f j)`, and hence
  `TauCeti.WeightedGraph.laplacian_mulVec_one`: the all-ones vector lies in the kernel of `L`
  (so, by linearity, does every constant vector).
* `TauCeti.WeightedGraph.rank_laplacian_lt_card`: on a nonempty vertex type, the rank of the
  Laplacian of any real matrix is less than the number of vertices.
* `TauCeti.WeightedGraph.laplacian_eq_sum_smul_edgeLapMatrix`: for real weights `w` on the
  unordered pairs, of any sign, the Laplacian is the sum over the unordered pairs `s(x, y)` of
  `w s(x, y) • (δ_x - δ_y) (δ_x - δ_y)ᵀ`.
* `TauCeti.WeightedGraph.dotProduct_laplacian_mulVec`: Green's identity
  `f ⬝ᵥ L g = ½ ∑ᵢ ∑ⱼ Wᵢⱼ (fᵢ - fⱼ)(gᵢ - gⱼ)` for a symmetric weight matrix.
* `TauCeti.WeightedGraph.dotProduct_laplacian_mulVec_self`: the quadratic form is half the
  weighted sum of squared differences.
* `TauCeti.WeightedGraph.posSemidef_laplacian_of_nonneg_offDiag`: symmetric weights with
  nonnegative off-diagonal entries give a positive semidefinite Laplacian.
* `TauCeti.WeightedGraph.posSemidef_laplacian`: the Laplacian of a weighted graph is positive
  semidefinite.
* `TauCeti.WeightedGraph.randomWalkLaplacian_eq_one_sub`: `L_rw = I - D⁻¹ W` when every degree
  is nonzero.
* `TauCeti.IsWeightedGraph.add_diagonal`: adding loops of nonnegative weight keeps a weighted
  graph.
* `TauCeti.WeightedGraph.degree_add`, `TauCeti.WeightedGraph.degree_diagonal` and
  `TauCeti.WeightedGraph.laplacian_add_diagonal`: degrees add, the degrees of a diagonal matrix
  are its entries, and adding loops `diagonal c` does not change the Laplacian.
* `SimpleGraph.isWeightedGraph_adjMatrix`, `SimpleGraph.degree_adjMatrix`: the adjacency matrix
  of `G` is a weighted graph, whose weighted degrees are the degrees of `G`.
* `SimpleGraph.positiveGraph_adjMatrix`: the graph of positive weights of the adjacency matrix of
  `G` is `G`.
* `TauCeti.WeightedGraph.isWeightedGraph_offDiagVecMulVec`,
  `TauCeti.WeightedGraph.degree_offDiagVecMulVec`: `offDiagVecMulVec p` is a weighted graph
  when `p` is nonnegative, and its vertex `i` has degree `p_i (∑ j, p_j - p_i)`.

## Implementation notes

The predicate `TauCeti.IsWeightedGraph` and its lemmas live in the namespace `TauCeti`; the other
declarations live in `TauCeti.WeightedGraph`, since `TauCeti.degree` is already the mapping
degree of a map of manifolds. The lemmas `isWeightedGraph_adjMatrix`, `degree_adjMatrix`,
`laplacian_adjMatrix` and `positiveGraph_adjMatrix`, whose first explicit argument is a simple
graph, live in the namespace `SimpleGraph`.

The definitions and original lemmas were written from scratch, with AI assistance (Claude).
The degree-zero Laplacian lemmas and normalized-Laplacian symmetry and scaling lemmas are
adapted from `ASGT/StandIns/KernelsAndSpectralMethods.lean` of lean-ASGT
(<https://github.com/bjbraams/lean-ASGT>), with AI assistance (Claude). The quadratic-form
splitting identities are adapted from `ASGT/StandIns/KernelsAndSpectralMethods/Cheeger.lean`
of the same source.

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, §§1.2 and 1.4.
* M. Fiedler, *Matrices and Graphs in Geometry*, Encyclopedia of Mathematics and its
  Applications 139, Cambridge University Press, 2011, §6.1.
-/

public section

open Finset Matrix

namespace TauCeti

variable {V : Type*}

/-- A weighted graph on `V`: a real matrix that is symmetric with nonnegative entries. Loops,
`0 < W i i`, are allowed. -/
structure IsWeightedGraph (W : Matrix V V ℝ) : Prop where
  /-- The weight matrix is symmetric. -/
  symm : W.IsSymm
  /-- Every weight is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ W i j

/-- A matrix is a weighted graph when it is symmetric with nonnegative entries. -/
theorem isWeightedGraph_iff {W : Matrix V V ℝ} :
    IsWeightedGraph W ↔ W.IsSymm ∧ ∀ i j, 0 ≤ W i j :=
  ⟨fun hW ↦ ⟨hW.symm, hW.nonneg⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The weights of a weighted graph are symmetric. -/
theorem IsWeightedGraph.apply_comm {W : Matrix V V ℝ} (hW : IsWeightedGraph W) (i j : V) :
    W i j = W j i :=
  hW.symm.apply j i

/-- The zero matrix is a weighted graph, with no edges. -/
@[simp] theorem isWeightedGraph_zero : IsWeightedGraph (0 : Matrix V V ℝ) :=
  ⟨isSymm_zero, fun _ _ ↦ le_rfl⟩

/-- Adding loops of nonnegative weight `diagonal c` to a weighted graph gives a weighted graph. -/
theorem IsWeightedGraph.add_diagonal [DecidableEq V] {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    {c : V → ℝ} (hc : ∀ i, 0 ≤ c i) : IsWeightedGraph (W + diagonal c) :=
  ⟨hW.symm.add (isSymm_diagonal c), fun i j ↦ add_nonneg (hW.nonneg i j) (by
    rw [diagonal_apply]
    split_ifs
    exacts [hc i, le_rfl])⟩

namespace WeightedGraph

section Fintype

variable [Fintype V]

/-- The weighted degree `dᵢ = ∑ⱼ Wᵢⱼ` of the vertex `i`; a loop counts once. -/
def degree (W : Matrix V V ℝ) (i : V) : ℝ := ∑ j, W i j

/-- The defining formula of the weighted degree. -/
theorem degree_def (W : Matrix V V ℝ) (i : V) : degree W i = ∑ j, W i j := (rfl)

/-- The degrees of the zero matrix vanish. -/
@[simp] theorem degree_zero : degree (0 : Matrix V V ℝ) = 0 := by
  ext i
  simp [degree_def]

/-- If the weights `W i j` at the vertex `i` are nonnegative, so is its degree. This applies
to every vertex of a weighted graph. -/
theorem degree_nonneg {W : Matrix V V ℝ} {i : V} (h : ∀ j, 0 ≤ W i j) : 0 ≤ degree W i :=
  sum_nonneg fun j _ ↦ h j

/-- A vertex of degree `0` whose weights `W i k` are nonnegative has only zero weights. -/
theorem apply_eq_zero_of_degree_eq_zero {W : Matrix V V ℝ} {i : V} (hW : ∀ k, 0 ≤ W i k)
    (h : degree W i = 0) (j : V) : W i j = 0 :=
  (sum_eq_zero_iff_of_nonneg fun k _ ↦ hW k).1 h j (mem_univ j)

/-- A vertex whose weights `W i k` are nonnegative and whose degree is nonzero has positive
degree. -/
theorem degree_pos_of_ne_zero {W : Matrix V V ℝ} {i : V} (hW : ∀ k, 0 ≤ W i k)
    (h : degree W i ≠ 0) : 0 < degree W i :=
  (degree_nonneg hW).lt_of_ne' h

/-- A vertex whose weights `W i k` are nonnegative and whose degree is nonzero has
`0 < √(degree W i)`. -/
theorem sqrt_degree_pos_of_ne_zero {W : Matrix V V ℝ} {i : V} (hW : ∀ k, 0 ≤ W i k)
    (h : degree W i ≠ 0) : 0 < √(degree W i) :=
  Real.sqrt_pos.2 (degree_pos_of_ne_zero hW h)

/-- For nonnegative degrees, the degree-weighted sum of squares is nonnegative. -/
theorem sum_degree_mul_sq_nonneg {W : Matrix V V ℝ} (hdeg : ∀ i, 0 ≤ degree W i)
    (u : V → ℝ) : 0 ≤ ∑ i, degree W i * u i ^ 2 :=
  sum_nonneg fun i _ ↦ mul_nonneg (hdeg i) (sq_nonneg _)

/-- The weighted degree is additive in the weight matrix. -/
@[simp] theorem degree_add (W W' : Matrix V V ℝ) : degree (W + W') = degree W + degree W' := by
  ext i
  simp only [degree_def, Matrix.add_apply, sum_add_distrib, Pi.add_apply]

variable [DecidableEq V]

/-- The combinatorial Laplacian `L = D - W` of a weight matrix, where `D` is the diagonal matrix
of the degrees. -/
def laplacian (W : Matrix V V ℝ) : Matrix V V ℝ := diagonal (degree W) - W

/-- The defining formula of the combinatorial Laplacian. -/
theorem laplacian_def (W : Matrix V V ℝ) : laplacian W = diagonal (degree W) - W := (rfl)

/-- The diagonal entries of the Laplacian: a loop does not contribute. -/
@[simp] theorem laplacian_apply_self (W : Matrix V V ℝ) (i : V) :
    laplacian W i i = degree W i - W i i := by
  simp [laplacian_def]

/-- The off-diagonal entries of the Laplacian are the negated weights. -/
@[simp] theorem laplacian_apply_of_ne (W : Matrix V V ℝ) {i j : V} (h : i ≠ j) :
    laplacian W i j = -W i j := by
  simp [laplacian_def, diagonal_apply_ne _ h]

/-- The Laplacian of the zero matrix is zero. -/
@[simp] theorem laplacian_zero : laplacian (0 : Matrix V V ℝ) = 0 := by
  simp [laplacian_def]

/-- The Laplacian applied to a function: `(L f) i = ∑ⱼ Wᵢⱼ (fᵢ - fⱼ)`. -/
theorem laplacian_mulVec_apply (W : Matrix V V ℝ) (f : V → ℝ) (i : V) :
    (laplacian W *ᵥ f) i = ∑ j, W i j * (f i - f j) := by
  rw [laplacian_def, sub_mulVec, Pi.sub_apply, mulVec_diagonal, degree_def, sum_mul]
  simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib]

/-- The all-ones vector lies in the kernel of the Laplacian; by linearity, so does every
constant vector. -/
@[simp] theorem laplacian_mulVec_one (W : Matrix V V ℝ) : laplacian W *ᵥ 1 = 0 := by
  ext i
  simp [laplacian_mulVec_apply]

/-- For every real matrix `W` indexed by a nonempty finite type, the Laplacian of `W` does not have
full rank, since it annihilates the constant vectors. -/
theorem rank_laplacian_lt_card [Nonempty V] (W : Matrix V V ℝ) :
    (laplacian W).rank < Fintype.card V :=
  (laplacian W).rank_lt_card_iff_exists_mulVec_eq_zero.2 ⟨1, one_ne_zero, laplacian_mulVec_one W⟩

/-- The Laplacian of a symmetric weight matrix is symmetric. -/
theorem isSymm_laplacian {W : Matrix V V ℝ} (hW : W.IsSymm) : (laplacian W).IsSymm :=
  (isSymm_diagonal _).sub hW

/-- A vertex of degree `0` whose weights are nonnegative gives a zero row of the Laplacian. -/
theorem laplacian_apply_of_degree_eq_zero_left {W : Matrix V V ℝ} {i : V} (hW : ∀ k, 0 ≤ W i k)
    (h : degree W i = 0) (j : V) : laplacian W i j = 0 := by
  have hW0 := apply_eq_zero_of_degree_eq_zero hW h
  rcases eq_or_ne i j with rfl | hij
  · simp [degree_def, hW0]
  · simp [hij, hW0]

/-- For a symmetric weight matrix, a vertex of degree `0` whose weights are nonnegative gives a
zero column of the Laplacian. -/
theorem laplacian_apply_of_degree_eq_zero_right {W : Matrix V V ℝ} (hW : W.IsSymm) {j : V}
    (hW' : ∀ k, 0 ≤ W j k) (h : degree W j = 0) (i : V) : laplacian W i j = 0 := by
  rw [(isSymm_laplacian hW).apply j i]
  exact laplacian_apply_of_degree_eq_zero_left hW' h i

/-- **Green's identity**: for a symmetric weight matrix, the Laplacian pairing of two functions is
half the weighted sum of the products of their differences,
`f ⬝ᵥ L g = ½ ∑ᵢ ∑ⱼ Wᵢⱼ (fᵢ - fⱼ)(gᵢ - gⱼ)`. In particular the quadratic form `f ⬝ᵥ L f` is half
the weighted sum of the squared differences. -/
theorem dotProduct_laplacian_mulVec {W : Matrix V V ℝ} (hW : W.IsSymm) (f g : V → ℝ) :
    f ⬝ᵥ (laplacian W *ᵥ g) = (∑ i, ∑ j, W i j * (f i - f j) * (g i - g j)) / 2 := by
  have h : f ⬝ᵥ (laplacian W *ᵥ g) = ∑ i, ∑ j, W i j * f i * (g i - g j) := by
    simp only [dotProduct, laplacian_mulVec_apply, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  -- Exchanging the two summation variables moves the factor `f` to the other end of each edge.
  have h' : f ⬝ᵥ (laplacian W *ᵥ g) = ∑ i, ∑ j, -(W i j * f j * (g i - g j)) := by
    rw [h, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hW.apply j i]; ring
  rw [eq_div_iff two_ne_zero, mul_two]
  nth_rw 1 [h]
  rw [h', ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

/-- For symmetric weights `W`, the quadratic form of `laplacian W` is half the weighted
sum of squared differences. -/
theorem dotProduct_laplacian_mulVec_self {W : Matrix V V ℝ} (hW : W.IsSymm) (f : V → ℝ) :
    f ⬝ᵥ (laplacian W *ᵥ f) = (∑ i, ∑ j, W i j * (f i - f j) ^ 2) / 2 := by
  simpa only [pow_two, mul_assoc] using dotProduct_laplacian_mulVec hW f f

/-- For real weights `w` on the unordered pairs of vertices, the Laplacian of the symmetric matrix
`w s(x, y)` is the weighted sum of the edge Laplacians `(δ_x - δ_y) (δ_x - δ_y)ᵀ` over all unordered
pairs `s(x, y)`. The weights may be negative. A loop has edge Laplacian zero. -/
theorem laplacian_eq_sum_smul_edgeLapMatrix (w : Sym2 V → ℝ) :
    laplacian (of fun x y ↦ w s(x, y)) = ∑ e : Sym2 V, w e • e.edgeLapMatrix ℝ := by
  have hsymm : (of fun x y ↦ w s(x, y)).IsSymm := IsSymm.ext fun x y ↦ congrArg w Sym2.eq_swap
  have hdiag : ∑ e ∈ (univ : Finset V).sym2 with ¬ e.IsDiag, w e • e.edgeLapMatrix ℝ =
      ∑ e : Sym2 V, w e • e.edgeLapMatrix ℝ := by
    rw [sym2_univ]
    exact sum_filter_of_ne fun e _ he hd ↦
      he (by rw [Sym2.edgeLapMatrix_of_isDiag ℝ hd, smul_zero])
  -- Compare the entries of twice both sides: Green's identity for two coordinate vectors is a sum
  -- over ordered pairs, which meets every unordered pair off the diagonal twice.
  have h2 : 2 • laplacian (of fun x y ↦ w s(x, y)) =
      2 • ∑ e : Sym2 V, w e • e.edgeLapMatrix ℝ := by
    rw [← hdiag, ← sum_sum_ite_eq_two_nsmul_sum_sym2]
    ext i j
    have hij := dotProduct_laplacian_mulVec hsymm (Pi.single i 1) (Pi.single j 1)
    rw [single_one_dotProduct, mulVec_single_one, col_apply] at hij
    rw [Matrix.smul_apply, hij, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    simp only [Matrix.sum_apply]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    split_ifs with hxy
    · simp [hxy]
    · simp [vecMulVec_apply, Pi.single_comm, mul_assoc, -Sym2.edgeLapMatrix_apply]
  exact Matrix.ext fun i j ↦ by simpa using congr($h2 i j)

/-- For symmetric weights with nonnegative off-diagonal entries, the Laplacian quadratic forms of
the two parts `(f - c)⁺` and `(f - c)⁻` of a function `f` about a level `c` sum to at most that
of `f`. -/
theorem dotProduct_laplacian_mulVec_max_add_le {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hWnonneg : ∀ i j, i ≠ j → 0 ≤ W i j) (f : V → ℝ) (c : ℝ) :
    (fun i ↦ max (f i - c) 0) ⬝ᵥ (laplacian W *ᵥ fun i ↦ max (f i - c) 0) +
      (fun i ↦ max (c - f i) 0) ⬝ᵥ (laplacian W *ᵥ fun i ↦ max (c - f i) 0) ≤
      f ⬝ᵥ (laplacian W *ᵥ f) := by
  simp only [dotProduct_laplacian_mulVec_self hW]
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ ?_) zero_le_two
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_add]
  rcases eq_or_ne i j with rfl | hij
  · simp
  refine mul_le_mul_of_nonneg_left ?_ (hWnonneg i j hij)
  simp only [max_def]
  split_ifs <;> nlinarith

omit [DecidableEq V] in
/-- The degree-weighted square sums of the two parts `(f - c)⁺` and `(f - c)⁻` of a function `f`
about a level `c` add up to `∑ᵢ dᵢ (fᵢ - c)²`. -/
theorem sum_degree_mul_max_sq_add (W : Matrix V V ℝ) (f : V → ℝ) (c : ℝ) :
    ∑ i, degree W i * max (f i - c) 0 ^ 2 + ∑ i, degree W i * max (c - f i) 0 ^ 2 =
      ∑ i, degree W i * f i ^ 2 - 2 * c * ∑ i, degree W i * f i + c ^ 2 * ∑ i, degree W i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hsplit : max (f i - c) 0 ^ 2 + max (c - f i) 0 ^ 2 = (f i - c) ^ 2 := by
    simp only [max_def]
    split_ifs <;> nlinarith
  rw [← mul_add, hsplit]
  ring

/-- Symmetric weights with nonnegative off-diagonal entries give a positive
semidefinite Laplacian. -/
theorem posSemidef_laplacian_of_nonneg_offDiag {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hWnonneg : ∀ i j, i ≠ j → 0 ≤ W i j) : (laplacian W).PosSemidef := by
  have hL : (laplacian W).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_laplacian hW)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hL fun f ↦ ?_
  rw [star_trivial, dotProduct_laplacian_mulVec_self hW]
  apply div_nonneg _ zero_le_two
  apply sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst j
    simp
  · exact mul_nonneg (hWnonneg i j hij) (sq_nonneg _)

/-- The Laplacian of a weighted graph with symmetric, nonnegative weights is
positive semidefinite. -/
theorem posSemidef_laplacian {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    (laplacian W).PosSemidef :=
  posSemidef_laplacian_of_nonneg_offDiag hW.symm (fun i j _ ↦ hW.nonneg i j)

/-- The normalized Laplacian `𝓛 = D^{-1/2} L D^{-1/2}`, with the convention `(√0)⁻¹ = 0`: a
vertex of degree `0` gives a zero row and column. -/
noncomputable def normalizedLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (fun i ↦ (√(degree W i))⁻¹) * laplacian W * diagonal (fun i ↦ (√(degree W i))⁻¹)

/-- The defining formula of the normalized Laplacian. -/
theorem normalizedLaplacian_def (W : Matrix V V ℝ) :
    normalizedLaplacian W =
      diagonal (fun i ↦ (√(degree W i))⁻¹) * laplacian W *
        diagonal (fun i ↦ (√(degree W i))⁻¹) := (rfl)

/-- The entries of the normalized Laplacian: `𝓛ᵢⱼ = Lᵢⱼ / (√dᵢ √dⱼ)`, read with `(√0)⁻¹ = 0`. -/
theorem normalizedLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    normalizedLaplacian W i j = (√(degree W i))⁻¹ * laplacian W i j * (√(degree W j))⁻¹ := by
  simp [normalizedLaplacian_def, diagonal_mul, mul_diagonal]

/-- With positive degrees, inverse square-root degree scaling cancels square-root degree
scaling on any vector. -/
theorem diagonal_inv_sqrt_degree_mulVec_sqrt_mul {W : Matrix V V ℝ}
    (hdeg : ∀ i, 0 < degree W i) (g : V → ℝ) :
    diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ (fun i ↦ √(degree W i) * g i) = g := by
  ext i
  simp [mulVec_diagonal, (Real.sqrt_pos.2 (hdeg i)).ne']

/-- The substitution `f = D^{-1/2} u` carries the quadratic form of the normalized Laplacian to
that of the combinatorial Laplacian: `fᵀ L f = uᵀ 𝓛 u`. This holds for every weight matrix, with
the convention `(√dᵢ)⁻¹ = 0` where `dᵢ ≤ 0`. -/
theorem dotProduct_laplacian_mulVec_inv_sqrt_mul (W : Matrix V V ℝ) (u : V → ℝ) :
    (fun i ↦ (√(degree W i))⁻¹ * u i) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ (√(degree W i))⁻¹ * u i) = u ⬝ᵥ (normalizedLaplacian W *ᵥ u) := by
  have hD : diagonal (fun i ↦ (√(degree W i))⁻¹) *ᵥ u = fun i ↦ (√(degree W i))⁻¹ * u i :=
    funext fun i ↦ mulVec_diagonal _ _ i
  have h := dotProduct_transpose_mul_mul_mulVec (diagonal fun i ↦ (√(degree W i))⁻¹)
    (laplacian W) (diagonal fun i ↦ (√(degree W i))⁻¹) u u
  rw [diagonal_transpose, ← normalizedLaplacian_def, hD] at h
  exact h.symm

/-- With positive degrees, the substitution `u = D^{1/2} g` carries the Laplacian quadratic form
to that of the normalized Laplacian: `uᵀ 𝓛 u = gᵀ L g`. -/
theorem dotProduct_normalizedLaplacian_mulVec_sqrt_mul {W : Matrix V V ℝ}
    (hdeg : ∀ i, 0 < degree W i) (g : V → ℝ) :
    (fun i ↦ √(degree W i) * g i) ⬝ᵥ
      (normalizedLaplacian W *ᵥ fun i ↦ √(degree W i) * g i) =
      g ⬝ᵥ (laplacian W *ᵥ g) := by
  simpa only [inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hdeg _)).ne'] using
    (dotProduct_laplacian_mulVec_inv_sqrt_mul W fun i ↦ √(degree W i) * g i).symm


omit [DecidableEq V] in
/-- With nonnegative degrees, the substitution `u = D^{1/2} Y` carries the degree-weighted inner
product `∑ᵢ dᵢ Yᵢ Zᵢ` to the dot product: `(D^{1/2} Y) ⬝ᵥ (D^{1/2} Z) = ∑ᵢ dᵢ Yᵢ Zᵢ`. -/
theorem sqrt_mul_dotProduct_sqrt_mul {W : Matrix V V ℝ} (hdeg : ∀ i, 0 ≤ degree W i)
    (Y Z : V → ℝ) :
    (fun i ↦ √(degree W i) * Y i) ⬝ᵥ (fun i ↦ √(degree W i) * Z i) =
      ∑ i, degree W i * Y i * Z i :=
  sum_congr rfl fun i _ ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hdeg i), mul_assoc]

omit [DecidableEq V] in
/-- For positive degrees, the degree-weighted inner product of `D^{-1/2} Y` and `D^{-1/2} Z`
is the dot product of `Y` and `Z`. -/
theorem sum_degree_mul_inv_sqrt_mul {W : Matrix V V ℝ} (hdeg : ∀ i, 0 < degree W i)
    (Y Z : V → ℝ) :
    ∑ i, degree W i * ((√(degree W i))⁻¹ * Y i) * ((√(degree W i))⁻¹ * Z i) = Y ⬝ᵥ Z := by
  rw [← sqrt_mul_dotProduct_sqrt_mul fun i ↦ (hdeg i).le]
  simp only [mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hdeg _)).ne']

/-- With positive degrees, the vector of square roots of the degrees lies in the kernel of the
normalized Laplacian. -/
@[simp] theorem normalizedLaplacian_mulVec_sqrt_degree {W : Matrix V V ℝ}
    (hdeg : ∀ i, 0 < degree W i) :
    normalizedLaplacian W *ᵥ (fun i ↦ √(degree W i)) = 0 := by
  have h1 := diagonal_inv_sqrt_degree_mulVec_sqrt_mul hdeg (1 : V → ℝ)
  simp only [Pi.one_apply, mul_one] at h1
  rw [normalizedLaplacian_def, ← mulVec_mulVec, h1, ← mulVec_mulVec, laplacian_mulVec_one,
    mulVec_zero]

/-- At a vertex of nonnegative degree, the diagonal entry of the normalized Laplacian is
`(dᵢ - Wᵢᵢ) / dᵢ`. -/
theorem normalizedLaplacian_apply_self_of_nonneg {W : Matrix V V ℝ} {i : V}
    (hd : 0 ≤ degree W i) :
    normalizedLaplacian W i i = (degree W i - W i i) / degree W i := by
  rw [normalizedLaplacian_apply, laplacian_apply_self]
  calc
    _ = (degree W i - W i i) * ((√(degree W i))⁻¹ * (√(degree W i))⁻¹) := by ring
    _ = (degree W i - W i i) / degree W i := by
      rw [← mul_inv, Real.mul_self_sqrt hd, div_eq_mul_inv]

/-- The trace `∑ᵢ ((dᵢ - Wᵢᵢ) / dᵢ)` of the normalized Laplacian of a weighted graph is at most the
number of vertices; a vertex of degree `0` contributes `0`. -/
theorem trace_normalizedLaplacian_le {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    (normalizedLaplacian W).trace ≤ Fintype.card V := by
  rw [trace]
  refine (sum_le_sum fun i _ ↦ (?_ : diag (normalizedLaplacian W) i ≤ 1)).trans_eq (by simp)
  rcases (degree_nonneg (hW.nonneg i)).eq_or_lt with hd | hd
  · simp [diag_apply, normalizedLaplacian_apply, ← hd]
  rw [diag_apply, normalizedLaplacian_apply_self_of_nonneg hd.le, div_le_one hd]
  linarith [hW.nonneg i i]

/-- Without loops and with positive degrees, every diagonal entry of the normalized Laplacian is
`1`, so its trace is the number of vertices. -/
theorem trace_normalizedLaplacian_eq_card {W : Matrix V V ℝ} (hdeg : ∀ i, 0 < degree W i)
    (hloop : ∀ i, W i i = 0) : (normalizedLaplacian W).trace = Fintype.card V := by
  rw [trace]
  refine (sum_congr rfl fun i _ ↦ (?_ : diag (normalizedLaplacian W) i = 1)).trans (by simp)
  simp [diag_apply, normalizedLaplacian_apply_self_of_nonneg (hdeg i).le, hloop, (hdeg i).ne']

/-- The normalized Laplacian of a symmetric weight matrix is symmetric. -/
theorem isHermitian_normalizedLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (normalizedLaplacian W).IsHermitian := by
  simpa [normalizedLaplacian_def] using isHermitian_conjTranspose_mul_mul
    (diagonal fun i ↦ (√(degree W i))⁻¹) (isHermitian_iff_isSymm.2 (isSymm_laplacian hW))

/-- For a weighted graph, the normalized Laplacian is `diag(s) L diag(s)` for every scaling `s`
with `s i = (√dᵢ)⁻¹` at the vertices of nonzero degree: the rows and columns of `L` at the
vertices of degree `0` vanish, so the values of `s` there do not matter. -/
theorem normalizedLaplacian_eq_diagonal_mul_laplacian_mul_diagonal {W : Matrix V V ℝ}
    (hW : IsWeightedGraph W)
    {s : V → ℝ} (hs : ∀ i, degree W i ≠ 0 → s i = (√(degree W i))⁻¹) :
    normalizedLaplacian W = diagonal s * laplacian W * diagonal s := by
  ext i j
  rw [normalizedLaplacian_apply, mul_diagonal, diagonal_mul]
  by_cases hi : degree W i = 0
  · simp [laplacian_apply_of_degree_eq_zero_left (hW.nonneg i) hi]
  by_cases hj : degree W j = 0
  · simp [laplacian_apply_of_degree_eq_zero_right hW.symm (hW.nonneg j) hj]
  rw [hs i hi, hs j hj]

/-- The normalized Laplacian of the zero matrix is zero. -/
@[simp] theorem normalizedLaplacian_zero : normalizedLaplacian (0 : Matrix V V ℝ) = 0 := by
  simp [normalizedLaplacian_def]

/-- A vertex of degree `0` gives a zero row of the normalized Laplacian. -/
@[simp] theorem normalizedLaplacian_apply_of_degree_eq_zero_left {W : Matrix V V ℝ} {i : V}
    (h : degree W i = 0) (j : V) : normalizedLaplacian W i j = 0 := by
  simp [normalizedLaplacian_apply, h]

/-- A vertex of degree `0` gives a zero column of the normalized Laplacian. -/
@[simp] theorem normalizedLaplacian_apply_of_degree_eq_zero_right {W : Matrix V V ℝ} {j : V}
    (h : degree W j = 0) (i : V) : normalizedLaplacian W i j = 0 := by
  simp [normalizedLaplacian_apply, h]

/-- The random-walk Laplacian `L_rw = D⁻¹ L`, with the convention `0⁻¹ = 0`: a vertex of degree `0`
gives a zero row. When every degree is nonzero, `L_rw = I - D⁻¹ W`; at a vertex of degree `0` the
row of `I - D⁻¹ W` is that of `I`, not zero. -/
noncomputable def randomWalkLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (fun i ↦ (degree W i)⁻¹) * laplacian W

/-- The defining formula of the random-walk Laplacian. -/
theorem randomWalkLaplacian_def (W : Matrix V V ℝ) :
    randomWalkLaplacian W = diagonal (fun i ↦ (degree W i)⁻¹) * laplacian W := (rfl)

/-- The entries of the random-walk Laplacian: `(L_rw)ᵢⱼ = Lᵢⱼ / dᵢ`, read with `0⁻¹ = 0`. -/
theorem randomWalkLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    randomWalkLaplacian W i j = (degree W i)⁻¹ * laplacian W i j := by
  simp [randomWalkLaplacian_def, diagonal_mul]

/-- The random-walk Laplacian of the zero matrix is zero. -/
@[simp] theorem randomWalkLaplacian_zero : randomWalkLaplacian (0 : Matrix V V ℝ) = 0 := by
  simp [randomWalkLaplacian_def]

/-- A vertex of degree `0` gives a zero row of the random-walk Laplacian. -/
@[simp] theorem randomWalkLaplacian_apply_of_degree_eq_zero {W : Matrix V V ℝ} {i : V}
    (h : degree W i = 0) (j : V) : randomWalkLaplacian W i j = 0 := by
  simp [randomWalkLaplacian_apply, h]

/-- When every degree is nonzero, the random-walk Laplacian is `L_rw = I - D⁻¹ W`. -/
theorem randomWalkLaplacian_eq_one_sub {W : Matrix V V ℝ} (h : ∀ i, degree W i ≠ 0) :
    randomWalkLaplacian W = 1 - diagonal (fun i ↦ (degree W i)⁻¹) * W := by
  rw [randomWalkLaplacian_def, laplacian_def, Matrix.mul_sub, diagonal_mul_diagonal,
    ← diagonal_one]
  simp only [inv_mul_cancel₀ (h _)]

/-- The degrees of a diagonal weight matrix are its diagonal entries: each vertex carries one
loop. -/
@[simp] theorem degree_diagonal (c : V → ℝ) : degree (diagonal c) = c := by
  ext i
  simp only [degree_def, diagonal_apply, sum_ite_eq, mem_univ, ite_true]

/-- Adding loops does not change the Laplacian: a loop raises the degree of its vertex and the
diagonal weight by the same amount. -/
@[simp] theorem laplacian_add_diagonal (W : Matrix V V ℝ) (c : V → ℝ) :
    laplacian (W + diagonal c) = laplacian W := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp only [laplacian_apply_self, degree_add, degree_diagonal, Pi.add_apply, Matrix.add_apply,
      diagonal_apply_eq, add_sub_add_right_eq_sub]
  · simp only [laplacian_apply_of_ne _ h, Matrix.add_apply, diagonal_apply_ne _ h, add_zero]

end Fintype

/-- The simple graph of the positive weights of `W`: distinct vertices `i` and `j` are adjacent
when `0 < W i j` or `0 < W j i`. Loops are dropped. -/
def positiveGraph (W : Matrix V V ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j ↦ 0 < W i j

/-- Adjacency in the graph of positive weights. -/
@[simp] theorem positiveGraph_adj {W : Matrix V V ℝ} {i j : V} :
    (positiveGraph W).Adj i j ↔ i ≠ j ∧ (0 < W i j ∨ 0 < W j i) :=
  SimpleGraph.fromRel_adj _ i j

/-- For a symmetric weight matrix, distinct vertices are adjacent in the graph of positive
weights exactly when their weight is positive. -/
theorem positiveGraph_adj_of_isSymm {W : Matrix V V ℝ} (hW : W.IsSymm) {i j : V} :
    (positiveGraph W).Adj i j ↔ i ≠ j ∧ 0 < W i j := by
  rw [positiveGraph_adj, hW.apply i j, or_self]

/-- The graph of positive weights of the zero matrix has no edges. -/
@[simp] theorem positiveGraph_zero : positiveGraph (0 : Matrix V V ℝ) = ⊥ := by
  ext i j
  simp

section Fintype

variable [Fintype V]

/-- In a weighted graph, a vertex of degree `0` is isolated in the graph of positive weights. -/
theorem not_positiveGraph_adj_of_degree_eq_zero {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    {i j : V} (h : degree W i = 0) : ¬(positiveGraph W).Adj i j := by
  rw [positiveGraph_adj_of_isSymm hW.symm, apply_eq_zero_of_degree_eq_zero (hW.nonneg i) h]
  exact fun h ↦ lt_irrefl _ h.2

/-- In a weighted graph without loops, the connected component of a vertex `v` in the graph of
positive weights has a second vertex exactly when `v` has nonzero degree. -/
theorem supp_nontrivial_iff_degree_ne_zero {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hloop : ∀ i, W i i = 0) {c : (positiveGraph W).ConnectedComponent} {v : V}
    (hv : v ∈ c.supp) : c.supp.Nontrivial ↔ degree W v ≠ 0 := by
  obtain rfl : (positiveGraph W).connectedComponentMk v = c := hv
  rw [SimpleGraph.nontrivial_supp_connectedComponentMk_iff, SimpleGraph.mem_support]
  constructor
  · rintro ⟨w, hw⟩ hd
    exact not_positiveGraph_adj_of_degree_eq_zero hW hd hw
  · intro hd
    obtain ⟨w, hw⟩ : ∃ w, 0 < W v w := by
      by_contra! h
      exact hd ((sum_nonpos fun w _ ↦ h w).antisymm (degree_nonneg (hW.nonneg v)))
    have hvw : v ≠ w := by
      rintro rfl
      exact (hloop v ▸ hw).false
    exact ⟨w, (positiveGraph_adj_of_isSymm hW.symm).mpr ⟨hvw, hw⟩⟩

end Fintype

section OffDiagVecMulVec

variable [DecidableEq V]

/-- The weight matrix of the off-diagonal products `p_i p_j` of a vector `p`: the off-diagonal
part `vecMulVec p p - diagonal (p ^ 2)` of the outer product of `p` with itself. For a nonnegative
`p` it is a weighted graph on the complete graph of the vertices where `p` is positive. -/
def offDiagVecMulVec (p : V → ℝ) : Matrix V V ℝ :=
  vecMulVec p p - diagonal fun i ↦ p i ^ 2

/-- The entries of `offDiagVecMulVec p` are `0` on the diagonal and `p_i p_j` off it. -/
theorem offDiagVecMulVec_apply (p : V → ℝ) (i j : V) :
    offDiagVecMulVec p i j = if i = j then 0 else p i * p j := by
  by_cases hij : i = j
  · subst hij
    simp [offDiagVecMulVec, vecMulVec_apply, sq]
  · simp [offDiagVecMulVec, vecMulVec_apply, hij]

/-- For a nonnegative vector `p`, `offDiagVecMulVec p` is a weighted graph. -/
theorem isWeightedGraph_offDiagVecMulVec {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsWeightedGraph (offDiagVecMulVec p) :=
  ⟨(IsSymm.ext fun i j ↦ by rw [vecMulVec_apply, vecMulVec_apply, mul_comm]).sub
      (isSymm_diagonal _), fun i j ↦ by
    rw [offDiagVecMulVec_apply]
    split_ifs
    exacts [le_rfl, mul_nonneg (hp i) (hp j)]⟩

/-- Vertex `i` of `offDiagVecMulVec p` has degree `p_i (∑ j, p_j - p_i)`; for a probability
vector `p` this is `p_i (1 - p_i)`. -/
theorem degree_offDiagVecMulVec [Fintype V] (p : V → ℝ) (i : V) :
    degree (offDiagVecMulVec p) i = p i * (∑ j, p j - p i) := by
  simp only [degree_def, offDiagVecMulVec, Matrix.sub_apply, vecMulVec_apply, diagonal_apply,
    sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
  ring

end OffDiagVecMulVec

end WeightedGraph

end TauCeti

namespace SimpleGraph

variable {V : Type*}

/-- The adjacency matrix of a simple graph is a weighted graph. -/
@[simp] theorem isWeightedGraph_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    TauCeti.IsWeightedGraph (G.adjMatrix ℝ) where
  symm := G.isSymm_adjMatrix
  nonneg i j := by
    rw [adjMatrix_apply]
    split_ifs <;> norm_num

section Fintype

variable [Fintype V]

/-- The weighted degree of the adjacency matrix of a simple graph is the degree of the graph. -/
@[simp] theorem degree_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    TauCeti.WeightedGraph.degree (G.adjMatrix ℝ) i = G.degree i := by
  simp [TauCeti.WeightedGraph.degree_def, adjMatrix_apply, G.degree_eq_sum_if_adj (R := ℝ) i]

/-- For a simple graph, the weighted Laplacian of its adjacency matrix is Mathlib's
`SimpleGraph.lapMatrix`. -/
@[simp] theorem laplacian_adjMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    TauCeti.WeightedGraph.laplacian (G.adjMatrix ℝ) = G.lapMatrix ℝ := by
  have h : TauCeti.WeightedGraph.degree (G.adjMatrix ℝ) = fun i ↦ (G.degree i : ℝ) :=
    funext G.degree_adjMatrix
  rw [TauCeti.WeightedGraph.laplacian_def, h, lapMatrix, degMatrix]

end Fintype

/-- The graph of positive weights of the adjacency matrix of a simple graph is the graph. -/
@[simp] theorem positiveGraph_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    TauCeti.WeightedGraph.positiveGraph (G.adjMatrix ℝ) = G := by
  ext i j
  simp only [TauCeti.WeightedGraph.positiveGraph_adj_of_isSymm G.isSymm_adjMatrix, adjMatrix_apply]
  by_cases h : G.Adj i j
  · simp [h, h.ne]
  · simp [h]

end SimpleGraph
