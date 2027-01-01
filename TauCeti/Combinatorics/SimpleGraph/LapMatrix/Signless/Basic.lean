/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Signed
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
public import TauCeti.Combinatorics.SimpleGraph.IncMatrix
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The signless Laplacian of a graph

The signless Laplacian of a finite simple graph is `Q = D + A`, the sum of the degree matrix and
the adjacency matrix. Its entries are `Q_{ii} = d(i)` and `Q_{ij} = A_{ij}` for `i ≠ j`, and its
quadratic form is `uᵀ Q u = ∑_{xy ∈ E} (u_x + u_y)²` over each semiring. Hence, over a linearly
ordered ring with trivial star, `Q` is positive semidefinite, and over a linearly and strictly
ordered ring, `Q u = 0` exactly when `u_x + u_y = 0` along every edge.

With the unsigned incidence matrix `U` (`SimpleGraph.unsignedIncMatrix`, the columns of
Mathlib's `incMatrix` at the edges), `Q = U Uᵀ` over each non-associative semiring. For a proper
`2`-colouring with sign matrix `S = diag(±1)`, `S L S = Q`, where `L` is the Laplacian.

## Main definitions

* `SimpleGraph.signlessLapMatrix`: the signless Laplacian `Q = D + A`.
* `SimpleGraph.signlessLapEigenvalues`: the eigenvalues `q₁ ≥ ⋯ ≥ qₙ` of the real signless
  Laplacian, with multiplicity, in nonincreasing order.
* `Sym2.edgeSignlessLapMatrix`: the endpoint indicator outer product over a semiring,
  with zero contribution on diagonal pairs; see `Sym2.edgeSignlessLapMatrix_mk` for the
  coordinate-sum formula.
* `SimpleGraph.signlessLapSpectrum`: the real eigenvalues of `Q` with multiplicity.

## Main results

* `SimpleGraph.trace_signlessLapMatrix_eq_twice_card_edges`:
  the trace of `Q` is twice the edge count.
* `SimpleGraph.card_signlessLapSpectrum`: the spectrum has one entry per vertex.
* `SimpleGraph.mem_signlessLapSpectrum_iff`: its support is the real matrix spectrum.
* `SimpleGraph.sum_signlessLapSpectrum`: its sum is twice the edge count.
* `SimpleGraph.signlessLapMatrix_apply_self`, `SimpleGraph.signlessLapMatrix_apply_of_ne`: the
  entries of `Q`, and `SimpleGraph.signlessLapMatrix_bot`: `Q = 0` for the empty graph.
* `SimpleGraph.isSymm_signlessLapMatrix`, `SimpleGraph.isHermitian_signlessLapMatrix`: `Q` is
  symmetric.
* `SimpleGraph.transpose_signlessLapMatrix`, `SimpleGraph.conjTranspose_signlessLapMatrix`:
  `Qᵀ = Q` and `Qᴴ = Q`, as simp lemmas.
* `SimpleGraph.signlessLapMatrix_mulVec_one`, `SimpleGraph.sum_signlessLapMatrix_apply`:
  the row sums of `Q` are twice the degrees.
* `SimpleGraph.signlessLapMatrix_apply_nonneg`: the entries of `Q` are nonnegative.
* `SimpleGraph.abs_lapMatrix_apply`: the entrywise absolute value of `L` is `Q`.
* `SimpleGraph.linfty_opNorm_le_two_mul_maxDegree_of_forall_norm_apply_le_signlessLapMatrix`:
  the row sums of `Q` bound the `L∞` operator norm of any matrix it dominates in entry norm.
* `SimpleGraph.signlessLapEigenvalues_le_two_mul_maxDegree`: the spectrum bound
  `spectrum.norm_le_norm_of_mem` bounds all eigenvalues of `Q` by twice the maximum degree.
* `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_self`: `uᵀ Q u = ∑_{xy ∈ E} (u_x + u_y)²`.
* `SimpleGraph.sum_sum_ite_adj_add_sq`: the sum of `(u x + u y)²` over ordered pairs of
  adjacent vertices is `2 uᵀ Q u`.
* `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_nonneg`: `0 ≤ xᵀ Q x` over a linearly ordered
  ring.
* `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_abs`: the identity
  `|u|ᵀ Q |u| = uᵀ L u + 2 ∑_{xy ∈ E} (|u_x u_y| + u_x u_y)`.
* `SimpleGraph.dotProduct_mulVec_lapMatrix_eq_signlessLapMatrix_abs_iff`: the two forms
  agree exactly when `u_x u_y ≤ 0` along every edge `xy`.
* `SimpleGraph.posSemidef_signlessLapMatrix`: `Q` is positive semidefinite over a linearly
  ordered ring with trivial star.
* `SimpleGraph.signlessLapMatrix_mulVec_eq_zero_iff`: over a linearly and strictly ordered ring,
  `Q u = 0` if and only if `u_x + u_y = 0` for every edge `xy`.
* `SimpleGraph.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff`: over a linearly and strictly
  ordered ring, `Q` has a nonzero null vector exactly when some connected component is bipartite.
* `SimpleGraph.unsignedIncMatrix_mul_transpose`: `U Uᵀ = Q`.
* `SimpleGraph.signlessLapMatrix_eq_sum_edgeSignlessLapMatrix`: the signless Laplacian
  over an additive commutative monoid with one is the sum of its edge contributions.
* `Sym2.posSemidef_edgeSignlessLapMatrix`: the signless edge contribution is positive
  semidefinite over a star-ordered ring.
* `SimpleGraph.signDiagonal_mul_lapMatrix_mul_signDiagonal`: `S L S = Q` for the sign matrix `S`
  of a proper `2`-colouring.
* `SimpleGraph.IsBipartite.charpoly_lapMatrix_eq_charpoly_signlessLapMatrix`: for a bipartite
  graph, `L` and `Q` have the same characteristic polynomial.
* `SimpleGraph.degMatrix_sub_signedAdjMatrix_eq_sum`: for a signing `s`, `D - A_s` is the sum of
  the edge Laplacians of the edges signed `1` and the signless edge contributions of the others.
* `SimpleGraph.signlessLapEigenvalues_nonneg`: the signless Laplacian eigenvalues are nonnegative.
* `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_le`: the Rayleigh bound `xᵀ Q x ≤ q₁ xᵀ x`.

The second-moment identity `SimpleGraph.sum_map_sq_signlessLapSpectrum` is adapted from
`ASGT/LineSystemsAndSwitching/SpectralDetermination.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.1, p. 1,
  and §1.3, including the proof of Proposition 1.3.10, p. 8; Proposition 3.9.1(ii), for the bound
  on the largest eigenvalue of `Q` by a degree sum along an edge.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer Universitext (2014), introduction to
  Chapter 7, p. 87, and Lemma 7.7, p. 93.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 7.8.1, p. 217.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Operator

namespace Sym2

variable {V : Type*}

/-- The signless edge contribution of a pair `e`: the matrix whose entry is `1` when `e` is not
diagonal and both indices are endpoints of `e`, and `0` otherwise. It is `0` on diagonal pairs. -/
noncomputable def edgeSignlessLapMatrix (e : Sym2 V) (R : Type*) [Zero R] [One R] : Matrix V V R :=
  open scoped Classical in
  Matrix.of fun i j ↦ if ¬ e.IsDiag ∧ i ∈ e ∧ j ∈ e then 1 else 0

/-- Entries of the signless edge contribution are guarded endpoint indicators. -/
@[simp]
theorem edgeSignlessLapMatrix_apply (e : Sym2 V) (R : Type*) [Zero R] [One R] (i j : V) :
    e.edgeSignlessLapMatrix R i j =
      (open scoped Classical in if ¬ e.IsDiag ∧ i ∈ e ∧ j ∈ e then 1 else 0) := by
  rfl

/-- The signless edge contribution vanishes on diagonal pairs. -/
@[simp]
theorem edgeSignlessLapMatrix_of_isDiag {e : Sym2 V} (R : Type*) [Zero R] [One R]
    (he : e.IsDiag) : e.edgeSignlessLapMatrix R = 0 := by
  ext i j
  simp [he]

/-- On a nondiagonal pair, the signless contribution is the outer product of its endpoint
indicator vector over a multiplicative type with zero and one. -/
theorem edgeSignlessLapMatrix_of_not_isDiag {e : Sym2 V} (R : Type*) [MulZeroOneClass R]
    (he : ¬ e.IsDiag) :
    e.edgeSignlessLapMatrix R =
      vecMulVec ((e : Set V).indicator (1 : V → R)) ((e : Set V).indicator (1 : V → R)) := by
  classical
  ext i j
  by_cases hi : i ∈ e <;> by_cases hj : j ∈ e <;>
    simp [he, hi, hj, vecMulVec_apply, SetLike.mem_coe]

/-- At distinct endpoints, the signless edge contribution is the outer product of
`eₓ + eᵧ` with itself. -/
@[simp]
theorem edgeSignlessLapMatrix_mk [DecidableEq V] (R : Type*) [MulZeroOneClass R] [Add R]
    [Std.LawfulIdentity (· + · : R → R → R) 0]
    {x y : V} (hxy : x ≠ y) :
    (s(x, y) : Sym2 V).edgeSignlessLapMatrix R =
      vecMulVec (Pi.single x 1 + Pi.single y 1) (Pi.single x 1 + Pi.single y 1) := by
  let : AddZeroClass R :=
    { zero_add := Std.LawfulLeftIdentity.left_id
      add_zero := Std.LawfulRightIdentity.right_id }
  rw [edgeSignlessLapMatrix_of_not_isDiag R (mk_isDiag_iff.not.mpr hxy)]
  have hind : (s(x, y) : Set V).indicator (1 : V → R) = Pi.single x 1 + Pi.single y 1 := by
    rw [Sym2.coe_mk, Set.insert_eq]
    exact (Set.indicator_union_of_disjoint (Set.disjoint_singleton.mpr hxy) (1 : V → R)).trans
      (by rw [Set.indicator_singleton, Set.indicator_singleton]; rfl)
  rw [hind]

/-- Every signless edge contribution is positive semidefinite over a star-ordered ring. -/
theorem posSemidef_edgeSignlessLapMatrix (e : Sym2 V) (R : Type*) [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] : (e.edgeSignlessLapMatrix R).PosSemidef := by
  classical
  induction e using Sym2.ind with | _ x y =>
    rcases eq_or_ne x y with rfl | hxy
    · rw [edgeSignlessLapMatrix_of_isDiag R (mk_isDiag_iff.mpr rfl)]
      exact Matrix.PosSemidef.zero
    · rw [edgeSignlessLapMatrix_mk R hxy]
      have h := posSemidef_vecMulVec_self_star (Pi.single x 1 + Pi.single y 1 : V → R)
      simpa only [star_add, Pi.star_single, star_one] using h

end Sym2

namespace SimpleGraph

variable {V : Type*}

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signless Laplacian `Q = D + A` of a simple graph: the sum of the degree matrix and the
adjacency matrix. -/
def signlessLapMatrix (R : Type*) [AddMonoidWithOne R] : Matrix V V R :=
  G.degMatrix R + G.adjMatrix R

/-- The signless Laplacian is the degree matrix plus the adjacency matrix. -/
theorem signlessLapMatrix_def (R : Type*) [AddMonoidWithOne R] :
    G.signlessLapMatrix R = G.degMatrix R + G.adjMatrix R :=
  (rfl)

section Sum

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
  [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]

/-- The signless Laplacian of a disjoint union is block diagonal. -/
theorem signlessLapMatrix_sum (R : Type*) [AddMonoidWithOne R] :
    (G ⊕g H).signlessLapMatrix R =
      fromBlocks (G.signlessLapMatrix R) 0 0 (H.signlessLapMatrix R) := by
  simp only [signlessLapMatrix_def, adjMatrix_sum, degMatrix_sum, fromBlocks_add, add_zero]

end Sum

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {H : SimpleGraph W} [DecidableRel H.Adj] in
/-- An isomorphism carries the signless Laplacian to the signless Laplacian. -/
theorem Iso.reindex_signlessLapMatrix {R : Type*} [AddMonoidWithOne R] (e : G ≃g H) :
    (G.signlessLapMatrix R).reindex e e = H.signlessLapMatrix R := by
  rw [signlessLapMatrix_def, signlessLapMatrix_def, ← e.reindex_degMatrix,
    ← e.reindex_adjMatrix R]
  ext i j
  simp

/-- The trace of the signless Laplacian is twice the number of edges of `G`. -/
theorem trace_signlessLapMatrix_eq_twice_card_edges (R : Type*) [NonAssocSemiring R] :
    (G.signlessLapMatrix R).trace = 2 * (G.edgeFinset.card : R) := by
  calc
    (G.signlessLapMatrix R).trace = ((∑ v, G.degree v : ℕ) : R) := by
      rw [signlessLapMatrix_def, trace_add, trace_adjMatrix, add_zero]
      rw [degMatrix, trace_diagonal, Nat.cast_sum]
    _ = 2 * (G.edgeFinset.card : R) := by
      rw [G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- The diagonal of the signless Laplacian is the degree sequence. -/
@[simp]
theorem signlessLapMatrix_apply_self {R : Type*} [AddMonoidWithOne R] (i : V) :
    G.signlessLapMatrix R i i = G.degree i := by
  simp [signlessLapMatrix, degMatrix]

/-- Off the diagonal, the signless Laplacian agrees with the adjacency matrix. -/
@[simp]
theorem signlessLapMatrix_apply_of_ne {R : Type*} [AddMonoidWithOne R] {i j : V} (h : i ≠ j) :
    G.signlessLapMatrix R i j = G.adjMatrix R i j := by
  simp [signlessLapMatrix, degMatrix, h]

/-- The signless Laplacian of the empty graph is zero. -/
@[simp]
theorem signlessLapMatrix_bot (R : Type*) [AddMonoidWithOne R] :
    (⊥ : SimpleGraph V).signlessLapMatrix R = 0 := by
  simp [signlessLapMatrix_def]

/-- Each entry of the signless Laplacian is nonnegative. -/
theorem signlessLapMatrix_apply_nonneg {R : Type*} [AddMonoidWithOne R] [Preorder R]
    [AddLeftMono R] [ZeroLEOneClass R] (i j : V) : 0 ≤ G.signlessLapMatrix R i j := by
  by_cases h : i = j
  · subst j
    rw [signlessLapMatrix_apply_self]
    rw [← nsmul_one]
    exact nsmul_nonneg zero_le_one _
  · rw [signlessLapMatrix_apply_of_ne _ h]
    exact G.adjMatrix_apply_nonneg i j

/-- The entrywise absolute value of `G.lapMatrix R` is `G.signlessLapMatrix R`. -/
@[simp] theorem abs_lapMatrix_apply {R : Type*} [AddGroupWithOne R] [Lattice R]
    [AddLeftMono R] [ZeroLEOneClass R] (i j : V) :
    |G.lapMatrix R i j| = G.signlessLapMatrix R i j := by
  by_cases h : i = j
  · subst j
    simp [abs_of_nonneg (Nat.cast_nonneg' (α := R) (G.degree i))]
  · rw [G.lapMatrix_apply_of_ne h, abs_neg, abs_of_nonneg (G.adjMatrix_apply_nonneg i j),
      signlessLapMatrix_apply_of_ne _ h]

/-- The signless Laplacian is symmetric. -/
theorem isSymm_signlessLapMatrix (R : Type*) [AddMonoidWithOne R] :
    (G.signlessLapMatrix R).IsSymm :=
  (G.isSymm_degMatrix R).add G.isSymm_adjMatrix

/-- The signless Laplacian is Hermitian. -/
theorem isHermitian_signlessLapMatrix (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (G.signlessLapMatrix R).IsHermitian :=
  (G.isHermitian_degMatrix R).add (G.isHermitian_adjMatrix R)

/-- The transpose of the signless Laplacian is the signless Laplacian. -/
@[simp]
theorem transpose_signlessLapMatrix {R : Type*} [AddMonoidWithOne R] :
    (G.signlessLapMatrix R)ᵀ = G.signlessLapMatrix R :=
  (G.isSymm_signlessLapMatrix R).eq

/-- The conjugate transpose of the signless Laplacian is the signless Laplacian. -/
@[simp]
theorem conjTranspose_signlessLapMatrix {R : Type*} [NonAssocSemiring R] [StarRing R] :
    (G.signlessLapMatrix R)ᴴ = G.signlessLapMatrix R :=
  (G.isHermitian_signlessLapMatrix R).eq

/-- The `i`-th entry of `Q u` is the sum of `u i + u j` over the neighbours `j` of `i`. -/
theorem signlessLapMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] (u : V → R) (i : V) :
    (G.signlessLapMatrix R *ᵥ u) i = ∑ j ∈ G.neighborFinset i, (u i + u j) := by
  rw [signlessLapMatrix, add_mulVec, Pi.add_apply, degMatrix_mulVec_apply,
    adjMatrix_mulVec_apply, sum_add_distrib, sum_const, card_neighborFinset_eq_degree,
    nsmul_eq_mul]

/-- The row sums of the signless Laplacian are twice the degrees: `Q 𝟙 = 2 d`. -/
theorem signlessLapMatrix_mulVec_one {R : Type*} [NonAssocSemiring R] :
    G.signlessLapMatrix R *ᵥ (fun _ ↦ 1) = fun i ↦ 2 * (G.degree i : R) := by
  ext i
  simp [signlessLapMatrix, add_mulVec, degMatrix_mulVec_apply, two_mul]

/-- The sum of the entries in row `i` of the signless Laplacian is twice the degree of `i`. -/
@[simp] theorem sum_signlessLapMatrix_apply {R : Type*} [NonAssocSemiring R] (i : V) :
    ∑ j, G.signlessLapMatrix R i j = 2 * (G.degree i : R) := by
  simpa only [Matrix.mulVec_apply_eq_sum, mul_one] using
    congrFun (G.signlessLapMatrix_mulVec_one (R := R)) i

/-- A matrix whose entry norms are bounded by the signless Laplacian has
`L∞` operator norm at most twice the maximum degree. -/
theorem linfty_opNorm_le_two_mul_maxDegree_of_forall_norm_apply_le_signlessLapMatrix
    {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {A : Matrix V V 𝕜}
    (hA : ∀ i j, ‖A i j‖ ≤ G.signlessLapMatrix ℝ i j) :
    ‖A‖ ≤ 2 * (G.maxDegree : ℝ) := by
  refine Matrix.linfty_opNorm_le_of_sum_norm_le (by positivity) fun i ↦ ?_
  calc
    _ ≤ ∑ j, G.signlessLapMatrix ℝ i j := sum_le_sum fun j _ ↦ hA i j
    _ = 2 * (G.degree i : ℝ) := G.sum_signlessLapMatrix_apply i
    _ ≤ 2 * (G.maxDegree : ℝ) := by gcongr; exact G.degree_le_maxDegree i

/-- The quadratic form of the signless Laplacian: `uᵀ Q u = ∑_{xy ∈ E} (u_x + u_y)²`. -/
theorem dotProduct_mulVec_signlessLapMatrix_self {R : Type*} [Semiring R] (u : V → R) :
    u ⬝ᵥ (G.signlessLapMatrix R *ᵥ u) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ (u x + u y) ^ 2,
        fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e := by
  rw [signlessLapMatrix, add_mulVec, dotProduct_add, dotProduct_mulVec_degMatrix_self,
    dotProduct_mulVec_adjMatrix, sum_sum_ite_adj_eq_sum_edgeFinset, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y => simp only [Sym2.lift_mk]; noncomm_ring

/-- The sum of `(u x + u y)²` over the ordered pairs of adjacent vertices is `2 uᵀ Q u`. -/
theorem sum_sum_ite_adj_add_sq {R : Type*} [Semiring R] (u : V → R) :
    (∑ x, ∑ y, if G.Adj x y then (u x + u y) ^ 2 else 0) =
      2 * u ⬝ᵥ (G.signlessLapMatrix R *ᵥ u) := by
  rw [sum_sum_ite_adj_eq_sum_edgeFinset, dotProduct_mulVec_signlessLapMatrix_self, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => simp only [Sym2.lift_mk]; rw [add_comm (u y) (u x), two_mul]

/-- The quadratic form of the signless Laplacian is nonnegative: `0 ≤ xᵀ Q x` for every vector
`x` over a linearly ordered ring. -/
theorem dotProduct_mulVec_signlessLapMatrix_nonneg {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (x : V → R) : 0 ≤ x ⬝ᵥ (G.signlessLapMatrix R *ᵥ x) := by
  rw [dotProduct_mulVec_signlessLapMatrix_self]
  refine sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b => rw [Sym2.lift_mk]; exact sq_nonneg _

section Abs

variable {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]

/-- The signless Laplacian form at the entrywise absolute value, over a linearly ordered
commutative ring: `|u|ᵀ Q |u|` is the Laplacian form `uᵀ L u` plus
`2 ∑_{xy ∈ E} (|u_x u_y| + u_x u_y)`. -/
theorem dotProduct_mulVec_signlessLapMatrix_abs (u : V → R) :
    |u| ⬝ᵥ (G.signlessLapMatrix R *ᵥ |u|) = u ⬝ᵥ (G.lapMatrix R *ᵥ u) +
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ |u x * u y| + u x * u y,
        fun _ _ ↦ by dsimp only; rw [mul_comm]⟩ e := by
  rw [dotProduct_mulVec_signlessLapMatrix_self, dotProduct_mulVec_lapMatrix_self, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk, Pi.abs_apply, abs_mul]
    linear_combination sq_abs (u x) + sq_abs (u y)

omit [Fintype V] [DecidableEq V] in
/-- Each edge term `|u_x u_y| + u_x u_y` of `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_abs`
is nonnegative. -/
private theorem lift_abs_mul_add_mul_nonneg (u : V → R) (e : Sym2 V) :
    0 ≤ Sym2.lift ⟨fun x y ↦ |u x * u y| + u x * u y,
      fun _ _ ↦ by dsimp only; rw [mul_comm]⟩ e := by
  induction e using Sym2.ind with | _ x y =>
    exact neg_le_iff_add_nonneg'.mp (neg_abs_le _)

/-- Over a linearly ordered commutative ring, `uᵀ L u = |u|ᵀ Q |u|` exactly when `u_x u_y ≤ 0`
along every edge `xy`. -/
theorem dotProduct_mulVec_lapMatrix_eq_signlessLapMatrix_abs_iff (u : V → R) :
    u ⬝ᵥ (G.lapMatrix R *ᵥ u) = |u| ⬝ᵥ (G.signlessLapMatrix R *ᵥ |u|) ↔
      ∀ ⦃x y⦄, G.Adj x y → u x * u y ≤ 0 := by
  have hs := fun e (_ : e ∈ G.edgeFinset) ↦ lift_abs_mul_add_mul_nonneg u e
  rw [dotProduct_mulVec_signlessLapMatrix_abs, left_eq_add, two_mul,
    add_eq_zero_iff_of_nonneg_left (sum_nonneg hs) (sum_nonneg hs), and_self,
    sum_eq_zero_iff_of_nonneg hs]
  refine ⟨fun h x y hxy ↦ ?_, fun h e he ↦ ?_⟩
  · have hxy := h s(x, y) (mem_edgeFinset.2 hxy)
    rw [Sym2.lift_mk] at hxy
    exact abs_eq_neg_self.mp (eq_neg_of_add_eq_zero_left hxy)
  · induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.lift_mk]
      rw [abs_of_nonpos (h (mem_edgeFinset.1 he)), neg_add_cancel]

end Abs

/-- The signless Laplacian is positive semidefinite over a linearly ordered ring with trivial
star. -/
theorem posSemidef_signlessLapMatrix (R : Type*) [Ring R] [LinearOrder R] [IsOrderedRing R]
    [StarRing R] [TrivialStar R] : (G.signlessLapMatrix R).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (G.isHermitian_signlessLapMatrix R) fun u ↦ by
    rw [star_trivial]; exact G.dotProduct_mulVec_signlessLapMatrix_nonneg u

/-- Over a linearly and strictly ordered ring, `Q u = 0` exactly when `u_x + u_y = 0` along every
edge `xy`. -/
theorem signlessLapMatrix_mulVec_eq_zero_iff {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (u : V → R) :
    G.signlessLapMatrix R *ᵥ u = 0 ↔ ∀ ⦃x y⦄, G.Adj x y → u x + u y = 0 := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (u ⬝ᵥ ·) h
    simp only [dotProduct_zero, dotProduct_mulVec_signlessLapMatrix_self] at h0
    have := (sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ x y => rw [Sym2.lift_mk]; exact sq_nonneg _).1
      h0 s(x, y) (mem_edgeFinset.2 hxy)
    simpa using this
  · ext i
    rw [signlessLapMatrix_mulVec_apply, Pi.zero_apply]
    exact sum_eq_zero fun j hj ↦ h ((mem_neighborFinset _ _ _).1 hj)

/-- **The kernel of the signless Laplacian and bipartite components.** Over a linearly and
strictly ordered ring, the signless Laplacian `Q` has a nonzero null vector exactly when some
connected component of the graph is bipartite. -/
theorem exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (∃ u : V → R, u ≠ 0 ∧ G.signlessLapMatrix R *ᵥ u = 0) ↔
      ∃ c : G.ConnectedComponent, (G.induce c.supp).IsBipartite := by
  simp only [signlessLapMatrix_mulVec_eq_zero_iff]
  exact G.exists_ne_zero_forall_adj_add_eq_zero_iff

/-- The unsigned incidence matrix `U` satisfies `U Uᵀ = Q`. -/
@[simp]
theorem unsignedIncMatrix_mul_transpose (R : Type*) [NonAssocSemiring R] :
    G.unsignedIncMatrix R * (G.unsignedIncMatrix R)ᵀ = G.signlessLapMatrix R := by
  rw [unsignedIncMatrix_mul_transpose_eq_incMatrix_mul_transpose]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [incMatrix_mul_transpose_diag, signlessLapMatrix_apply_self]
  rw [signlessLapMatrix_apply_of_ne _ hij, adjMatrix_apply, Matrix.mul_apply]
  simp only [transpose_apply]
  split_ifs with ha
  · simp only [incMatrix_apply_mul_incMatrix_apply]
    rw [G.incidenceSet_inter_incidenceSet_of_adj ha, sum_eq_single s(i, j)
      (fun e _ he ↦ Set.indicator_of_notMem he _) (fun h ↦ (h (mem_univ _)).elim)]
    simp
  · exact sum_eq_zero fun e _ ↦ G.incMatrix_apply_mul_incMatrix_apply_of_not_adj hij ha

/-- The signless Laplacian is the sum of its edge contributions over `G.edgeFinset`. -/
theorem signlessLapMatrix_eq_sum_edgeSignlessLapMatrix (R : Type*) [AddCommMonoidWithOne R] :
    G.signlessLapMatrix R = ∑ e ∈ G.edgeFinset, e.edgeSignlessLapMatrix R := by
  classical
  have h : G.signlessLapMatrix ℕ = ∑ e ∈ G.edgeFinset, e.edgeSignlessLapMatrix ℕ := by
    rw [← G.unsignedIncMatrix_mul_transpose]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, unsignedIncMatrix_apply, Matrix.sum_apply]
    rw [← sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)
      (fun e ↦ (if i ∈ e then 1 else 0 : ℕ) * (if j ∈ e then 1 else 0))]
    refine sum_congr rfl fun e he ↦ ?_
    rw [Sym2.edgeSignlessLapMatrix_of_not_isDiag ℕ (G.not_isDiag_of_mem_edgeFinset he)]
    simp only [vecMulVec_apply, Set.indicator_apply, Pi.one_apply, SetLike.mem_coe]
  ext i j
  calc
    G.signlessLapMatrix R i j = (G.signlessLapMatrix ℕ i j : R) := by
      rcases eq_or_ne i j with rfl | hn
      · simp only [signlessLapMatrix_apply_self, Nat.cast_id]
      · simp only [signlessLapMatrix_apply_of_ne _ hn, adjMatrix_apply]
        split_ifs <;> simp
    _ = _ := by
      rw [h, Matrix.sum_apply, Matrix.sum_apply, Nat.cast_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      simp only [Sym2.edgeSignlessLapMatrix_apply]
      split_ifs <;> simp

/-- **Sign conjugation.** For a proper `2`-colouring `c` with sign matrix
`S = diag(if c x then -1 else 1)`, the conjugate `S L S` of the Laplacian is the signless
Laplacian. -/
theorem signDiagonal_mul_lapMatrix_mul_signDiagonal (R : Type*) [NonAssocRing R]
    (c : G.Coloring Bool) :
    diagonal (fun x ↦ if c x then (-1 : R) else 1) * G.lapMatrix R *
      diagonal (fun x ↦ if c x then (-1 : R) else 1) = G.signlessLapMatrix R := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [lapMatrix_apply_self, signlessLapMatrix_apply_self]
    cases c i <;> simp
  · rw [G.lapMatrix_apply_of_ne hij, signlessLapMatrix_apply_of_ne _ hij]
    by_cases ha : G.Adj i j
    · have hc := c.valid ha
      simp only [adjMatrix_apply, ha, ↓reduceIte]
      revert hc
      cases c i <;> cases c j <;> simp
    · simp [adjMatrix_apply, ha]

variable {G} in
/-- For a bipartite graph, the Laplacian and the signless Laplacian have the same
characteristic polynomial over any commutative ring. -/
theorem IsBipartite.charpoly_lapMatrix_eq_charpoly_signlessLapMatrix (hG : G.IsBipartite)
    (R : Type*) [CommRing R] :
    (G.lapMatrix R).charpoly = (G.signlessLapMatrix R).charpoly := by
  obtain ⟨c⟩ := hG
  let c' : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
  have hS : diagonal (fun x ↦ if c' x then (-1 : R) else 1) *
      diagonal (fun x ↦ if c' x then (-1 : R) else 1) = 1 := by
    let ε : V → ℤˣ := fun x ↦ if c' x then -1 else 1
    have hε (x : V) : (ε x : R) = if c' x then -1 else 1 := by
      unfold ε
      split <;> simp
    simpa only [hε] using TauCeti.diagonal_intCast_units_mul_self (R := R) ε
  rw [← G.signDiagonal_mul_lapMatrix_mul_signDiagonal R c', charpoly_mul_comm,
    ← Matrix.mul_assoc, hS, Matrix.one_mul]

/-- **The signed Laplacian as a sum of edge contributions.** For a signing `s` of `G`, the
signed Laplacian `D - A_s` is the sum over the edges `e` of the edge Laplacian of `e` where
`s e = 1` and of the signless edge contribution of `e` where `s e = -1`. -/
theorem degMatrix_sub_signedAdjMatrix_eq_sum (R : Type*) [NonAssocRing R] (s : G.edgeSet → ℤˣ) :
    G.degMatrix R - (G.signedAdjMatrix s).map (Int.castRingHom R) =
      ∑ e : G.edgeSet, (if s e = 1 then (e : Sym2 V).edgeLapMatrix R
        else (e : Sym2 V).edgeSignlessLapMatrix R) := by
  ext i j
  have hent (e : G.edgeSet) :
      (if s e = 1 then (e : Sym2 V).edgeLapMatrix R else (e : Sym2 V).edgeSignlessLapMatrix R) i j =
        if i ∈ (e : Sym2 V) ∧ j ∈ (e : Sym2 V) then (if i = j then 1 else -(s e : R)) else 0 := by
    have he := G.not_isDiag_of_mem_edgeSet e.property
    rcases Int.units_eq_one_or (s e) with h | h
    · simp only [h, ↓reduceIte, Sym2.edgeLapMatrix_apply, he, not_false_eq_true, true_and,
        Units.val_one, Int.cast_one]
      -- The edge Laplacian decides its entries classically.
      convert rfl
    · simp [h, he]
  simp only [Matrix.sum_apply, hent, Matrix.sub_apply, map_apply, degMatrix, diagonal_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [signedAdjMatrix_apply_self]
    simp only [and_self, ↓reduceIte, map_zero, sub_zero]
    rw [sum_boole, ← G.card_incidenceSet_eq_degree i, ← Fintype.card_subtype]
    exact congrArg _ <| Fintype.card_congr <| Equiv.symm <|
      (Equiv.subtypeEquivRight fun _ ↦ G.edge_mem_incidenceSet_iff.symm).trans
        (Equiv.subtypeSubtypeEquivSubtype (G.incidenceSet_subset i ·))
  · simp only [hij, ↓reduceIte, zero_sub, Sym2.mem_and_mem_iff hij]
    by_cases hadj : G.Adj i j
    · rw [signedAdjMatrix_apply_of_adj s hadj]
      rw [Fintype.sum_eq_single ⟨s(i, j), G.mem_edgeSet.2 hadj⟩]
      · simp
      · intro e he
        rw [ite_eq_right fun h ↦ he (Subtype.ext h)]
    · rw [signedAdjMatrix_apply_of_not_adj s hadj, map_zero, neg_zero]
      refine (Fintype.sum_eq_zero _ fun e ↦ ite_eq_right fun h ↦ hadj ?_).symm
      exact G.mem_edgeSet.1 (h ▸ e.property)

/-- The eigenvalues of the real signless Laplacian of `G`, counted with multiplicity. -/
noncomputable def signlessLapSpectrum : Multiset ℝ :=
  (G.signlessLapMatrix ℝ).charpoly.roots

/-- The signless Laplacian spectrum consists of the roots of its characteristic polynomial. -/
@[simp ←] theorem signlessLapSpectrum_eq_roots_charpoly :
    G.signlessLapSpectrum = (G.signlessLapMatrix ℝ).charpoly.roots := (rfl)

/-- The signless Laplacian spectrum has one entry for each vertex, counting multiplicity. -/
@[simp] theorem card_signlessLapSpectrum : G.signlessLapSpectrum.card = Fintype.card V := by
  rw [G.signlessLapSpectrum_eq_roots_charpoly,
    ← (G.isHermitian_signlessLapMatrix ℝ).splits_charpoly.natDegree_eq_card_roots,
    charpoly_natDegree_eq_dim]

/-- Membership in the signless Laplacian eigenvalue multiset is membership in the real matrix
spectrum. -/
@[simp] theorem mem_signlessLapSpectrum_iff {μ : ℝ} :
    μ ∈ G.signlessLapSpectrum ↔ μ ∈ spectrum ℝ (G.signlessLapMatrix ℝ) := by
  rw [G.signlessLapSpectrum_eq_roots_charpoly, Polynomial.mem_roots (charpoly_monic _).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

/-- The signless Laplacian eigenvalues sum to twice the number of edges of `G`. -/
@[simp] theorem sum_signlessLapSpectrum :
    G.signlessLapSpectrum.sum = 2 * (G.edgeFinset.card : ℝ) := by
  rw [G.signlessLapSpectrum_eq_roots_charpoly,
    ← trace_eq_sum_roots_charpoly_of_splits (G.isHermitian_signlessLapMatrix ℝ).splits_charpoly,
    G.trace_signlessLapMatrix_eq_twice_card_edges ℝ]

/-! ### The sorted eigenvalues -/

/-- The eigenvalues of the real signless Laplacian, listed in nonincreasing order with
multiplicity: index `0` carries the largest one. -/
noncomputable def signlessLapEigenvalues : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀

/-- The defining formula of `SimpleGraph.signlessLapEigenvalues`. -/
theorem signlessLapEigenvalues_def :
    G.signlessLapEigenvalues = (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀ := (rfl)

/-- The signless Laplacian eigenvalues are listed in nonincreasing order. -/
theorem signlessLapEigenvalues_antitone : Antitone G.signlessLapEigenvalues :=
  (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_antitone

/-- The signless Laplacian spectrum is the multiset of entries in the sorted eigenvalue list. -/
theorem signlessLapSpectrum_eq_map_signlessLapEigenvalues :
    G.signlessLapSpectrum = Finset.univ.val.map G.signlessLapEigenvalues := by
  rw [G.signlessLapSpectrum_eq_roots_charpoly, G.signlessLapEigenvalues_def]
  simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
    (G.isHermitian_signlessLapMatrix ℝ).roots_charpoly_eq_eigenvalues₀

/-- The signless Laplacian eigenvalues are nonnegative, since `Q` is positive semidefinite. -/
theorem signlessLapEigenvalues_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ G.signlessLapEigenvalues i :=
  (G.posSemidef_signlessLapMatrix ℝ).eigenvalues₀_nonneg i

/-- **The variational upper bound for the largest signless Laplacian eigenvalue.** For every real
vector `x`, the quadratic form `xᵀ Q x` is at most `q₁ · xᵀ x`. -/
theorem dotProduct_mulVec_signlessLapMatrix_le [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) ≤
      G.signlessLapEigenvalues ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  simpa [signlessLapEigenvalues_def] using
    ((G.isHermitian_signlessLapMatrix ℝ).re_star_dotProduct_mulVec_mem_Icc x).2

/-- Each sorted eigenvalue of `G.signlessLapMatrix ℝ` is at most twice the maximum vertex degree.
For a graph with an edge this is a consequence of Brouwer–Haemers, *Spectra of Graphs*,
Proposition 3.9.1(ii), which bounds the largest eigenvalue by the largest degree sum along an
edge. -/
theorem signlessLapEigenvalues_le_two_mul_maxDegree (i : Fin (Fintype.card V)) :
    G.signlessLapEigenvalues i ≤ 2 * (G.maxDegree : ℝ) := by
  have hspec : G.signlessLapEigenvalues i ∈ spectrum ℝ (G.signlessLapMatrix ℝ) :=
    (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_mem_spectrum_real i
  have hrow (v w : V) : ‖G.signlessLapMatrix ℝ v w‖ ≤ G.signlessLapMatrix ℝ v w := by
    rw [Real.norm_eq_abs, abs_of_nonneg (G.signlessLapMatrix_apply_nonneg v w)]
  exact (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hspec).trans
    (G.linfty_opNorm_le_two_mul_maxDegree_of_forall_norm_apply_le_signlessLapMatrix hrow))

/-- The sum of the squares of the signless Laplacian eigenvalues is `∑ᵥ dᵥ² + 2m`, where `m` is
the number of edges. -/
@[simp]
theorem sum_map_sq_signlessLapSpectrum :
    (G.signlessLapSpectrum.map (· ^ 2)).sum = ∑ v, (G.degree v : ℝ) ^ 2 + 2 * #G.edgeFinset := by
  have h := G.trace_sq_degMatrix_add_smul_adjMatrix ℝ 1
  rw [one_smul, ← signlessLapMatrix_def, one_pow, one_mul] at h
  rw [signlessLapSpectrum_eq_map_signlessLapEigenvalues, Multiset.map_map,
    signlessLapEigenvalues_def, ← h]
  exact ((G.isHermitian_signlessLapMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow 2).trans
    RCLike.re_to_real

variable {W : Type*} [Fintype W] [DecidableEq W] {G} {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Isomorphic graphs have the same signless Laplacian spectrum. -/
theorem Iso.signlessLapSpectrum_eq (e : G ≃g H) :
    G.signlessLapSpectrum = H.signlessLapSpectrum := by
  rw [signlessLapSpectrum_eq_roots_charpoly, signlessLapSpectrum_eq_roots_charpoly,
    ← e.reindex_signlessLapMatrix, charpoly_reindex]

end SimpleGraph
