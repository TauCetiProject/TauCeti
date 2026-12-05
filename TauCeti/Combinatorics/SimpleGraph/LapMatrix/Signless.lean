/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.IncMatrix
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite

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
  entries of `Q`.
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
* `SimpleGraph.posSemidef_signlessLapMatrix`: `Q` is positive semidefinite over a linearly
  ordered ring with trivial star.
* `SimpleGraph.signlessLapMatrix_mulVec_eq_zero_iff`: over a linearly and strictly ordered ring,
  `Q u = 0` if and only if `u_x + u_y = 0` for every edge `xy`.
* `SimpleGraph.exists_ne_zero_forall_adj_add_eq_zero_iff`: over a nontrivial linearly ordered
  additive group, a nonzero function whose values add to zero along every edge exists exactly
  when some connected component is bipartite; hence
  `SimpleGraph.exists_ne_zero_signlessLapMatrix_mulVec_eq_zero_iff`: `Q` has a nonzero null
  vector exactly when some connected component is bipartite.
* `SimpleGraph.unsignedIncMatrix_mul_transpose`: `U Uᵀ = Q`.
* `SimpleGraph.signlessLapMatrix_eq_sum_edgeSignlessLapMatrix`: the signless Laplacian
  over an additive commutative monoid with one is the sum of its edge contributions.
* `Sym2.posSemidef_edgeSignlessLapMatrix`: the signless edge contribution is positive
  semidefinite over a star-ordered ring.
* `SimpleGraph.signDiagonal_mul_lapMatrix_mul_signDiagonal`: `S L S = Q` for the sign matrix `S`
  of a proper `2`-colouring.
* `SimpleGraph.signlessLapEigenvalues_nonneg`: the signless Laplacian eigenvalues are nonnegative.

The bipartite-component results are adapted from `ASGT/GraphSpectra/SpectralTheory.lean`
(`eq_zero_of_reachable_of_forall_adj_add_eq_zero` and
`ConnectedComponent.isBipartite_of_exists_ne_zero_of_forall_adj_add_eq_zero`) of the project
`lean-ASGT` (https://github.com/bjbraams/lean-ASGT).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.1, p. 1,
  and §1.3, including the proof of Proposition 1.3.10, p. 8.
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

/-- The signless edge contribution is zero on diagonal pairs and has entry one exactly
 when both indices are endpoints of a nondiagonal pair. -/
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
    simp [lapMatrix, degMatrix, abs_of_nonneg (Nat.cast_nonneg' (α := R) (G.degree i))]
  · have hL : G.lapMatrix R i j = -G.adjMatrix R i j := by
      simp [lapMatrix, degMatrix, h]
    rw [hL, abs_neg, abs_of_nonneg (G.adjMatrix_apply_nonneg i j),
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

/-- The signless Laplacian is positive semidefinite. -/
theorem posSemidef_signlessLapMatrix (R : Type*) [Ring R] [LinearOrder R] [IsOrderedRing R]
    [StarRing R] [TrivialStar R] : (G.signlessLapMatrix R).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (G.isHermitian_signlessLapMatrix R) fun u ↦ ?_
  rw [star_trivial, dotProduct_mulVec_signlessLapMatrix_self]
  refine sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y => rw [Sym2.lift_mk]; exact sq_nonneg _

/-- `Q u = 0` exactly when `u_x + u_y = 0` along every edge `xy`. -/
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

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
variable {G} in
/-- A function whose values add to zero along every edge vanishes throughout the connected
component of each of its zeros. -/
theorem Reachable.eq_zero_of_forall_adj_add_eq_zero {R : Type*} [AddZeroClass R] {u : V → R}
    {x y : V} (h : G.Reachable x y) (hu : ∀ ⦃a b⦄, G.Adj a b → u a + u b = 0) (hx : u x = 0) :
    u y = 0 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (by simpa [hx] using hu hadj)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
variable {G} in
/-- If a function with values in a linearly ordered additive monoid adds to zero
along every edge and does not vanish at some vertex of a connected component, then that
component is bipartite: the sign of the function is a proper `2`-colouring of it. -/
theorem ConnectedComponent.isBipartite_induce_supp_of_forall_adj_add_eq_zero {R : Type*}
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] (c : G.ConnectedComponent)
    {u : V → R} (hu : ∀ ⦃a b⦄, G.Adj a b → u a + u b = 0) {x : V} (hx : x ∈ c.supp)
    (hux : u x ≠ 0) : (G.induce c.supp).IsBipartite := by
  have hne (y : c.supp) : u y ≠ 0 := fun hy ↦ hux <|
    (ConnectedComponent.eq.mp (y.property.trans hx.symm)).eq_zero_of_forall_adj_add_eq_zero hu hy
  refine ⟨Coloring.mk (fun y ↦ if 0 < u y then 0 else 1) fun {a b} hab ↦ ?_⟩
  have hab' : u a + u b = 0 := hu (induce_adj.mp hab)
  -- Two values of the same strict sign cannot add to zero.
  rcases (hne a).lt_or_gt with ha | ha
  · have hb : 0 < u (b : V) := (hne b).lt_or_gt.resolve_left fun hb ↦
      ((add_le_of_nonpos_left ha.le).trans_lt hb).ne hab'
    simp [ha.not_gt, hb]
  · have hb : ¬0 < u (b : V) := fun hb ↦
      (hb.trans_le (le_add_of_nonneg_left ha.le)).ne' hab'
    simp [ha, hb]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Bipartite components and sign-alternating functions.** Over a nontrivial linearly ordered
additive group, a graph carries a nonzero function whose values add to zero along every edge
exactly when some connected component of the graph is bipartite. -/
theorem exists_ne_zero_forall_adj_add_eq_zero_iff {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] [Nontrivial R] :
    (∃ u : V → R, u ≠ 0 ∧ ∀ ⦃a b⦄, G.Adj a b → u a + u b = 0) ↔
      ∃ c : G.ConnectedComponent, (G.induce c.supp).IsBipartite := by
  refine ⟨fun ⟨u, hu0, hu⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hu0
    exact ⟨G.connectedComponentMk x,
      (G.connectedComponentMk x).isBipartite_induce_supp_of_forall_adj_add_eq_zero hu rfl hx⟩
  · obtain ⟨r, hr⟩ := exists_ne (0 : R)
    obtain ⟨ε, hε, hε1⟩ := hc.exists_sign (R := ℤ)
    obtain ⟨x, hx⟩ := c.nonempty_supp
    classical
    refine ⟨fun v ↦ if h : v ∈ c.supp then ε ⟨v, h⟩ • r else 0, Function.ne_iff.mpr ⟨x, ?_⟩,
      fun a b hab ↦ ?_⟩
    · rcases hε1 ⟨x, hx⟩ with h | h <;> simp [hx, h, hr]
    · by_cases ha : a ∈ c.supp
      · have hb : b ∈ c.supp := (c.mem_supp_congr_adj hab).mp ha
        simp only [ha, hb, dite_true, ← add_smul,
          hε (induce_adj.mpr hab : (G.induce c.supp).Adj ⟨a, ha⟩ ⟨b, hb⟩), neg_add_cancel,
          zero_smul]
      · have hb : b ∉ c.supp := fun hb ↦ ha ((c.mem_supp_congr_adj hab).mpr hb)
        simp [ha, hb]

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
  · have hL : G.lapMatrix R i i = G.degree i := by simp [lapMatrix, degMatrix]
    rw [hL, signlessLapMatrix_apply_self]
    cases c i <;> simp
  · have hL : G.lapMatrix R i j = -G.adjMatrix R i j := by simp [lapMatrix, degMatrix, hij]
    rw [hL, signlessLapMatrix_apply_of_ne _ hij]
    by_cases ha : G.Adj i j
    · have hc := c.valid ha
      simp only [adjMatrix_apply, ha, ↓reduceIte]
      revert hc
      cases c i <;> cases c j <;> simp
    · simp [adjMatrix_apply, ha]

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

/-- Each sorted eigenvalue of `G.signlessLapMatrix ℝ` is at most twice the maximum vertex degree.
See Brouwer–Haemers, *Spectra of Graphs*, Corollary 3.9.2. -/
theorem signlessLapEigenvalues_le_two_mul_maxDegree (i : Fin (Fintype.card V)) :
    G.signlessLapEigenvalues i ≤ 2 * (G.maxDegree : ℝ) := by
  have hspec : G.signlessLapEigenvalues i ∈ spectrum ℝ (G.signlessLapMatrix ℝ) :=
    (G.isHermitian_signlessLapMatrix ℝ).eigenvalues₀_mem_spectrum_real i
  have hrow (v w : V) : ‖G.signlessLapMatrix ℝ v w‖ ≤ G.signlessLapMatrix ℝ v w := by
    rw [Real.norm_eq_abs, abs_of_nonneg (G.signlessLapMatrix_apply_nonneg v w)]
  exact (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hspec).trans
    (G.linfty_opNorm_le_two_mul_maxDegree_of_forall_norm_apply_le_signlessLapMatrix hrow))

end SimpleGraph
