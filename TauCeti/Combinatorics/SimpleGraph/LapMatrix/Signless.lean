/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.IncMatrix
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm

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
* `SimpleGraph.edgeLapMatrix` and `SimpleGraph.edgeSignlessLapMatrix`: outer products of the
  difference and sum, respectively, of the coordinate vectors at the endpoints of an edge.

## Main results

* `SimpleGraph.signlessLapMatrix_apply_self`, `SimpleGraph.signlessLapMatrix_apply_of_ne`: the
  entries of `Q`.
* `SimpleGraph.isSymm_signlessLapMatrix`, `SimpleGraph.isHermitian_signlessLapMatrix`: `Q` is
  symmetric.
* `SimpleGraph.transpose_signlessLapMatrix`, `SimpleGraph.conjTranspose_signlessLapMatrix`:
  `Qᵀ = Q` and `Qᴴ = Q`, as simp lemmas.
* `SimpleGraph.signlessLapMatrix_mulVec_one`: `Q 𝟙 = 2 d`.
* `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_self`: `uᵀ Q u = ∑_{xy ∈ E} (u_x + u_y)²`.
* `SimpleGraph.posSemidef_signlessLapMatrix`: `Q` is positive semidefinite over a linearly
  ordered ring with trivial star.
* `SimpleGraph.signlessLapMatrix_mulVec_eq_zero_iff`: over a linearly and strictly ordered ring,
  `Q u = 0` if and only if `u_x + u_y = 0` for every edge `xy`.
* `SimpleGraph.unsignedIncMatrix_mul_transpose`: `U Uᵀ = Q`.
* `SimpleGraph.lapMatrix_eq_sum_edgeLapMatrix` and
  `SimpleGraph.signlessLapMatrix_eq_sum_edgeSignlessLapMatrix`: the two Laplacians are sums
  of their edge outer products, using the unsigned incidence factorization for the signless case.
* `SimpleGraph.posSemidef_edgeLapMatrix` and `SimpleGraph.posSemidef_edgeSignlessLapMatrix`:
  the edge outer products are positive semidefinite over a star-ordered ring.
* `SimpleGraph.signDiagonal_mul_lapMatrix_mul_signDiagonal`: `S L S = Q` for the sign matrix `S`
  of a proper `2`-colouring.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.1, p. 1,
  and the proof of Proposition 1.3.10, p. 8.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer Universitext (2014), introduction to
  Chapter 7, p. 87, and Lemma 7.7, p. 93.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 7.8.1, p. 217.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*}

/-- The contribution of an unordered edge to the Laplacian: the outer product of the
difference of its endpoint coordinate vectors with itself. -/
noncomputable def edgeLapMatrix (R : Type*) [NonAssocRing R] : Sym2 V → Matrix V V R :=
  open scoped Classical in
  Sym2.lift ⟨fun x y ↦
    vecMulVec (Pi.single x 1 - Pi.single y 1) (Pi.single x 1 - Pi.single y 1), fun x y ↦ by
      classical
      dsimp only
      rw [← neg_sub (Pi.single x 1 : V → R) (Pi.single y 1), neg_vecMulVec, vecMulVec_neg,
        neg_neg]⟩

/-- The contribution of an unordered edge to the signless Laplacian: the outer product of the
sum of its endpoint coordinate vectors with itself. -/
noncomputable def edgeSignlessLapMatrix (R : Type*) [AddZeroClass R] [One R] [Mul R] :
    Sym2 V → Matrix V V R :=
  open scoped Classical in
  Sym2.lift ⟨fun x y ↦
    vecMulVec (Pi.single x 1 + Pi.single y 1) (Pi.single x 1 + Pi.single y 1),
    fun _ _ ↦ congrArg (fun u ↦ vecMulVec u u) (funext fun i ↦ by
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp only [zero_add, add_zero])⟩

/-- The edge Laplacian of `s(x, y)` is the outer product of `eₓ - eᵧ` with itself. -/
@[simp]
theorem edgeLapMatrix_mk [DecidableEq V] (R : Type*) [NonAssocRing R] (x y : V) :
    edgeLapMatrix R s(x, y) =
      vecMulVec (Pi.single x 1 - Pi.single y 1) (Pi.single x 1 - Pi.single y 1) := by
  cases Subsingleton.elim (inferInstance : DecidableEq V) (Classical.decEq V)
  rfl

/-- The signless edge Laplacian of `s(x, y)` is the outer product of `eₓ + eᵧ` with itself. -/
@[simp]
theorem edgeSignlessLapMatrix_mk [DecidableEq V] (R : Type*) [AddZeroClass R] [One R] [Mul R]
    (x y : V) :
    edgeSignlessLapMatrix R s(x, y) =
      vecMulVec (Pi.single x 1 + Pi.single y 1) (Pi.single x 1 + Pi.single y 1) := by
  cases Subsingleton.elim (inferInstance : DecidableEq V) (Classical.decEq V)
  rfl

/-- For distinct endpoints, the edge Laplacians agree on the diagonal and have opposite
entries off the diagonal. -/
theorem edgeLapMatrix_apply_eq_ite_of_not_isDiag [DecidableEq V] (R : Type*) [NonAssocRing R]
    {e : Sym2 V} (he : ¬ e.IsDiag) (i j : V) :
    edgeLapMatrix R e i j =
      if i = j then edgeSignlessLapMatrix R e i j else -edgeSignlessLapMatrix R e i j := by
  induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := fun h ↦ he (Sym2.mk_isDiag_iff.mpr h)
    simp only [edgeLapMatrix_mk, edgeSignlessLapMatrix_mk, vecMulVec_apply,
      Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp_all [eq_comm]

/-- Every edge Laplacian is positive semidefinite over a star-ordered ring. -/
theorem posSemidef_edgeLapMatrix (R : Type*) [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] (e : Sym2 V) : (edgeLapMatrix R e).PosSemidef := by
  classical
  induction e using Sym2.ind with | _ x y =>
    rw [edgeLapMatrix_mk]
    have h := posSemidef_vecMulVec_self_star (Pi.single x 1 - Pi.single y 1 : V → R)
    simpa only [star_sub, Pi.star_single, star_one] using h

/-- Every signless edge Laplacian is positive semidefinite over a star-ordered ring. -/
theorem posSemidef_edgeSignlessLapMatrix (R : Type*) [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] (e : Sym2 V) : (edgeSignlessLapMatrix R e).PosSemidef := by
  classical
  induction e using Sym2.ind with | _ x y =>
    rw [edgeSignlessLapMatrix_mk]
    have h := posSemidef_vecMulVec_self_star (Pi.single x 1 + Pi.single y 1 : V → R)
    simpa only [star_add, Pi.star_single, star_one] using h

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signless Laplacian `Q = D + A` of a simple graph: the sum of the degree matrix and the
adjacency matrix. -/
def signlessLapMatrix (R : Type*) [AddMonoidWithOne R] : Matrix V V R :=
  G.degMatrix R + G.adjMatrix R

/-- The signless Laplacian is the degree matrix plus the adjacency matrix. -/
theorem signlessLapMatrix_def (R : Type*) [AddMonoidWithOne R] :
    G.signlessLapMatrix R = G.degMatrix R + G.adjMatrix R :=
  (rfl)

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
theorem signlessLapMatrix_eq_sum_edgeSignlessLapMatrix (R : Type*) [NonAssocSemiring R] :
    G.signlessLapMatrix R = ∑ e ∈ G.edgeFinset, edgeSignlessLapMatrix R e := by
  rw [← G.unsignedIncMatrix_mul_transpose]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, unsignedIncMatrix_apply, Matrix.sum_apply]
  rw [← sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)
    (fun e ↦ (if i ∈ e then 1 else 0 : R) * (if j ∈ e then 1 else 0))]
  refine sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := ((mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)).ne
    have h (k : V) : (if k ∈ s(x, y) then 1 else 0 : R) =
        (Pi.single x 1 + Pi.single y 1 : V → R) k := by
      simp only [Sym2.mem_iff, Pi.add_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [h i, h j, edgeSignlessLapMatrix_mk, vecMulVec_apply]

/-- The Laplacian is the sum of its edge contributions over `G.edgeFinset`. -/
theorem lapMatrix_eq_sum_edgeLapMatrix (R : Type*) [NonAssocRing R] :
    G.lapMatrix R = ∑ e ∈ G.edgeFinset, edgeLapMatrix R e := by
  ext i j
  have hsum : (∑ e ∈ G.edgeFinset, edgeLapMatrix R e i j) =
      ∑ e ∈ G.edgeFinset,
        if i = j then edgeSignlessLapMatrix R e i j else -edgeSignlessLapMatrix R e i j :=
    sum_congr rfl fun _ he ↦
      edgeLapMatrix_apply_eq_ite_of_not_isDiag R (G.not_isDiag_of_mem_edgeFinset he) i j
  have hQ (i j : V) : G.signlessLapMatrix R i j =
      ∑ e ∈ G.edgeFinset, edgeSignlessLapMatrix R e i j := by
    rw [G.signlessLapMatrix_eq_sum_edgeSignlessLapMatrix, Matrix.sum_apply]
  rw [Matrix.sum_apply, hsum]
  rcases eq_or_ne i j with rfl | hij
  · simp only [eq_self, ite_true]
    rw [← hQ, signlessLapMatrix_apply_self]
    simp [lapMatrix, degMatrix]
  · simp only [ite_eq_right hij, sum_neg_distrib]
    rw [← hQ, G.signlessLapMatrix_apply_of_ne hij]
    simp [lapMatrix, degMatrix, hij]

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

end SimpleGraph
