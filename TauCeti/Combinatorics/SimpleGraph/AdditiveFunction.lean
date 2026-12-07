/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.Copy
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The Cartan matrix of a graph carrying a positive additive function

For a finite simple graph `G` with adjacency matrix `A`, the matrix `2I - A` is the generalized
Cartan matrix of `G` read as a simply-laced diagram. This file proves that `2I - A` is positive
semidefinite as soon as `G` carries a positive *additive function*, a vector `δ` with

`∑_{j ∼ i} δ j = 2 * δ i`

at every node, and that for a connected `G` the radical of the associated form is then exactly the
line spanned by `δ`. The matrix and its symmetry require only an additive group with one;
the vector action formulas hold over a nonassociative ring.

The proof is a weighted version of the Laplacian identity
`SimpleGraph.lapMatrix_toLinearMap₂'`. Writing a vector as `x = δ * y`, the additive condition
turns the quadratic form into a sum of squares over the oriented edges,

`2 * (δy)ᵀ (2I - A) (δy) = ∑_i ∑_{j ∼ i} δ i * δ j * (y i - y j)²`

(`SimpleGraph.two_mul_dotProduct_graphCartanMatrix_mulVec`). The form vanishes exactly when `y`
is constant along edges, hence — on a connected graph — constant. To avoid dividing by `δ`, the
vanishing criterion writes `P • x = δ * y` with `P = ∏ k, δ k`. Nonnegativity and positive
semidefiniteness follow from
`Matrix.IsSymm.dotProduct_smul_one_sub_mulVec_nonneg_of_pos_eigenvector` and
`Matrix.IsSymm.posSemidef_smul_one_sub_of_pos_eigenvector`, since `δ` is an eigenvector of `A`.
These results work over strictly ordered commutative rings with a linear order, such as `ℤ`; only
the description of the null space as the span of `δ` needs a field. Note that `2I - A` is *not* the
Laplacian `D - A` unless `G` is `2`-regular, so Mathlib's
Laplacian results do not apply directly: the additive function replaces `2`-regularity, and
`δ i * δ j` is the edge weight it induces.

Kac calls such a `δ` an additive function, and a connected simple graph admits a positive one
exactly when it is a graphical affine diagram (so excluding the multiplicity-two diagram `A₁`).
That classification is proved downstream, as
`SimpleGraph.Connected.exists_sum_eq_two_mul_iff_existsUnique_affineDynkinType_iso`, and this
file supplies its two graph-theoretic inputs.
A nonnegative *subadditive* weight, with `∑_{j ∼ i} a j ≤ 2 * a i`, which vanishes at one vertex of
a connected graph vanishes everywhere. And a finite graph carrying a positive additive function,
or more generally a positive *superadditive* weight with `2 * δ i ≤ ∑_{j ∼ i} δ j`, cannot sit
properly inside a connected graph carrying a nonzero nonnegative subadditive weight: pairing the
inequalities with `δ`, the contributions of the edges of the smaller graph dominate those of its
vertices, leaving no room for the vertices and edges it misses.

## Main definitions

* `SimpleGraph.graphCartanMatrix`: the matrix `2I - A` of a simple graph.

## Main results

* `SimpleGraph.graphCartanMatrix_mulVec_eq_zero`: an additive function is a null vector.
* `SimpleGraph.two_mul_dotProduct_graphCartanMatrix_mulVec`: the sum-of-squares identity.
* `SimpleGraph.dotProduct_graphCartanMatrix_mulVec_eq_zero_iff_forall_adj` and
  `SimpleGraph.graphCartanMatrix_mulVec_eq_zero_iff_forall_adj`: the vanishing criterion, in
  quadratic-form and in null-vector shape.
* `SimpleGraph.posSemidef_graphCartanMatrix`: `2I - A` is positive semidefinite.
* `SimpleGraph.ker_mulVecLin_graphCartanMatrix`: on a preconnected graph the null space of
  `2I - A` is the span of the additive function.
* `SimpleGraph.Preconnected.pos_of_graphCartanMatrix_mulVec_nonneg`: a nonzero nonnegative
  vector with nonnegative Cartan image is strictly positive on a preconnected graph. In particular
  this applies to nonnegative null vectors; a zero coefficient propagates along every edge.
* `SimpleGraph.Connected.exists_pos_smul_le_sum`: on a connected graph, a nonzero nonnegative
  weight with `c • δ i ≤ ∑_{j ∼ i} δ j` can be replaced by a positive one. In particular this
  applies to superadditive weights, for which `c • δ i = 2 * δ i`.
* `SimpleGraph.exists_adj_of_pos_two_mul_le_sum`: a positive superadditive weight on a graph
  leaves no isolated vertex.
* `SimpleGraph.Preconnected.eq_zero_of_sum_le_smul` and
  `SimpleGraph.Preconnected.pos_of_sum_le_smul`: zero propagation for nonnegative subadditive
  weights, which are therefore either zero or positive on a preconnected graph.
* `SimpleGraph.Copy.exists_iso_of_sum_le_two_mul`: the proper-extension obstruction. A copy of a
  finite graph with a positive superadditive weight, such as a positive additive function, inside
  a preconnected graph carrying a nonzero nonnegative subadditive weight is an isomorphism.

## References

V. Kac, *Infinite dimensional Lie algebras*, 3rd ed., Chapter 4, where positive additive
functions single out the affine diagrams.

Adapted from `Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean` (Adrian Wüthrich, Apache-2.0): the
development of this file follows it declaration for declaration, with the additive-function weight
`δ i * δ j` replacing `2`-regularity. In particular `SimpleGraph.graphCartanMatrix`,
`SimpleGraph.graphCartanMatrix_mulVec_apply`, `SimpleGraph.isSymm_graphCartanMatrix` and
`SimpleGraph.graphCartanMatrix_mulVec_eq_zero` mirror `SimpleGraph.lapMatrix`,
`SimpleGraph.lapMatrix_mulVec_apply`, `SimpleGraph.isSymm_lapMatrix` and
`SimpleGraph.lapMatrix_mulVec_const_eq_zero`, while the proofs of
`SimpleGraph.posSemidef_graphCartanMatrix`,
`SimpleGraph.graphCartanMatrix_mulVec_eq_zero_iff_forall_adj`
and the walk induction in `SimpleGraph.ker_mulVecLin_graphCartanMatrix` are adapted from
`SimpleGraph.posSemidef_lapMatrix`,
`SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj` and the walk induction inside
`SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable`. The final sections, on
superadditive and subadditive weights and on copies, are not adapted from it.
-/

public section

namespace SimpleGraph

open Finset Matrix

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **generalized Cartan matrix `2I - A` of a simple graph**, read as a simply-laced diagram:
`2` on the diagonal, `-1` at an edge and `0` elsewhere. Unlike the Laplacian
`SimpleGraph.lapMatrix`, whose diagonal records the degrees, this matrix has a constant
diagonal. -/
def graphCartanMatrix (R : Type*) [AddGroupWithOne R] : Matrix V V R :=
  Matrix.diagonal (fun _ ↦ 2) - G.adjMatrix R

variable {R : Type*}

/-- `2I - A` spelled out as a matrix, for a consumer outside this file: the body of
`SimpleGraph.graphCartanMatrix` is not exposed. -/
theorem graphCartanMatrix_eq_two_smul_one_sub_adjMatrix [NonAssocRing R] :
    graphCartanMatrix G R = (2 : R) • 1 - G.adjMatrix R := by
  rw [graphCartanMatrix, Matrix.smul_one_eq_diagonal]

/-- The entries of `2I - A`: `2` on the diagonal, `-1` at an edge and `0` elsewhere. -/
@[simp]
theorem graphCartanMatrix_apply [AddGroupWithOne R] (i j : V) :
    graphCartanMatrix G R i j = if i = j then 2 else if G.Adj i j then -1 else 0 := by
  rw [graphCartanMatrix]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [ite_eq_right hij, ite_eq_right hij]
    split_ifs <;> simp

/-- `2I - A` is compatible with a change of coefficient ring. -/
@[simp]
theorem graphCartanMatrix_map {S : Type*} [NonAssocRing R] [NonAssocRing S] (f : R →+* S) :
    (graphCartanMatrix G R).map f = graphCartanMatrix G S := by
  ext i j
  rw [Matrix.map_apply, graphCartanMatrix_apply, graphCartanMatrix_apply]
  split_ifs
  · exact map_ofNat f 2
  · rw [map_neg, map_one]
  · exact map_zero f

/-- `2I - A` is symmetric. -/
theorem isSymm_graphCartanMatrix [AddGroupWithOne R] : (graphCartanMatrix G R).IsSymm := by
  rw [graphCartanMatrix]
  exact (Matrix.isSymm_diagonal _).sub (SimpleGraph.isSymm_adjMatrix _)

variable [Fintype V]

/-- Multiplying a vector by `2I - A` doubles it and subtracts the sum over its neighbours. -/
theorem graphCartanMatrix_mulVec_apply [NonAssocRing R] (x : V → R) (i : V) :
    (graphCartanMatrix G R *ᵥ x) i = 2 * x i - ∑ j ∈ G.neighborFinset i, x j := by
  rw [graphCartanMatrix, Matrix.sub_mulVec]
  simp [SimpleGraph.adjMatrix_mulVec_apply]

omit [DecidableEq V] in
/-- The balance equation for an additive function makes it a solution of
`G.adjMatrix R *ᵥ δ = 2 • δ`, without any positivity assumption. -/
theorem adjMatrix_mulVec_eq_two_smul [NonAssocSemiring R] {δ : V → R}
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) :
    G.adjMatrix R *ᵥ δ = (2 : R) • δ :=
  funext fun i ↦ by
    simpa only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] using hδ i

/-- **An additive function is a null vector of `2I - A`.** Positivity is not needed: the balance
condition alone says that `2 δ i` is the sum of the neighbouring values. -/
theorem graphCartanMatrix_mulVec_eq_zero [NonAssocRing R] {δ : V → R}
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) : graphCartanMatrix G R *ᵥ δ = 0 := by
  funext i
  rw [graphCartanMatrix_mulVec_apply, hδ i, sub_self, Pi.zero_apply]

/-- **The sum-of-squares identity for a graph with an additive function.** After the substitution
`x = δ * y`, twice the quadratic form of `2I - A` at `x` is the sum, over the oriented edges, of
`δ i * δ j * (y i - y j) ²`. This is the weighted analogue of
`SimpleGraph.lapMatrix_toLinearMap₂'`, with the edge weight `δ i * δ j` in place of `1`, and it is
where the additive condition on `δ` enters. -/
theorem two_mul_dotProduct_graphCartanMatrix_mulVec [CommRing R] {δ : V → R}
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) (y : V → R) :
    2 * ((δ * y) ⬝ᵥ (graphCartanMatrix G R *ᵥ (δ * y))) =
      ∑ i, ∑ j ∈ G.neighborFinset i, δ i * δ j * (y i - y j) ^ 2 := by
  have expand : ∑ i, ∑ j ∈ G.neighborFinset i, δ i * δ j * (y i - y j) ^ 2 =
      (∑ i, ∑ j ∈ G.neighborFinset i, δ i * y i ^ 2 * δ j) +
        (∑ i, ∑ j ∈ G.neighborFinset i, δ i * (δ j * y j ^ 2)) -
          ∑ i, ∑ j ∈ G.neighborFinset i, 2 * (δ i * y i * (δ j * y j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have s₁ : ∑ i, ∑ j ∈ G.neighborFinset i, δ i * y i ^ 2 * δ j = ∑ i, 2 * (δ i * y i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, hδ i]
    ring
  have s₂ : ∑ i, ∑ j ∈ G.neighborFinset i, δ i * (δ j * y j ^ 2) = ∑ i, 2 * (δ i * y i) ^ 2 := by
    rw [sum_neighborFinset_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hδ j]
    ring
  have s₃ : ∑ i, ∑ j ∈ G.neighborFinset i, 2 * (δ i * y i * (δ j * y j)) =
      ∑ i, 2 * (δ i * y i * ∑ j ∈ G.neighborFinset i, δ j * y j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hdot : (δ * y) ⬝ᵥ (graphCartanMatrix G R *ᵥ (δ * y)) =
      ∑ i, δ i * y i * (2 * (δ i * y i) - ∑ j ∈ G.neighborFinset i, δ j * y j) := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [graphCartanMatrix_mulVec_apply]
      simp only [Pi.mul_apply]
  rw [expand, s₁, s₂, s₃, hdot, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

section Ordered

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {δ : V → R}

/-- **The sum-of-squares identity with denominators cleared.** For every vector `x` there are a
positive `c` and a vector `y` such that `c` times the quadratic form of `2I - A` at `x` is
`∑_i ∑_{j ∼ i} δ i * δ j * (y i - y j) ^ 2`, and `y i = y j` holds exactly when
`x i * δ j = x j * δ i`, for any two vertices `i` and `j`. The proof takes `P = ∏ k, δ k`,
`c = 2 * P ^ 2` and `y i = x i * ∏_{k ≠ i} δ k`, so that `δ * y = P • x`, and applies
`SimpleGraph.two_mul_dotProduct_graphCartanMatrix_mulVec` to `y`. -/
private theorem exists_mul_dotProduct_graphCartanMatrix_mulVec_eq_sum (hpos : ∀ i, 0 < δ i)
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) (x : V → R) :
    ∃ c : R, 0 < c ∧ ∃ y : V → R, (∀ i j, y i = y j ↔ x i * δ j = x j * δ i) ∧
      c * (x ⬝ᵥ (graphCartanMatrix G R *ᵥ x)) =
        ∑ i, ∑ j ∈ G.neighborFinset i, δ i * δ j * (y i - y j) ^ 2 := by
  have hP : 0 < ∏ k, δ k := prod_pos fun k _ ↦ hpos k
  have hPi (i : V) : δ i * ∏ k ∈ univ.erase i, δ k = ∏ k, δ k := mul_prod_erase _ _ (mem_univ i)
  refine ⟨2 * (∏ k, δ k) ^ 2, by positivity, fun i ↦ x i * ∏ k ∈ univ.erase i, δ k,
    fun i j ↦ ?_, ?_⟩
  · have hi : δ i * δ j * (x i * ∏ k ∈ univ.erase i, δ k) = (∏ k, δ k) * (x i * δ j) := by
      rw [← hPi i]; ring
    have hj : δ i * δ j * (x j * ∏ k ∈ univ.erase j, δ k) = (∏ k, δ k) * (x j * δ i) := by
      rw [← hPi j]; ring
    rw [← mul_left_cancel_iff_of_pos (mul_pos (hpos i) (hpos j)), hi, hj,
      mul_left_cancel_iff_of_pos hP]
  · have h := two_mul_dotProduct_graphCartanMatrix_mulVec G hδ
      fun i ↦ x i * ∏ k ∈ univ.erase i, δ k
    have hy : δ * (fun i ↦ x i * ∏ k ∈ univ.erase i, δ k) = (∏ k, δ k) • x := funext fun i ↦ by
      rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← hPi i]
      ring
    rw [hy, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
    rw [← h]
    ring

/-- **The quadratic form of `2I - A` is nonnegative** on a graph with a positive additive
function. -/
theorem dotProduct_graphCartanMatrix_mulVec_nonneg (hpos : ∀ i, 0 < δ i)
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) (x : V → R) :
    0 ≤ x ⬝ᵥ (graphCartanMatrix G R *ᵥ x) := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix]
  exact (G.isSymm_adjMatrix (α := R)).dotProduct_smul_one_sub_mulVec_nonneg_of_pos_eigenvector
    (fun i j _ ↦ G.adjMatrix_apply_nonneg i j) hpos (G.adjMatrix_mulVec_eq_two_smul hδ) x

/-- **The quadratic form of `2I - A` vanishes exactly on the vectors proportional to `δ` along
every edge.** The stated condition is `x i / δ i = x j / δ j` cleared of denominators. -/
theorem dotProduct_graphCartanMatrix_mulVec_eq_zero_iff_forall_adj (hpos : ∀ i, 0 < δ i)
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) (x : V → R) :
    x ⬝ᵥ (graphCartanMatrix G R *ᵥ x) = 0 ↔ ∀ i j, G.Adj i j → x i * δ j = x j * δ i := by
  obtain ⟨c, hc, y, hy, h⟩ := G.exists_mul_dotProduct_graphCartanMatrix_mulVec_eq_sum hpos hδ x
  have hterm (i j : V) : 0 ≤ δ i * δ j * (y i - y j) ^ 2 :=
    mul_nonneg (mul_pos (hpos i) (hpos j)).le (sq_nonneg _)
  have hterm0 (i j : V) : δ i * δ j * (y i - y j) ^ 2 = 0 ↔ x i * δ j = x j * δ i := by
    rw [mul_eq_zero_iff_left (mul_pos (hpos i) (hpos j)).ne', sq_eq_zero_iff, sub_eq_zero, hy]
  rw [← mul_eq_zero_iff_left hc.ne', h,
    sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hterm i j]
  simp only [sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm _ j, mem_univ, true_implies,
    mem_neighborFinset, hterm0]

/-- **`2I - A` is positive semidefinite** on a graph with a positive additive function. -/
theorem posSemidef_graphCartanMatrix [StarRing R] [TrivialStar R] (hpos : ∀ i, 0 < δ i)
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) :
    (graphCartanMatrix G R).PosSemidef := by
  rw [graphCartanMatrix_eq_two_smul_one_sub_adjMatrix]
  exact (G.isSymm_adjMatrix (α := R)).posSemidef_smul_one_sub_of_pos_eigenvector
    (fun i j _ ↦ G.adjMatrix_apply_nonneg i j) hpos (G.adjMatrix_mulVec_eq_two_smul hδ)

/-- The null vectors of `2I - A`, in edge-local form. -/
theorem graphCartanMatrix_mulVec_eq_zero_iff_forall_adj (hpos : ∀ i, 0 < δ i)
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) (x : V → R) :
    graphCartanMatrix G R *ᵥ x = 0 ↔ ∀ i j, G.Adj i j → x i * δ j = x j * δ i := by
  constructor
  · intro hx
    apply (dotProduct_graphCartanMatrix_mulVec_eq_zero_iff_forall_adj G hpos hδ x).1
    rw [hx, dotProduct_zero]
  · intro hx
    funext i
    rw [graphCartanMatrix_mulVec_apply, Pi.zero_apply]
    have hsum : δ i * (∑ j ∈ G.neighborFinset i, x j) = δ i * (2 * x i) := by
      calc
        δ i * (∑ j ∈ G.neighborFinset i, x j) =
            ∑ j ∈ G.neighborFinset i, δ i * x j := Finset.mul_sum ..
        _ = ∑ j ∈ G.neighborFinset i, x i * δ j :=
          Finset.sum_congr rfl fun j hj ↦ by
            simpa only [mul_comm] using (hx i j ((SimpleGraph.mem_neighborFinset ..).1 hj)).symm
        _ = x i * (∑ j ∈ G.neighborFinset i, δ j) := (Finset.mul_sum ..).symm
        _ = x i * (2 * δ i) := by rw [hδ i]
        _ = δ i * (2 * x i) := by ring
    rw [mul_left_cancel₀ (hpos i).ne' hsum, sub_self]

end Ordered

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {δ : V → R}

/-- **On a preconnected graph the null space of `2I - A` is the line spanned by the additive
function.** This also covers the empty graph, where both subspaces are zero. Since `2I - A` is
positive semidefinite, this is the radical of its bilinear form. -/
theorem ker_mulVecLin_graphCartanMatrix (hG : G.Preconnected) (hpos : ∀ i, 0 < δ i)
    (hδ : ∀ i, ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i) :
    LinearMap.ker (Matrix.mulVecLin (graphCartanMatrix G R)) = Submodule.span R {δ} := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      graphCartanMatrix_mulVec_eq_zero_iff_forall_adj G hpos hδ] at hx
    cases isEmpty_or_nonempty V with
    | inl h =>
      have : x = 0 := Subsingleton.elim _ _
      simp [this]
    | inr h =>
      obtain ⟨i₀⟩ := h
      refine Submodule.mem_span_singleton.2 ⟨x i₀ / δ i₀, ?_⟩
      funext i
      have hconst : x i / δ i = x i₀ / δ i₀ := by
        obtain ⟨w⟩ := hG i i₀
        induction w with
        | nil => rfl
        | cons hadj _ ih =>
          exact (div_eq_div_iff (hpos _).ne' (hpos _).ne').2 (hx _ _ hadj) |>.trans ih
      rw [Pi.smul_apply, smul_eq_mul, ← hconst, div_mul_cancel₀ _ (hpos i).ne']
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      Matrix.mulVecLin_apply]
    exact graphCartanMatrix_mulVec_eq_zero G hδ

end OrderedField

/-! ### Superadditive weights -/

section Superadditive

variable {G} {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
  {C : Type*} [DistribSMul C M]

omit [DecidableEq V] in
/-- **A nonzero nonnegative weight on a connected graph can be made positive** while preserving
`c • δ i ≤ ∑_{j ∼ i} δ j` at every vertex. The scalar action need only preserve addition and
zero; neither an order on the scalars nor compatibility of the action with the order is required.
For an ordered semiring acting on itself, `c = 2` recovers superadditive weights. -/
theorem Connected.exists_pos_smul_le_sum (hG : G.Connected) {c : C} {δ : V → M} (hδ0 : 0 ≤ δ)
    (hδ : δ ≠ 0) (hδle : ∀ i, c • δ i ≤ ∑ j ∈ G.neighborFinset i, δ j) :
    ∃ δ' : V → M, (∀ i, 0 < δ' i) ∧ ∀ i, c • δ' i ≤ ∑ j ∈ G.neighborFinset i, δ' j := by
  classical
  -- The nonnegative weights satisfying the inequality are closed under sums and under adding to a
  -- weight its neighbour sums, which spreads its support to the neighbouring vertices.
  set P : (V → M) → Prop := fun x => 0 ≤ x ∧ ∀ i, c • x i ≤ ∑ j ∈ G.neighborFinset i, x j
  have hstep (x : V → M) (hx : P x) : P fun i => x i + ∑ j ∈ G.neighborFinset i, x j := by
    refine ⟨fun i => add_nonneg (hx.1 i) (sum_nonneg fun j _ => hx.1 j), fun i => ?_⟩
    rw [sum_add_distrib, smul_add, smul_sum]
    exact add_le_add (hx.2 i) (sum_le_sum fun j _ => hx.2 j)
  have hwalk {u w : V} (p : G.Walk u w) : (∃ x, P x ∧ 0 < x u) → ∃ x, P x ∧ 0 < x w := by
    induction p with
    | nil => exact id
    | @cons a b c h _ ih =>
      rintro ⟨x, hx, hxa⟩
      refine ih ⟨_, hstep x hx, ?_⟩
      calc 0 < x a := hxa
        _ ≤ ∑ j ∈ G.neighborFinset b, x j :=
          single_le_sum (fun j _ => hx.1 j) ((mem_neighborFinset _ _ _).2 h.symm)
        _ ≤ x b + ∑ j ∈ G.neighborFinset b, x j := le_add_of_nonneg_left (hx.1 b)
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hδ
  have hpos (w : V) : ∃ x, P x ∧ 0 < x w :=
    hwalk (hG.preconnected u w).some ⟨δ, ⟨hδ0, hδle⟩, (hδ0 u).lt_of_ne' hu⟩
  choose x hx hxw using hpos
  refine ⟨∑ w, x w, fun i => ?_, fun i => ?_⟩
  · rw [Finset.sum_apply]
    exact (hxw i).trans_le (single_le_sum (fun w _ => (hx w).1 i) (mem_univ i))
  · simp only [Finset.sum_apply, smul_sum]
    rw [sum_comm]
    exact sum_le_sum fun w _ => (hx w).2 i

omit [DecidableEq V] in
/-- **A positive superadditive weight on a graph excludes isolated vertices.** If a weight `δ` on
the vertices of a finite simple graph, valued in a non-associative semiring whose addition is
ordered, is positive at every vertex and satisfies `2 δ i ≤ ∑_{j ∼ i} δ j` at every vertex, then
every vertex of the graph has a neighbour. No compatibility of multiplication with the order is
needed. -/
theorem exists_adj_of_pos_two_mul_le_sum
    {S : Type*} [NonAssocSemiring S] [PartialOrder S] [IsOrderedAddMonoid S]
    (δ : V → S) (hδ : ∀ i, 0 < δ i)
    (hδle : ∀ i, 2 * δ i ≤ ∑ j ∈ G.neighborFinset i, δ j)
    (i : V) : ∃ j, G.Adj i j := by
  have hpos : 0 < 2 * δ i := by
    rw [two_mul]
    exact (hδ i).trans_le (le_add_of_nonneg_right (hδ i).le)
  obtain ⟨j, hj, -⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hpos.trans_le (hδle i)).ne'
  exact ⟨j, (G.mem_neighborFinset i j).1 hj⟩

end Superadditive

/-! ### Subadditive weights -/

section Subadditive

omit [Fintype V] [DecidableRel G.Adj]

variable {G} [G.LocallyFinite] {M : Type*} [AddCommMonoid M] [PartialOrder M]
  [IsOrderedAddMonoid M] {C : Type*} [SMulZeroClass C M] {c : C} {a : V → M}

omit [DecidableEq V] in
/-- **Zero propagation along an edge.** A nonnegative weight with `∑_{j ∼ i} a j ≤ c • a i` at
every vertex which vanishes at a vertex also vanishes at each neighbour of that vertex. -/
theorem eq_zero_of_adj_of_sum_le_smul (ha0 : 0 ≤ a)
    (hle : ∀ i, ∑ j ∈ G.neighborFinset i, a j ≤ c • a i) {i j : V} (hij : G.Adj i j)
    (hi : a i = 0) : a j = 0 := by
  have hsum : ∑ k ∈ G.neighborFinset i, a k = 0 :=
    le_antisymm (by simpa [hi] using hle i) (sum_nonneg fun k _ ↦ ha0 k)
  exact (sum_eq_zero_iff_of_nonneg fun k _ ↦ ha0 k).1 hsum j ((mem_neighborFinset _ _ _).2 hij)

omit [DecidableEq V] in
/-- **Zero propagation.** On a preconnected graph, a nonnegative weight with
`∑_{j ∼ i} a j ≤ c • a i` at every vertex which vanishes at one vertex vanishes everywhere. -/
theorem Preconnected.eq_zero_of_sum_le_smul (hG : G.Preconnected) (ha0 : 0 ≤ a)
    (hle : ∀ i, ∑ j ∈ G.neighborFinset i, a j ≤ c • a i) {i : V} (hi : a i = 0) : a = 0 := by
  funext j
  obtain ⟨w⟩ := hG i j
  induction w with
  | nil => exact hi
  | cons h _ ih => exact ih (eq_zero_of_adj_of_sum_le_smul ha0 hle h hi)

omit [DecidableEq V] in
/-- On a preconnected graph, a nonzero nonnegative weight with `∑_{j ∼ i} a j ≤ c • a i` at every
vertex is positive at every vertex. -/
theorem Preconnected.pos_of_sum_le_smul (hG : G.Preconnected) (ha0 : 0 ≤ a) (ha : a ≠ 0)
    (hle : ∀ i, ∑ j ∈ G.neighborFinset i, a j ≤ c • a i) (i : V) : 0 < a i :=
  (ha0 i).lt_of_ne' fun hi ↦ ha (hG.eq_zero_of_sum_le_smul ha0 hle hi)

end Subadditive

/-! ### Zero propagation for vectors with nonnegative Cartan image -/

section CartanNonneg

variable [NonAssocRing R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- If `0 ≤ C *ᵥ a` for the matrix `C = 2I - A`, then `∑_{j ∼ i} a j ≤ 2 • a i` at every
vertex `i`. -/
private theorem sum_le_two_smul_of_graphCartanMatrix_mulVec_nonneg {a : V → R}
    (hCa : 0 ≤ G.graphCartanMatrix R *ᵥ a) (i : V) :
    ∑ j ∈ G.neighborFinset i, a j ≤ (2 : R) • a i := by
  have h := hCa i
  rwa [Pi.zero_apply, graphCartanMatrix_mulVec_apply, sub_nonneg, ← smul_eq_mul] at h

/-- For a nonnegative vector with nonnegative Cartan image, a zero coefficient forces every
neighbouring coefficient to vanish. -/
theorem eq_zero_of_adj_of_graphCartanMatrix_mulVec_nonneg {a : V → R}
    (ha : 0 ≤ a) (hCa : 0 ≤ G.graphCartanMatrix R *ᵥ a)
    {i j : V} (hij : G.Adj i j) (hi : a i = 0) : a j = 0 :=
  eq_zero_of_adj_of_sum_le_smul ha (G.sum_le_two_smul_of_graphCartanMatrix_mulVec_nonneg hCa)
    hij hi

/-- On a preconnected graph, a nonnegative vector with nonnegative Cartan image either has no
zero coefficient or is identically zero. -/
theorem Preconnected.eq_zero_of_graphCartanMatrix_mulVec_nonneg {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) {a : V → R}
    (ha : 0 ≤ a) (hCa : 0 ≤ G.graphCartanMatrix R *ᵥ a) {i : V} (hi : a i = 0) : a = 0 :=
  hG.eq_zero_of_sum_le_smul ha (G.sum_le_two_smul_of_graphCartanMatrix_mulVec_nonneg hCa) hi

/-- Every nonzero nonnegative vector with nonnegative Cartan image on a preconnected graph is
strictly positive. In particular this applies to nonnegative null vectors. -/
theorem Preconnected.pos_of_graphCartanMatrix_mulVec_nonneg {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Preconnected) {a : V → R}
    (ha : 0 ≤ a) (hCa : 0 ≤ G.graphCartanMatrix R *ᵥ a) (hne : a ≠ 0) (i : V) : 0 < a i :=
  hG.pos_of_sum_le_smul ha hne (G.sum_le_two_smul_of_graphCartanMatrix_mulVec_nonneg hCa) i

end CartanNonneg

/-! ### Copies of a graph carrying a positive superadditive weight -/

section Copy

omit [Fintype V] [DecidableRel G.Adj]

variable {G} [Finite V] [G.LocallyFinite] {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]
  [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

omit [DecidableEq V] in
/-- **The proper-extension obstruction.** Let `f` be a copy, not necessarily induced, of a nonempty
finite graph `G` inside a preconnected, locally finite graph `H`, where `G` carries a positive
weight `δ` with `2 * δ v ≤ ∑_{u ∼ v} δ u` at every vertex (for instance a positive additive
function).
If `H` carries a nonzero nonnegative weight `a` with `∑_{y ∼ x} a y ≤ 2 * a x` at every vertex,
then `f` is an isomorphism: every vertex of `H` is a value of `f`, and every edge of `H` between
two values of `f` is the image of an edge of `G`.

So if the image of `f` is a proper subgraph of `H`, induced or not, then `H` carries no such
weight. -/
theorem Copy.exists_iso_of_sum_le_two_mul [Nonempty V] (f : Copy G H) (hH : H.Preconnected)
    {δ : V → R} (hδpos : ∀ v, 0 < δ v) (hδ : ∀ v, 2 * δ v ≤ ∑ u ∈ G.neighborFinset v, δ u)
    {a : W → R} (ha0 : 0 ≤ a) (ha : a ≠ 0)
    (hle : ∀ x, ∑ y ∈ H.neighborFinset x, a y ≤ 2 * a x) :
    ∃ e : G ≃g H, ⇑e = f := by
  have := Fintype.ofFinite V
  have hpos : ∀ x, 0 < a x :=
    hH.pos_of_sum_le_smul ha0 ha fun x ↦ (hle x).trans_eq (smul_eq_mul 2 (a x)).symm
  -- `f.toEmbedding` is `f` bundled with its injectivity.
  have hcoe : ⇑f.toEmbedding = ⇑f := rfl
  -- Paired with `δ`, the sums over the edges of `G` dominate `2 * a (f v)`.
  have hswap : ∑ v, δ v * (2 * a (f v)) ≤ ∑ v, δ v * ∑ u ∈ G.neighborFinset v, a (f u) := by
    simp_rw [mul_sum]
    rw [sum_neighborFinset_comm]
    refine sum_le_sum fun u _ ↦ ?_
    -- The numeral `2` is central, so it moves past `δ u` without commutativity of `R`.
    rw [← sum_mul, ← mul_assoc, ← (Commute.ofNat_left 2 (δ u)).eq]
    exact mul_le_mul_of_nonneg_right (hδ u) (ha0 (f u))
  -- So every neighbour of `f v` comes from one of `v`: a missed one makes the pairing strict.
  have hnbr (v : V) : ∀ y ∈ H.neighborFinset (f v), ∃ u ∈ G.neighborFinset v, f u = y := by
    intro y hy
    by_contra hy'
    have hlt := sum_lt_sum_of_subset (f.map_neighborFinset_subset v) hy
      (by rwa [mem_map, hcoe]) (hpos y) fun z _ _ ↦ ha0 z
    rw [sum_map, hcoe] at hlt
    have h₁ : ∑ w, δ w * ∑ u ∈ G.neighborFinset w, a (f u) <
        ∑ w, δ w * ∑ y ∈ H.neighborFinset (f w), a y :=
      sum_lt_sum
        (fun w _ ↦ mul_le_mul_of_nonneg_left (f.sum_neighborFinset_comp_le fun z _ _ ↦ ha0 z)
          (hδpos w).le)
        ⟨v, mem_univ v, mul_lt_mul_of_pos_left hlt (hδpos v)⟩
    have h₂ : ∑ w, δ w * ∑ y ∈ H.neighborFinset (f w), a y ≤ ∑ w, δ w * (2 * a (f w)) :=
      sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hle (f w)) (hδpos w).le
    exact (hswap.trans_lt (h₁.trans_le h₂)).false
  have hadj (u v : V) (h : H.Adj (f u) (f v)) : G.Adj u v := by
    obtain ⟨w, hw, hwv⟩ := hnbr u (f v) ((mem_neighborFinset _ _ _).2 h)
    rwa [f.injective hwv, mem_neighborFinset] at hw
  -- The values of `f` are closed under adjacency in `H`, hence exhaust it.
  have hsurj : Function.Surjective f := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    suffices ∀ {x y : W}, H.Walk x y → (∃ v, f v = x) → ∃ v, f v = y from
      fun y ↦ this (hH (f v₀) y).some ⟨v₀, rfl⟩
    intro x y w
    induction w with
    | nil => exact fun h ↦ h
    | cons h _ ih =>
      rintro ⟨v, rfl⟩
      obtain ⟨u, -, hu⟩ := hnbr v _ ((mem_neighborFinset _ _ _).2 h)
      exact ih ⟨u, hu⟩
  exact ⟨{ Equiv.ofBijective f ⟨f.injective, hsurj⟩ with
    map_rel_iff' := fun {u v} ↦ ⟨hadj u v, f.toHom.map_adj⟩ }, rfl⟩

end Copy

end SimpleGraph
