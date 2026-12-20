/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Weighted
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.LagrangeProjection
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Automorphism
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.AssociationScheme
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The ratio bound for the Lovász theta function

Let `G` be a `k`-regular graph on `n` vertices with smallest adjacency eigenvalue `θₙ`. Lovász's
strengthening of Hoffman's ratio bound is `ϑ(G) (k - θₙ) ≤ n (-θₙ)`. This file proves it, for
weighted adjacency matrices with constant row sums, and proves that equality holds when the number
of walks of each length from `x` to `y` is the same for all adjacent pairs `x`, `y`. That is the
case for edge-transitive graphs and for strongly regular graphs, so for these graphs with `k > 0`

`ϑ(G) = -n θₙ / (k - θₙ)`.

The equality is shown by an explicit matrix. Some polynomial in the adjacency matrix is the
orthogonal projection `E` onto the eigenspace of `θₙ`. The hypothesis on walks makes `E` constant,
say equal to `c`, on the edges, and `E - c J`, with `J` the all-ones matrix, is then an optimal
matrix in the definition of `ϑ(G)`, up to scaling to trace `1`.

## Main results

* `SimpleGraph.IsWeightedAdjMatrix.lovaszTheta_mul_le_of_rowSum`: the ratio bound for a weighted
  adjacency matrix with constant row sums.
* `SimpleGraph.lovaszTheta_mul_le`: the ratio bound `ϑ(G) (k - θₙ) ≤ n (-θₙ)` for a `k`-regular
  graph.
* `SimpleGraph.IsRegularOfDegree.lovaszTheta_mul_eq_of_adjMatrix_pow`: equality in the ratio bound
  when every power of the adjacency matrix is constant on the edges.
* `SimpleGraph.IsRegularOfDegree.lovaszTheta_eq_of_isEdgeTransitive`,
  `SimpleGraph.IsSRGWith.lovaszTheta_eq`: the value of `ϑ` for regular edge-transitive graphs and
  for strongly regular graphs, of positive degree.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7,
  Theorem 9.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Proposition 3.7.5 and the remarks after it, p. 45.
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, Lemma 24, (24.2),
  pp. 27–28.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **The weighted ratio bound for the theta function.** Let `B` be a weighted adjacency matrix of
`G` with constant row sums `b`, and let `θ` be a lower bound for its Rayleigh quotient,
`θ ‖x‖² ≤ xᵀ B x` for every `x` (for instance its least eigenvalue). Then `ϑ(G) (b - θ) ≤ n (-θ)`,
where `n` is the number of vertices. -/
theorem IsWeightedAdjMatrix.lovaszTheta_mul_le_of_rowSum {B : Matrix V V ℝ}
    (hB : G.IsWeightedAdjMatrix B) {b θ : ℝ} (hrow : ∀ x, ∑ y, B x y = b)
    (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x) :
    G.lovaszTheta * (b - θ) ≤ Fintype.card V * -θ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hB1 : B *ᵥ 1 = b • 1 := funext fun x ↦ by simp [mulVec, dotProduct, hrow]
  have h1B (x : V → ℝ) : 1 ⬝ᵥ B *ᵥ x = b * (1 ⬝ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.isHermitian.isSymm.eq, hB1, smul_dotProduct,
      smul_eq_mul]
  -- The matrix `B - θ - (b - θ) J / n` is the compression of `B - θ` to the complement of `𝟙`.
  have hQ (x : V → ℝ) :
      θ * (x ⬝ᵥ x) + (b - θ) / Fintype.card V * (1 ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ B *ᵥ x := by
    have h := hθ (x - ((1 ⬝ᵥ x) / Fintype.card V) • 1)
    simp only [mulVec_sub, mulVec_smul, hB1, dotProduct_sub, sub_dotProduct, smul_dotProduct,
      dotProduct_smul, h1B, smul_eq_mul, dotProduct_comm x 1, one_dotProduct_one] at h
    field_simp at h ⊢
    linarith
  have hθb : θ ≤ b := by
    have h := hθ 1
    rw [hB1, dotProduct_smul, smul_eq_mul, one_dotProduct_one] at h
    exact le_of_mul_le_mul_right h hn
  have hθ0 : θ ≤ 0 := by
    simpa [hB.diag_eq_zero] using hθ (Pi.single (Classical.arbitrary V) 1)
  rcases hθb.eq_or_lt with rfl | hlt
  · simpa using mul_nonneg hn.le (neg_nonneg.2 hθ0)
  rw [← le_div_iff₀ (sub_pos.2 hlt)]
  refine G.lovaszTheta_le_of_posSemidef_smul_one_sub
    (A := of (fun _ _ ↦ 1) - (Fintype.card V / (b - θ)) • B)
    (fun i j hij ↦ by simp [hB.apply_eq_zero_of_not_adj hij]) ?_
  refine .of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact (isHermitian_one.smul (.all _)).sub
      ((IsHermitian.ext fun _ _ ↦ by simp).sub (hB.isHermitian.smul (.all _)))
  · have h := mul_le_mul_of_nonneg_left (hQ x) (div_pos hn (sub_pos.2 hlt)).le
    have hJ : x ⬝ᵥ (of (fun _ _ ↦ 1) : Matrix V V ℝ) *ᵥ x = (1 ⬝ᵥ x) ^ 2 := by
      simp [mulVec, dotProduct, ← sum_mul, sq]
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hJ]
    have hc : Fintype.card V / (b - θ) * ((b - θ) / Fintype.card V * (1 ⬝ᵥ x) ^ 2) =
        (1 ⬝ᵥ x) ^ 2 := by
      rw [← mul_assoc, div_mul_div_cancel₀ (sub_pos.2 hlt).ne', div_self hn.ne', one_mul]
    rw [mul_add, hc] at h
    linear_combination h

variable [DecidableEq V] [DecidableRel G.Adj]

/-- **The ratio bound for the theta function.** A `d`-regular graph on `n` vertices with smallest
adjacency eigenvalue `λₙ` satisfies `ϑ(G) (d - λₙ) ≤ n (-λₙ)`. -/
theorem lovaszTheta_mul_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    G.lovaszTheta * (d - G.smallestEigenvalue) ≤ Fintype.card V * -G.smallestEigenvalue :=
  (isWeightedAdjMatrix_adjMatrix G).lovaszTheta_mul_le_of_rowSum hd.sum_adjMatrix_apply
    G.le_dotProduct_mulVec_adjMatrix

/-- A lower bound for `ϑ` from a nonzero positive semidefinite matrix `E` with `A E = θₙ E` that is
constant on the edges, `A` the adjacency matrix: then `n (-θₙ) ≤ ϑ(G) (k - θₙ)`. -/
private theorem card_mul_le_lovaszTheta_mul [Nonempty V] {k : ℕ} (hG : G.IsRegularOfDegree k)
    {E : Matrix V V ℝ} (hE : E.PosSemidef) (hE0 : E ≠ 0)
    (hAE : G.adjMatrix ℝ * E = G.smallestEigenvalue • E) {c : ℝ}
    (hc : ∀ i j, G.Adj i j → E i j = c) :
    Fintype.card V * -G.smallestEigenvalue ≤ G.lovaszTheta * (k - G.smallestEigenvalue) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  set θ := G.smallestEigenvalue
  rcases G.smallestEigenvalue_nonpos.eq_or_lt with h0 | hθ
  · have : θ = 0 := h0
    simpa [this] using mul_nonneg G.lovaszTheta_nonneg k.cast_nonneg
  have htr : 0 < E.trace := Matrix.PosSemidef.trace_pos hE hE0
  have hkθ : 0 < k - θ := sub_pos.2 (hθ.trans_le k.cast_nonneg)
  -- The trace of `A E` counts the constant `c` once for every ordered pair of adjacent vertices.
  have hc' : Fintype.card V * (k * c) = θ * E.trace := by
    rw [← smul_eq_mul θ, ← trace_smul, ← hAE, trace]
    simp only [diag_apply, Matrix.mul_apply, adjMatrix_apply, ite_mul, one_mul, zero_mul]
    have h (i : V) : ∑ j, (if G.Adj i j then E j i else 0) = k * c := by
      rw [← hG.degree_eq i, ← sum_filter, ← nsmul_eq_mul, ← G.card_neighborFinset_eq_degree,
        ← sum_const, G.neighborFinset_eq_filter]
      exact sum_congr rfl fun j hj ↦ hc j i (by simpa using (mem_filter.1 hj).2.symm)
    simp [h]
  have hc0 : c ≤ 0 := by
    by_contra! h
    have := mul_nonneg hn.le (mul_nonneg k.cast_nonneg h.le)
    linarith [mul_neg_of_neg_of_pos hθ htr]
  -- The entry sum of `E` vanishes, as its columns are orthogonal to the all-ones vector.
  have hsum : ∑ i, ∑ j, E i j = 0 := by
    have h := hG.sum_adjMatrix_mulVec (R := ℝ) (E *ᵥ 1)
    rw [mulVec_mulVec, hAE, smul_mulVec] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mulVec, dotProduct_one] at h
    exact (mul_eq_zero.1 (by linear_combination -h : (k - θ) * ∑ i, ∑ j, E i j = 0)).resolve_left
      hkθ.ne'
  have h := sum_sum_le_lovaszTheta_mul_trace (G := G)
    (B := E + of fun _ _ ↦ -c)
    (hE.add (TauCeti.posSemidef_const_of_nonneg (α := V) (neg_nonneg.2 hc0)))
    fun i j hij ↦ by simp [hc i j hij]
  have hJ : (of fun _ _ ↦ -c : Matrix V V ℝ).trace = Fintype.card V * -c := by simp [trace]
  simp only [Matrix.add_apply, of_apply, sum_add_distrib, hsum, trace_add, hJ, sum_const,
    card_univ, nsmul_eq_mul, zero_add] at h
  refine le_of_mul_le_mul_right ?_ htr
  linear_combination (k : ℝ) * h + (Fintype.card V - G.lovaszTheta) * hc'

/-- **Equality in the ratio bound for the theta function.** Let `G` be a `k`-regular graph on `n`
vertices such that every power of its adjacency matrix is constant on the edges: the number of
walks of length `m` from `x` to `y` is the same for all adjacent pairs `x`, `y`. Then
`ϑ(G) (k - θₙ) = n (-θₙ)`, where `θₙ` is the smallest adjacency eigenvalue. -/
theorem IsRegularOfDegree.lovaszTheta_mul_eq_of_adjMatrix_pow [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k)
    (hpow : ∀ m : ℕ, ∃ c : ℝ, ∀ i j, G.Adj i j → (G.adjMatrix ℝ ^ m) i j = c) :
    G.lovaszTheta * (k - G.smallestEigenvalue) = Fintype.card V * -G.smallestEigenvalue := by
  refine (G.lovaszTheta_mul_le hG).antisymm ?_
  have hA := G.isHermitian_adjMatrix ℝ
  set p := Lagrange.basis (G.adjMatrix ℝ).charpoly.roots.toFinset id G.smallestEigenvalue
  choose c hc using hpow
  refine card_mul_le_lovaszTheta_mul hG (hA.posSemidef_aeval_lagrangeBasis _) ?_
    (hA.mul_aeval_lagrangeBasis _) (c := ∑ m ∈ range (p.natDegree + 1), p.coeff m * c m) ?_
  · rw [ne_eq, hA.aeval_lagrangeBasis_eq_zero_iff, not_not, smallestEigenvalue_def]
    exact G.adjEigenvalues_mem_spectrum _
  · intro i j hij
    rw [aeval_eq_sum_range, Matrix.sum_apply]
    exact sum_congr rfl fun m _ ↦ by rw [Matrix.smul_apply, hc m i j hij, smul_eq_mul]

/-- `SimpleGraph.IsRegularOfDegree.lovaszTheta_mul_eq_of_adjMatrix_pow`, solved for `ϑ(G)` when the
degree is positive. -/
private theorem IsRegularOfDegree.lovaszTheta_eq_of_adjMatrix_pow [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hk : 0 < k)
    (hpow : ∀ m : ℕ, ∃ c : ℝ, ∀ i j, G.Adj i j → (G.adjMatrix ℝ ^ m) i j = c) :
    G.lovaszTheta =
      -(Fintype.card V * G.smallestEigenvalue) / (k - G.smallestEigenvalue) := by
  have hkθ : 0 < k - G.smallestEigenvalue :=
    sub_pos.2 (G.smallestEigenvalue_nonpos.trans_lt (Nat.cast_pos.2 hk))
  rw [eq_div_iff hkθ.ne', hG.lovaszTheta_mul_eq_of_adjMatrix_pow hpow, mul_neg]

/-- **The theta function of an edge-transitive regular graph** (Lovász). A `k`-regular
edge-transitive graph with `k > 0` on `n` vertices, with smallest adjacency eigenvalue `θₙ`, has
`ϑ(G) = -n θₙ / (k - θₙ)`. -/
theorem IsRegularOfDegree.lovaszTheta_eq_of_isEdgeTransitive [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hk : 0 < k) (he : G.IsEdgeTransitive) :
    G.lovaszTheta = -(Fintype.card V * G.smallestEigenvalue) / (k - G.smallestEigenvalue) :=
  hG.lovaszTheta_eq_of_adjMatrix_pow hk he.exists_adjMatrix_pow_apply_eq

/-- **The theta function of a strongly regular graph** (Haemers). A strongly regular graph of
degree `k > 0` on `n` vertices, with smallest adjacency eigenvalue `θₙ`, has
`ϑ(G) = -n θₙ / (k - θₙ)`. -/
theorem IsSRGWith.lovaszTheta_eq [Nonempty V] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hk : 0 < k) :
    G.lovaszTheta = -(Fintype.card V * G.smallestEigenvalue) / (k - G.smallestEigenvalue) := by
  refine hG.regular.lovaszTheta_eq_of_adjMatrix_pow hk fun m ↦ ?_
  obtain ⟨c, hc⟩ :=
    (TauCeti.mem_bmAlgebra_iff_exists_sum _).1 (hG.adjMatrix_pow_mem_bmAlgebra_srgClass m)
  exact ⟨c 1, fun i j hij ↦ by simp [← hc, Matrix.sum_apply, srgClass_of_adj hij]⟩

end SimpleGraph
