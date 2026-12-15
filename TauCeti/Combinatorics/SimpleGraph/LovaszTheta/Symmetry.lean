/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
public import TauCeti.Combinatorics.SimpleGraph.Transitive
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# The Lovász theta function of vertex-transitive and regular graphs

This file proves Lovász's complement equality for vertex-transitive graphs and the
Hoffman–Lovász spectral ratio bound for regular graphs.

For every finite simple graph `G` on `n` vertices, `n ≤ ϑ(G) * ϑ(Gᶜ)`
(`SimpleGraph.card_le_lovaszTheta_mul_compl`). When `G` is vertex-transitive, both sides vanish on
an empty vertex type (`ϑ(G) = ϑ(Gᶜ) = 0 = n`); on a nonempty vertex type, averaging a semidefinite
maximizer of `ϑ(G)` over the automorphism group `G ≃g G` produces an automorphism-invariant
maximizer with constant diagonal `1 / n` and constant column sum `ϑ(G) / n`. Factoring this
maximizer as a Gram matrix yields an orthonormal representation of `Gᶜ` with handle cost
`n / ϑ(G)`, giving the matching upper bound `ϑ(G) * ϑ(Gᶜ) = n`. In particular, every
self-complementary vertex-transitive graph satisfies `ϑ(G) = √n`.

For a `d`-regular graph `G` on a nonempty vertex type with smallest adjacency eigenvalue `λₙ`, if
`d = 0` then `G = ⊥` and `λₙ = 0`, so the multiplicative ratio bound
`ϑ(G) * (d - λₙ) ≤ n * (-λₙ)` holds trivially (`0 ≤ 0`). When `d ≠ 0`, we have `d - λₙ > 0`, the
matrix `A = J + x • G.adjMatrix ℝ` with `x = -n / (d - λₙ)` is `1` on the diagonal and non-edges,
and the spectral quadratic-form bound
`SimpleGraph.IsRegularOfDegree.dotProduct_mulVec_ones_add_smul_adjMatrix_le` shows that
`(x * λₙ) • I - A` is positive semidefinite, yielding `ϑ(G) * (d - λₙ) ≤ n * (-λₙ)` and hence
`ϑ(G) ≤ n * (-λₙ) / (d - λₙ)`.

## Main results

* `SimpleGraph.IsVertexTransitive.lovaszTheta_mul_compl`: for a vertex-transitive graph `G` on `n`
  vertices, `G.lovaszTheta * Gᶜ.lovaszTheta = n`.
* `SimpleGraph.IsVertexTransitive.lovaszTheta_eq_sqrt_card`: for a self-complementary
  vertex-transitive graph `G` on `n` vertices, `G.lovaszTheta = √n`.
* `SimpleGraph.IsRegularOfDegree.lovaszTheta_mul_le`: for a `d`-regular graph `G` on a nonempty
  vertex type with smallest adjacency eigenvalue `λₙ`,
  `G.lovaszTheta * (d - λₙ) ≤ n * (-λₙ)`.
* `SimpleGraph.IsRegularOfDegree.lovaszTheta_le_div`: for a `d`-regular graph `G` with `d ≠ 0` on
  a nonempty vertex type with smallest adjacency eigenvalue `λₙ`,
  `G.lovaszTheta ≤ n * (-λₙ) / (d - λₙ)`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7,
  Theorems 8 and 9.
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, Lemma 24, (24.2),
  pp. 27–28, and Theorem 25, pp. 29–30.
-/

public section

open Finset Matrix Real
open scoped InnerProductSpace

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-! ### Vertex-transitive graphs -/

-- proof-specific: single-caller averaging step for the Lovász theta complement bound
/-- Averaging a semidefinite maximizer of `ϑ(G)` over the automorphism group `G ≃g G` produces an
automorphism-invariant semidefinite maximizer. -/
private lemma exists_invariant_lovaszTheta_maximizer [Nonempty V] (G : SimpleGraph V) :
    ∃ M : Matrix V V ℝ, M.PosSemidef ∧ M.trace = 1 ∧ (∀ i j, G.Adj i j → M i j = 0) ∧
      (∑ i, ∑ j, M i j = G.lovaszTheta) ∧ ∀ (ψ : G ≃g G) (i j : V), M (ψ i) (ψ j) = M i j := by
  classical
  obtain ⟨B, hBpsd, hBtr, hBadj, hBsum⟩ := (isGreatest_lovaszTheta G).1
  let : Fintype (G ≃g G) := Fintype.ofFinite (G ≃g G)
  have hcard_pos : (0 : ℝ) < Fintype.card (G ≃g G) :=
    Nat.cast_pos.2 (@Fintype.card_pos (G ≃g G) _ ⟨Iso.refl⟩)
  set M : Matrix V V ℝ :=
    (Fintype.card (G ≃g G) : ℝ)⁻¹ • ∑ φ : G ≃g G, B.submatrix φ φ with hM
  have hMapply (i j : V) :
      M i j = (Fintype.card (G ≃g G) : ℝ)⁻¹ * ∑ φ : G ≃g G, B (φ i) (φ j) := by
    simp [M, Matrix.sum_apply]
  have hMpsd : M.PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 hcard_pos.le)
    exact Matrix.posSemidef_sum univ fun φ _ ↦ hBpsd.submatrix φ
  have hMtr : M.trace = 1 := by
    have hφ (φ : G ≃g G) : (B.submatrix φ φ).trace = 1 :=
      (Matrix.trace_reindex_self φ.toEquiv.symm B).trans hBtr
    rw [hM, Matrix.trace_smul, Matrix.trace_sum]
    simp [hφ, hcard_pos.ne']
  have hMadj : ∀ i j, G.Adj i j → M i j = 0 := fun i j hij ↦ by
    rw [hMapply, sum_eq_zero fun φ _ ↦ hBadj _ _ (φ.map_rel_iff.2 hij), mul_zero]
  have hMsum : ∑ i, ∑ j, M i j = G.lovaszTheta := by
    have hφ (φ : G ≃g G) : ∑ i : V, ∑ j : V, B (φ i) (φ j) = G.lovaszTheta :=
      (Fintype.sum_equiv φ.toEquiv _ (fun x ↦ ∑ y, B x y) fun i ↦
        Fintype.sum_equiv φ.toEquiv _ (fun y ↦ B (φ i) y) fun _ ↦ rfl).trans hBsum
    calc ∑ i, ∑ j, M i j
        = (Fintype.card (G ≃g G) : ℝ)⁻¹ * ∑ φ : G ≃g G, ∑ i : V, ∑ j : V, B (φ i) (φ j) := by
          simp_rw [hMapply, ← mul_sum]
          congr 1
          exact (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
      _ = G.lovaszTheta := by simp [hφ]
  have hMinv (ψ : G ≃g G) (i j : V) : M (ψ i) (ψ j) = M i j := by
    rw [hMapply, hMapply]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight ψ) (fun φ : G ≃g G ↦ B (φ i) (φ j))
  exact ⟨M, hMpsd, hMtr, hMadj, hMsum, hMinv⟩

-- proof-specific: single-caller diagonal and column-sum extraction for the complement bound
/-- For an automorphism-invariant maximizer `M` of a vertex-transitive graph `G` on `n` vertices,
every diagonal entry equals `1 / n` and every column sum equals `ϑ(G) / n`. -/
private lemma diag_and_colSum_of_invariant (hG : G.IsVertexTransitive)
    {M : Matrix V V ℝ} (hMtr : M.trace = 1) (hMsum : ∑ i, ∑ j, M i j = G.lovaszTheta)
    (hMinv : ∀ (ψ : G ≃g G) (i j : V), M (ψ i) (ψ j) = M i j) :
    (∀ u : V, M u u = (Fintype.card V : ℝ)⁻¹) ∧
      ∀ u : V, ∑ v : V, M v u = G.lovaszTheta / Fintype.card V := by
  have hdiag_const (u v : V) : M v v = M u u := by
    obtain ⟨ψ, rfl⟩ := isVertexTransitive_iff.1 hG u v
    exact hMinv ψ u u
  have hcol_const (u v : V) : ∑ i : V, M i v = ∑ i : V, M i u := by
    obtain ⟨ψ, rfl⟩ := isVertexTransitive_iff.1 hG u v
    rw [← Equiv.sum_comp ψ.toEquiv (fun i ↦ M i (ψ u))]
    exact sum_congr rfl fun i _ ↦ hMinv ψ i u
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have h1 : M u u * (Fintype.card V : ℝ) = 1 := by
      calc M u u * (Fintype.card V : ℝ) = ∑ v : V, M v v := by
            simp_rw [hdiag_const u, sum_const, card_univ, nsmul_eq_mul, mul_comm]
        _ = M.trace := by simp [Matrix.trace]
        _ = 1 := hMtr
    exact eq_inv_of_mul_eq_one_left h1
  · have : Nonempty V := ⟨u⟩
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : (Fintype.card V : ℝ) * ∑ i : V, M i u = G.lovaszTheta := by
      calc (Fintype.card V : ℝ) * ∑ i : V, M i u = ∑ v : V, ∑ i : V, M i v := by
            simp_rw [hcol_const u, sum_const, card_univ, nsmul_eq_mul]
        _ = ∑ i : V, ∑ v : V, M i v := sum_comm
        _ = G.lovaszTheta := hMsum
    rw [eq_div_iff hn, mul_comm]
    exact h2

-- proof-specific: single-caller upper bound stage for IsVertexTransitive.lovaszTheta_mul_compl
/-- Upper bound `ϑ(G) * ϑ(Gᶜ) ≤ n` for a vertex-transitive graph, via the Gram factorization of an
automorphism-invariant maximizer on a nonempty vertex type. -/
private lemma lovaszTheta_mul_compl_le (hG : G.IsVertexTransitive) :
    G.lovaszTheta * Gᶜ.lovaszTheta ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hE | hN
  · simp [lovaszTheta_of_isEmpty]
  obtain ⟨M, hMpsd, hMtr, hMadj, hMsum, hMinv⟩ := exists_invariant_lovaszTheta_maximizer G
  obtain ⟨hdiag, hcol⟩ := diag_and_colSum_of_invariant hG hMtr hMsum hMinv
  obtain ⟨b, rfl⟩ := posSemidef_iff_exists_eq_gram.1 hMpsd
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hθ : 0 < G.lovaszTheta := lt_of_lt_of_le zero_lt_one (one_le_lovaszTheta G)
  set w : V → EuclideanSpace ℝ V := fun u ↦ √(Fintype.card V : ℝ) • b u
  set s : EuclideanSpace ℝ V := ∑ v : V, b v
  have hsnorm_sq : ‖s‖ ^ 2 = G.lovaszTheta := by
    have h := star_dotProduct_gram_mulVec (𝕜 := ℝ) b 1 1
    simp only [star_one, one_dotProduct, mulVec, dotProduct_one, Pi.one_apply, one_smul,
      real_inner_self_eq_norm_sq, hMsum] at h
    exact h.symm
  have hsnorm : ‖s‖ = √G.lovaszTheta := by
    rw [← sqrt_sq (norm_nonneg s), hsnorm_sq]
  set c : EuclideanSpace ℝ V := ‖s‖⁻¹ • s
  have hw_norm (u : V) : ‖w u‖ ≤ 1 := by
    have hbnorm : ‖b u‖ = (√(Fintype.card V : ℝ))⁻¹ := by
      rw [← sqrt_sq (norm_nonneg (b u)), ← real_inner_self_eq_norm_sq, ← gram_apply b,
        hdiag u, sqrt_inv]
    rw [norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), hbnorm,
      mul_inv_cancel₀ (sqrt_pos.2 hn).ne']
  have hw_orth (u v : V) (huv : u ≠ v) (hnc : ¬Gᶜ.Adj u v) : ⟪w u, w v⟫_ℝ = 0 := by
    have hadj : G.Adj u v := by
      rw [compl_adj, not_and, not_not] at hnc
      exact hnc huv
    rw [inner_smul_left, inner_smul_right, ← gram_apply b, hMadj u v hadj, mul_zero, mul_zero]
  have hc_norm : ‖c‖ ≤ 1 := TauCeti.norm_inv_norm_smul_le_one s
  have hcost (u : V) : 1 ≤ (Fintype.card V / G.lovaszTheta) * ⟪c, w u⟫_ℝ ^ 2 := by
    have hinner : ⟪c, w u⟫_ℝ = (√G.lovaszTheta)⁻¹ * √(Fintype.card V : ℝ) *
        (G.lovaszTheta / Fintype.card V) := by
      rw [inner_smul_left, inner_smul_right, hsnorm, starRingEnd_apply, star_trivial, sum_inner]
      simp_rw [← gram_apply b]
      rw [hcol u]
      ring
    rw [hinner, mul_pow, mul_pow, inv_pow, sq_sqrt hθ.le, sq_sqrt hn.le]
    field_simp [hθ.ne', hn.ne']
    exact le_rfl
  have hle : Gᶜ.lovaszTheta ≤ Fintype.card V / G.lovaszTheta :=
    Gᶜ.lovaszTheta_le_of_orthonormalRepresentation hw_norm hw_orth hc_norm hcost
  rw [le_div_iff₀ hθ, mul_comm] at hle
  exact hle

/-- **Lovász's complement equality for vertex-transitive graphs.** If the automorphism group of
`G` acts transitively on its `n` vertices, then `ϑ(G) * ϑ(Gᶜ) = n`. -/
theorem IsVertexTransitive.lovaszTheta_mul_compl (hG : G.IsVertexTransitive) :
    G.lovaszTheta * Gᶜ.lovaszTheta = Fintype.card V :=
  (lovaszTheta_mul_compl_le hG).antisymm (card_le_lovaszTheta_mul_compl G)

/-- **Self-complementary vertex-transitive graphs.** If `G` is vertex-transitive and isomorphic to
its complement `Gᶜ`, then `ϑ(G) = √n`. -/
theorem IsVertexTransitive.lovaszTheta_eq_sqrt_card (hG : G.IsVertexTransitive)
    (e : G ≃g Gᶜ) : G.lovaszTheta = √(Fintype.card V) := by
  have hsq : G.lovaszTheta ^ 2 = Fintype.card V := by
    rw [sq]
    conv_lhs => rhs; rw [e.lovaszTheta_eq]
    exact hG.lovaszTheta_mul_compl
  rw [← sqrt_sq (lovaszTheta_nonneg G), hsq]

/-! ### The Hoffman–Lovász ratio bound for regular graphs -/

/-- **The Hoffman–Lovász ratio bound for `ϑ`.** For a `d`-regular graph `G` on a nonempty vertex
type with smallest adjacency eigenvalue `λₙ`, `ϑ(G) * (d - λₙ) ≤ n * (-λₙ)`. -/
theorem IsRegularOfDegree.lovaszTheta_mul_le [Nonempty V] [DecidableEq V] [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.lovaszTheta * (d - G.smallestEigenvalue) ≤ Fintype.card V * -G.smallestEigenvalue := by
  rcases eq_or_ne d 0 with rfl | hd₀
  · have hbot : G = ⊥ := maxDegree_eq_zero_iff.mp hd.maxDegree_eq
    subst hbot
    simp [smallestEigenvalue_bot]
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd₀)
  have hdenom : 0 < (d : ℝ) - G.smallestEigenvalue := by linarith [G.smallestEigenvalue_nonpos]
  set n : ℝ := (Fintype.card V : ℝ)
  set x : ℝ := -n / (d - G.smallestEigenvalue)
  have hxd : n + x * d = x * G.smallestEigenvalue := by
    simp only [x]
    field_simp [hdenom.ne']
    ring
  set A : Matrix V V ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ)) + x • G.adjMatrix ℝ
  have hAG : ∀ i j, ¬G.Adj i j → A i j = 1 := fun i j hij ↦ by simp [A, adjMatrix_apply, hij]
  have hAh : A.IsHermitian :=
    IsHermitian.add (by ext i j; simp) ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all x))
  have hpsd : ((x * G.smallestEigenvalue) • (1 : Matrix V V ℝ) - A).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨(isHermitian_one.smul
      (IsSelfAdjoint.all _)).sub hAh, fun y ↦ ?_⟩
    simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      star_trivial, sub_nonneg]
    exact hd.dotProduct_mulVec_ones_add_smul_adjMatrix_le hxd.le y
  have hmul : G.lovaszTheta * (d - G.smallestEigenvalue) ≤
      (x * G.smallestEigenvalue) * (d - G.smallestEigenvalue) :=
    mul_le_mul_of_nonneg_right (G.lovaszTheta_le_of_posSemidef_smul_one_sub hAG hpsd) hdenom.le
  refine hmul.trans_eq ?_
  simp only [x]
  field_simp [hdenom.ne']

/-- **The Hoffman–Lovász ratio bound in quotient form.** For a `d`-regular graph `G` with `d ≠ 0`
on a nonempty vertex type, `ϑ(G) ≤ n * (-λₙ) / (d - λₙ)`. -/
theorem IsRegularOfDegree.lovaszTheta_le_div [Nonempty V] [DecidableEq V] [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd₀ : d ≠ 0) :
    G.lovaszTheta ≤
      Fintype.card V * -G.smallestEigenvalue / (d - G.smallestEigenvalue) := by
  have hdenom : 0 < (d : ℝ) - G.smallestEigenvalue := by
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd₀)
    linarith [G.smallestEigenvalue_nonpos]
  rw [le_div_iff₀ hdenom]
  exact hd.lovaszTheta_mul_le

end SimpleGraph
