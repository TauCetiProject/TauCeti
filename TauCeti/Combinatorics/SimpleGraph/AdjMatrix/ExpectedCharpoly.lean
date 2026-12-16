/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Signed
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Analysis.MvPolynomial.RealStable

/-!
# Expected characteristic polynomials of random signings

Let `G` be a finite simple graph and choose the sign of each edge `e` independently, `1` with
probability `p e` and `-1` with probability `1 - p e`. The expected characteristic polynomial of
the signed adjacency matrix of this random signing is
`Σ_s (Π_e (p e if s e = 1, 1 - p e otherwise)) · det(x I - A_s)`.
This file proves that it is real-rooted, whatever the probabilities `p e ∈ [0, 1]`.

For uniform probabilities `p e = 1 / 2` the expected characteristic polynomial is the matching
polynomial (`SimpleGraph.sum_charpoly_signedAdjMatrix`). Fixing the signs of some edges and
letting the others be uniform also gives an expected characteristic polynomial of this form, with
`p e ∈ {0, 1/2, 1}`; varying the probability of one further edge interpolates between the two
choices of its sign. This is how Marcus, Spielman and Srivastava show that the characteristic
polynomials of the signings form an interlacing family, and hence that some signing has all its
eigenvalues at most the largest root of the matching polynomial.

## Main results

* `SimpleGraph.splits_sum_prod_charpoly_signedAdjMatrix`: the expected characteristic polynomial
  of a random signing with independent signs splits over `ℝ`.

## Implementation notes

Choose an orientation `(x, y)` of each edge `e` and put `aₑ = eₓ - e_y` and `bₑ = eₓ + e_y`. If
`rₑ` is `aₑ` when `s e = 1` and `bₑ` when `s e = -1`, then `rₑ rₑᵀ` has `1` at `(x, x)` and
`(y, y)` and `-s e` at `(x, y)` and `(y, x)`, so `Σₑ rₑ rₑᵀ = Deg - A_s` with `Deg` the degree
matrix, and `A_s = -(-Deg + Σₑ rₑ rₑᵀ)`. Identifying a signing with the set of edges signed `1`,
the expected characteristic polynomial is therefore an expected characteristic polynomial of
independent rank-one updates of the symmetric matrix `-Deg`, which is real-rooted by
`Matrix.IsSymm.splits_sum_prod_charpoly`.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132v2, Theorem 5.1
  (p. 8) and its proof (p. 12).
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The vector `eₓ + c e_y` for the chosen orientation `(x, y)` of an edge `e`. -/
private noncomputable def edgeVec (e : G.edgeSet) (c : ℝ) : V → ℝ :=
  Pi.single (e : Sym2 V).out.1 1 + c • Pi.single (e : Sym2 V).out.2 1

/-- For `c = ±1`, the outer product of `eₓ + c e_y` with itself has `1` on the diagonal at the two
endpoints of `e`, `c` off the diagonal at the two endpoints, and `0` elsewhere. -/
private theorem edgeVec_mul_edgeVec (e : G.edgeSet) {c : ℝ} (hc : c * c = 1) (i j : V) :
    edgeVec e c i * edgeVec e c j =
      if i ∈ (e : Sym2 V) ∧ j ∈ (e : Sym2 V) then (if i = j then 1 else c) else 0 := by
  obtain ⟨e, he⟩ := e
  replace he := G.not_isDiag_of_mem_edgeSet he
  have hmem (k : V) : k ∈ e ↔ k = e.out.1 ∨ k = e.out.2 := by
    rw [← Sym2.mk_fst_out_snd_out e, Sym2.mem_iff]
    simp only [Sym2.mk_fst_out_snd_out]
  have hne : e.out.1 ≠ e.out.2 := by
    rwa [← Sym2.mk_fst_out_snd_out e, Sym2.mk_isDiag_iff] at he
  simp only [edgeVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hmem]
  by_cases hi1 : i = e.out.1 <;> by_cases hi2 : i = e.out.2 <;>
    by_cases hj1 : j = e.out.1 <;> by_cases hj2 : j = e.out.2 <;>
    simp_all [eq_comm]

variable [Fintype V] [DecidableRel G.Adj]

/-- The signed Laplacian `Deg - A_s` is the sum over the edges `e` of `rₑ rₑᵀ`, where
`rₑ = eₓ - s(e) e_y` for the chosen orientation `(x, y)` of `e`. -/
private theorem sum_vecMulVec_edgeVec (s : G.edgeSet → ℤˣ) :
    ∑ e : G.edgeSet, vecMulVec (edgeVec e (-(s e : ℝ))) (edgeVec e (-(s e : ℝ))) =
      G.degMatrix ℝ - (G.signedAdjMatrix s).map (Int.castRingHom ℝ) := by
  ext i j
  have hsq (e : G.edgeSet) : -(s e : ℝ) * -(s e : ℝ) = 1 := by
    rw [neg_mul_neg]
    exact_mod_cast Int.units_coe_mul_self (s e)
  simp only [Matrix.sum_apply, vecMulVec_apply, edgeVec_mul_edgeVec _ (hsq _),
    Matrix.sub_apply, map_apply, degMatrix, diagonal_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [signedAdjMatrix_apply_self]
    simp only [and_self, ↓reduceIte, map_zero, sub_zero]
    rw [sum_boole, ← G.card_incidenceSet_eq_degree i, ← Fintype.card_subtype]
    exact congrArg _ <| Fintype.card_congr <|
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
      refine Fintype.sum_eq_zero _ fun e ↦ ite_eq_right fun h ↦ hadj ?_
      exact G.mem_edgeSet.1 (h ▸ e.property)

/-- **The expected characteristic polynomial of a random signing is real-rooted.** For
probabilities `p e ∈ [0, 1]` on the edges of a finite simple graph `G`, the weighted sum
`Σ_s (Π_e (p e if s e = 1, 1 - p e otherwise)) · det(x I - A_s)` of the characteristic
polynomials of the signed adjacency matrices `A_s` over all signings `s` splits over `ℝ`. -/
theorem splits_sum_prod_charpoly_signedAdjMatrix (p : G.edgeSet → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0 : ℝ) 1) :
    (∑ s : G.edgeSet → ℤˣ, C (∏ e, if s e = 1 then p e else 1 - p e) *
      (G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ)).Splits := by
  have hD : (-G.degMatrix ℝ).IsSymm := (isSymm_degMatrix ℝ G).neg
  convert hD.splits_sum_prod_charpoly (fun e : G.edgeSet ↦ edgeVec e (-1))
    (fun e : G.edgeSet ↦ edgeVec e 1) p hp using 1
  -- Identify a signing with the set of edges signed `1`.
  let toSigning (S : Finset G.edgeSet) : G.edgeSet → ℤˣ := fun e ↦ if e ∈ S then 1 else -1
  have htoSigning (S : Finset G.edgeSet) (e : G.edgeSet) : toSigning S e = 1 ↔ e ∈ S := by
    by_cases he : e ∈ S <;> simp [toSigning, he]
  let equiv : Finset G.edgeSet ≃ (G.edgeSet → ℤˣ) :=
    { toFun := toSigning
      invFun s := {e | s e = 1}
      left_inv S := by ext e; simp [htoSigning]
      right_inv s := by
        funext e
        rcases Int.units_eq_one_or (s e) with h | h <;> simp [toSigning, h] }
  refine (Fintype.sum_equiv equiv _ _ fun S ↦ ?_).symm
  simp only [equiv, Equiv.coe_fn_mk]
  congr 1
  · congr 1
    rw [← prod_mul_prod_compl S]
    congr 1 <;> refine prod_congr rfl fun e he ↦ ?_
    · rw [ite_eq_left ((htoSigning S e).2 he)]
    · rw [ite_eq_right (by rwa [htoSigning, ← mem_compl])]
  · rw [← charpoly_map]
    congr 1
    -- The update `-Deg + Σₑ rₑ rₑᵀ` is `-A_s`.
    have hr (e : G.edgeSet) :
        vecMulVec (edgeVec e (-(toSigning S e : ℝ))) (edgeVec e (-(toSigning S e : ℝ))) =
          if e ∈ S then vecMulVec (edgeVec e (-1)) (edgeVec e (-1))
          else vecMulVec (edgeVec e 1) (edgeVec e 1) := by
      by_cases he : e ∈ S <;> simp [toSigning, he]
    have hsum : ∑ e ∈ S, vecMulVec (edgeVec e (-1)) (edgeVec e (-1)) +
        ∑ e ∈ Sᶜ, vecMulVec (edgeVec e 1) (edgeVec e 1) =
          G.degMatrix ℝ - (G.signedAdjMatrix (toSigning S)).map (Int.castRingHom ℝ) := by
      rw [← sum_vecMulVec_edgeVec, ← sum_add_sum_compl S]
      congr 1 <;> refine sum_congr rfl fun e he ↦ ?_ <;> rw [hr]
      · rw [ite_eq_left he]
      · rw [ite_eq_right (mem_compl.1 he)]
    rw [add_assoc, hsum]
    abel

end SimpleGraph
