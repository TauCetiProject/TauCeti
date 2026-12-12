/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The adjacency spectrum of complete bipartite graphs

The complete bipartite graph `K_{a,b} = completeBipartiteGraph V W`, with `a = #V ≥ 1` and
`b = #W ≥ 1`, has adjacency spectrum `√(ab), -√(ab)` and `0` with multiplicity `a + b - 2`
(Brouwer–Haemers, *Spectra of Graphs*, §1.4.2, p. 8).

The proof writes the adjacency matrix as a combination of three orthogonal idempotents: the
rank-one projections onto `√b 𝟙_V ± √a 𝟙_W`, which are eigenvectors with eigenvalues `±√(ab)`,
and the complementary projection onto the vectors whose entries sum to zero on each part, which
the adjacency matrix maps to `0`. The spectrum is then read off from
`SimpleGraph.adjSpectrum_eq_sum_replicate_rank`, with the ranks of the idempotents computed as
their traces.

## Main results

- `SimpleGraph.adjSpectrum_completeBipartiteGraph` : `K_{a,b}` has spectrum
  `√(ab), -√(ab), 0^{a+b-2}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.2,
  p. 8.
-/

public section

open Finset Matrix

namespace SimpleGraph

instance {V W : Type*} : DecidableRel (completeBipartiteGraph V W).Adj := fun v w ↦
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The vector `√b 𝟙_V + ε √a 𝟙_W` on `V ⊕ W`, where `a = #V` and `b = #W`: constant `√b` on
the left part and constant `ε √a` on the right part. For `ε = ±1` these are the two eigenvectors
of `K_{a,b}` for the nonzero eigenvalues. -/
private noncomputable def cbVec (ε : ℝ) : V ⊕ W → ℝ :=
  Sum.elim (fun _ => Real.sqrt (Fintype.card W)) (fun _ => ε * Real.sqrt (Fintype.card V))

/-- The rank-one projection onto `cbVec ε`, normalized by `‖cbVec ε‖² = 2ab`. -/
private noncomputable def cbProj (ε : ℝ) : Matrix (V ⊕ W) (V ⊕ W) ℝ :=
  (2 * (Fintype.card V : ℝ) * Fintype.card W)⁻¹ • vecMulVec (cbVec ε) (cbVec ε)

/-- The complementary projection: the projection onto the vectors whose entries sum to zero on
each part, which the adjacency matrix of `K_{a,b}` maps to `0`. -/
private noncomputable def cbProj0 : Matrix (V ⊕ W) (V ⊕ W) ℝ :=
  1 - cbProj 1 - cbProj (-1)

private lemma cbVec_dot_self {ε : ℝ} (hε : ε ^ 2 = 1) :
    cbVec ε ⬝ᵥ cbVec ε = 2 * (Fintype.card V : ℝ) * Fintype.card W := by
  have hA : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) = Fintype.card V :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hB : Real.sqrt (Fintype.card W : ℝ) * Real.sqrt (Fintype.card W) = Fintype.card W :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hεA : (ε * Real.sqrt (Fintype.card V : ℝ)) * (ε * Real.sqrt (Fintype.card V))
      = Fintype.card V := by
    calc (ε * Real.sqrt (Fintype.card V : ℝ)) * (ε * Real.sqrt (Fintype.card V))
        = ε ^ 2 * (Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) := by ring
      _ = Fintype.card V := by rw [hε, hA, one_mul]
  simp only [Matrix.dotProduct, Fintype.sum_sum_type, cbVec, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB, hεA]
  ring

private lemma cbVec_dot_neg : cbVec 1 ⬝ᵥ cbVec (-1) = 0 := by
  have hA : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) = Fintype.card V :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hB : Real.sqrt (Fintype.card W : ℝ) * Real.sqrt (Fintype.card W) = Fintype.card W :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hAneg : (1 * Real.sqrt (Fintype.card V : ℝ)) * (-1 * Real.sqrt (Fintype.card V))
      = -(Fintype.card V : ℝ) := by
    calc (1 * Real.sqrt (Fintype.card V : ℝ)) * (-1 * Real.sqrt (Fintype.card V))
        = -(Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V)) := by ring
      _ = -(Fintype.card V : ℝ) := by rw [hA]
  simp only [Matrix.dotProduct, Fintype.sum_sum_type, cbVec, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB, hAneg]
  ring

private lemma cbProj_mul_self {ε : ℝ} (hε : ε ^ 2 = 1) [Nonempty V] [Nonempty W] :
    cbProj ε * cbProj ε = cbProj ε := by
  have hAB : (2 : ℝ) * Fintype.card V * Fintype.card W ≠ 0 := by
    have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    positivity
  simp only [cbProj, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
    cbVec_dot_self hε, vecMulVec_smul, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hAB, mul_one]

private lemma cbProj_idem {ε : ℝ} (hε : ε ^ 2 = 1) [Nonempty V] [Nonempty W] :
    IsIdempotentElem (cbProj ε) :=
  cbProj_mul_self hε

private lemma cbProj_mul_neg [Nonempty V] [Nonempty W] : cbProj 1 * cbProj (-1) = 0 := by
  have h : vecMulVec (cbVec 1) (cbVec 1) * vecMulVec (cbVec (-1)) (cbVec (-1)) = 0 := by
    rw [vecMulVec_mul_vecMulVec, cbVec_dot_neg, zero_smul]
    ext i j
    simp [vecMulVec_apply]
  simp only [cbProj, Matrix.smul_mul, Matrix.mul_smul, h, smul_zero]

private lemma cbProj_neg_mul [Nonempty V] [Nonempty W] : cbProj (-1) * cbProj 1 = 0 := by
  have h : vecMulVec (cbVec (-1)) (cbVec (-1)) * vecMulVec (cbVec 1) (cbVec 1) = 0 := by
    rw [vecMulVec_mul_vecMulVec, Matrix.dotProduct_comm, cbVec_dot_neg, zero_smul]
    ext i j
    simp [vecMulVec_apply]
  simp only [cbProj, Matrix.smul_mul, Matrix.mul_smul, h, smul_zero]

private lemma cbProj0_idem [Nonempty V] [Nonempty W] : IsIdempotentElem cbProj0 := by
  have hp : cbProj 1 * cbProj 1 = cbProj 1 := cbProj_mul_self (by norm_num)
  have hq : cbProj (-1) * cbProj (-1) = cbProj (-1) := cbProj_mul_self (by norm_num)
  show (1 - cbProj 1 - cbProj (-1)) * (1 - cbProj 1 - cbProj (-1))
      = 1 - cbProj 1 - cbProj (-1)
  simp only [sub_mul, mul_sub, mul_one, one_mul, hp, hq, cbProj_mul_neg, cbProj_neg_mul]
  abel

private lemma cbProj_mul_cbProj0 [Nonempty V] [Nonempty W] : cbProj 1 * cbProj0 = 0 := by
  have hp : cbProj 1 * cbProj 1 = cbProj 1 := cbProj_mul_self (by norm_num)
  show cbProj 1 * (1 - cbProj 1 - cbProj (-1)) = 0
  simp only [mul_sub, mul_one, hp, cbProj_mul_neg, sub_self]

private lemma cbProj0_mul_cbProj [Nonempty V] [Nonempty W] : cbProj0 * cbProj 1 = 0 := by
  have hp : cbProj 1 * cbProj 1 = cbProj 1 := cbProj_mul_self (by norm_num)
  show (1 - cbProj 1 - cbProj (-1)) * cbProj 1 = 0
  simp only [sub_mul, one_mul, hp, cbProj_neg_mul, sub_self]

private lemma cbProj_neg_mul_cbProj0 [Nonempty V] [Nonempty W] : cbProj (-1) * cbProj0 = 0 := by
  have hq : cbProj (-1) * cbProj (-1) = cbProj (-1) := cbProj_mul_self (by norm_num)
  show cbProj (-1) * (1 - cbProj 1 - cbProj (-1)) = 0
  simp only [mul_sub, mul_one, hq, cbProj_neg_mul, sub_self]

private lemma cbProj0_mul_cbProj_neg [Nonempty V] [Nonempty W] : cbProj0 * cbProj (-1) = 0 := by
  have hq : cbProj (-1) * cbProj (-1) = cbProj (-1) := cbProj_mul_self (by norm_num)
  show (1 - cbProj 1 - cbProj (-1)) * cbProj (-1) = 0
  simp only [sub_mul, one_mul, hq, cbProj_mul_neg, sub_self]

private lemma cb_completeOrthogonal [Nonempty V] [Nonempty W] :
    CompleteOrthogonalIdempotents ![cbProj 1, cbProj (-1), cbProj0] := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, cbProj_mul_neg, cbProj_neg_mul,
      cbProj_mul_cbProj0, cbProj0_mul_cbProj, cbProj_neg_mul_cbProj0, cbProj0_mul_cbProj_neg]
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, cbProj0]
    abel

private lemma cb_adjMatrix_eq [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).adjMatrix ℝ
      = Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W) • cbProj 1
        + (-Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W)) • cbProj (-1) := by
  have hAB : (2 : ℝ) * Fintype.card V * Fintype.card W ≠ 0 := by
    have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    positivity
  have hs2 : Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W)
        * Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W)
      = (Fintype.card V : ℝ) * Fintype.card W :=
    Real.mul_self_sqrt (by positivity)
  have hBA : Real.sqrt (Fintype.card W : ℝ) * Real.sqrt (Fintype.card V)
      = Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
  have hBAneg : Real.sqrt (Fintype.card W : ℝ) * (-1 * Real.sqrt (Fintype.card V))
      = -Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W) := by
    rw [← hBA]; ring
  have hAB' : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card W)
      = Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have hAB'neg : (-1 * Real.sqrt (Fintype.card V : ℝ)) * Real.sqrt (Fintype.card W)
      = -Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W) := by
    rw [← hAB']; ring
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · rw [adjMatrix_apply, if_neg (by simp [completeBipartiteGraph_adj])]
    simp only [cbProj, cbVec, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Sum.elim_inl]
    ring
  · rw [adjMatrix_apply, if_pos (by simp [completeBipartiteGraph_adj])]
    simp only [cbProj, cbVec, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Sum.elim_inl, Sum.elim_inr, one_mul]
    rw [hBA, hBAneg]
    field_simp
    linarith [hs2]
  · rw [adjMatrix_apply, if_pos (by simp [completeBipartiteGraph_adj])]
    simp only [cbProj, cbVec, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Sum.elim_inl, Sum.elim_inr, one_mul]
    rw [hAB', hAB'neg]
    field_simp
    linarith [hs2]
  · rw [adjMatrix_apply, if_neg (by simp [completeBipartiteGraph_adj])]
    simp only [cbProj, cbVec, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Sum.elim_inr]
    ring

private lemma cbProj_trace {ε : ℝ} (hε : ε ^ 2 = 1) [Nonempty V] [Nonempty W] :
    (cbProj ε).trace = 1 := by
  have hAB : (2 : ℝ) * Fintype.card V * Fintype.card W ≠ 0 := by
    have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    positivity
  simp only [cbProj, Matrix.trace_smul, trace_vecMulVec, cbVec_dot_self hε, smul_eq_mul]
  exact inv_mul_cancel₀ hAB

private lemma cbProj_rank {ε : ℝ} (hε : ε ^ 2 = 1) [Nonempty V] [Nonempty W] :
    (cbProj ε).rank = 1 := by
  have h := (cbProj_idem hε).trace_eq_rank
  rw [cbProj_trace hε] at h
  exact_mod_cast h.symm

private lemma cbProj0_rank [Nonempty V] [Nonempty W] :
    cbProj0.rank = Fintype.card V + Fintype.card W - 2 := by
  have htr : cbProj0.trace = (Fintype.card V : ℝ) + Fintype.card W - 2 := by
    simp only [cbProj0, Matrix.trace_sub, Matrix.trace_one,
      cbProj_trace (by norm_num : (1 : ℝ) ^ 2 = 1), cbProj_trace (by norm_num : (-1 : ℝ) ^ 2 = 1),
      Fintype.card_sum]
    push_cast
    ring
  have h := cbProj0_idem.trace_eq_rank
  rw [htr] at h
  have h2 : 2 ≤ Fintype.card V + Fintype.card W := by
    have h1 := Fintype.card_pos (α := V)
    have h2 := Fintype.card_pos (α := W)
    omega
  apply Nat.cast_injective (R := ℝ)
  rw [← h, Nat.cast_sub h2]
  push_cast
  ring

/-- **The complete bipartite graph.** For `a, b ≥ 1`, `K_{a,b}` has spectrum `±√(ab)` and `0`
with multiplicity `a + b - 2`. (GraphSpectra 2.6) -/
theorem adjSpectrum_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).adjSpectrum =
      Real.sqrt (Fintype.card V * Fintype.card W) ::ₘ
        (-Real.sqrt (Fintype.card V * Fintype.card W)) ::ₘ
          Multiset.replicate (Fintype.card V + Fintype.card W - 2) 0 := by
  classical
  have hsqrt : Real.sqrt (Fintype.card V * Fintype.card W)
      = Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W) := by push_cast
  rw [hsqrt]
  calc (completeBipartiteGraph V W).adjSpectrum
      = ∑ i, Multiset.replicate (![cbProj 1, cbProj (-1), cbProj0] i).rank
          (![Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W),
            -Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W), 0] i) :=
        adjSpectrum_eq_sum_replicate_rank cb_completeOrthogonal (by
          rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, RCLike.ofReal_real_eq_id, id_eq, zero_smul,
            add_zero]
          exact cb_adjMatrix_eq)
    _ = Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W) ::ₘ
          (-Real.sqrt ((Fintype.card V : ℝ) * Fintype.card W)) ::ₘ
            Multiset.replicate (Fintype.card V + Fintype.card W - 2) 0 := by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, cbProj_rank (by norm_num : (1 : ℝ) ^ 2 = 1),
          cbProj_rank (by norm_num : (-1 : ℝ) ^ 2 = 1), cbProj0_rank, Multiset.replicate_one,
          Multiset.singleton_add]

end SimpleGraph
