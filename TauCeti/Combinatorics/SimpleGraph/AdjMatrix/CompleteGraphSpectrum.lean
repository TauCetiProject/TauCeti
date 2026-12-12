/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The adjacency spectrum of complete graphs

The complete graph `Kₙ = (⊤ : SimpleGraph V)`, with `n = #V ≥ 1`, has adjacency spectrum
`n - 1, (-1)^{n-1}` (Brouwer–Haemers, *Spectra of Graphs*, §1.4.1, p. 8).

The proof writes the adjacency matrix `A = J - I` as a combination of two orthogonal
idempotents: the rank-one projection `J/n` onto the all-ones vector, with eigenvalue `n - 1`,
and its complement `I - J/n`, with eigenvalue `-1`. The spectrum is then read off from
`SimpleGraph.adjSpectrum_eq_sum_replicate_rank`, with the ranks of the idempotents computed as
their traces.

## Main results

- `SimpleGraph.adjSpectrum_top` : `Kₙ` has spectrum `n - 1, (-1)^{n-1}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.1,
  p. 8.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rank-one projection onto the all-ones vector, `J/n` where `J` is the all-ones matrix. -/
private noncomputable def topProj : Matrix V V ℝ :=
  (Fintype.card V : ℝ)⁻¹ • vecMulVec 1 1

/-- The complementary projection `I - J/n`, onto the vectors whose entries sum to zero. -/
private noncomputable def topProj0 : Matrix V V ℝ :=
  1 - topProj

private lemma topProj_mul_self [Nonempty V] : topProj * topProj = topProj := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    positivity
  have hdot : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by
    simp [Matrix.dotProduct]
  simp only [topProj, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hdot,
    vecMulVec_smul, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]

private lemma topProj_idem [Nonempty V] : IsIdempotentElem topProj :=
  topProj_mul_self

private lemma topProj0_idem [Nonempty V] : IsIdempotentElem topProj0 := by
  show (1 - topProj) * (1 - topProj) = 1 - topProj
  simp only [sub_mul, mul_sub, mul_one, one_mul, topProj_mul_self]
  abel

private lemma topProj_mul_topProj0 [Nonempty V] : topProj * topProj0 = 0 := by
  show topProj * (1 - topProj) = 0
  simp only [mul_sub, mul_one, topProj_mul_self, sub_self]

private lemma topProj0_mul_topProj [Nonempty V] : topProj0 * topProj = 0 := by
  show (1 - topProj) * topProj = 0
  simp only [sub_mul, one_mul, topProj_mul_self, sub_self]

private lemma top_completeOrthogonal [Nonempty V] :
    CompleteOrthogonalIdempotents ![topProj, topProj0] := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, topProj_mul_topProj0, topProj0_mul_topProj]
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, topProj0]
    exact add_sub_cancel _ _

private lemma top_adjMatrix_eq [Nonempty V] :
    (⊤ : SimpleGraph V).adjMatrix ℝ
      = ((Fintype.card V : ℝ) - 1) • topProj + (-1) • topProj0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    positivity
  ext x y
  by_cases h : x = y
  · subst h
    rw [adjMatrix_apply, if_neg (by simp)]
    simp only [topProj0, topProj, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Pi.one_apply, mul_one, one_mul, Matrix.one_apply_eq]
    field_simp
    ring
  · rw [adjMatrix_apply, if_pos (by simp [h])]
    simp only [topProj0, topProj, vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Pi.one_apply, mul_one, one_mul, Matrix.one_apply_ne h]
    field_simp
    ring

private lemma topProj_trace [Nonempty V] : topProj.trace = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    positivity
  have hdot : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by
    simp [Matrix.dotProduct]
  simp only [topProj, Matrix.trace_smul, trace_vecMulVec, hdot, smul_eq_mul]
  exact inv_mul_cancel₀ hn

private lemma topProj_rank [Nonempty V] : topProj.rank = 1 := by
  have h := topProj_idem.trace_eq_rank
  rw [topProj_trace] at h
  exact_mod_cast h.symm

private lemma topProj0_rank [Nonempty V] : topProj0.rank = Fintype.card V - 1 := by
  have htr : topProj0.trace = (Fintype.card V : ℝ) - 1 := by
    simp only [topProj0, Matrix.trace_sub, Matrix.trace_one, topProj_trace]
  have h := topProj0_idem.trace_eq_rank
  rw [htr] at h
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  apply Nat.cast_injective (R := ℝ)
  rw [← h, Nat.cast_sub h1]
  push_cast
  ring

/-- **The complete graph.** `Kₙ`, `n ≥ 1`, has spectrum `n - 1, (-1)^{n-1}`. (GraphSpectra 2.6) -/
theorem adjSpectrum_top [Nonempty V] :
    (⊤ : SimpleGraph V).adjSpectrum =
      ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
  classical
  calc (⊤ : SimpleGraph V).adjSpectrum
      = ∑ i, Multiset.replicate (![topProj, topProj0] i).rank
          (![(Fintype.card V : ℝ) - 1, -1] i) :=
        adjSpectrum_eq_sum_replicate_rank top_completeOrthogonal (by
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            RCLike.ofReal_real_eq_id, id_eq]
          exact top_adjMatrix_eq)
    _ = ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, topProj_rank,
          topProj0_rank, Multiset.replicate_one, Multiset.singleton_add]

end SimpleGraph
