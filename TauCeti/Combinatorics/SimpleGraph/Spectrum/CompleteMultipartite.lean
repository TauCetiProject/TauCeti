/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Spectra of complete bipartite and complete equipartite graphs

The adjacency spectrum of the complete bipartite graph `K_{a,b}`, for `a, b ≥ 1`, is
`√(ab)`, `-√(ab)` and `0` with multiplicity `a + b - 2`; that of the complete equipartite graph
`K_{r × t}` (`r` parts of size `t`, Mathlib's `completeEquipartiteGraph r t`), for `r, t ≥ 1`, is
`t(r - 1)`, `0` with multiplicity `r(t - 1)` and `-t` with multiplicity `r - 1`.

Both are read off from a decomposition `A = ∑ θᵢ Eᵢ` of the adjacency matrix along a complete
family of orthogonal idempotents (`SimpleGraph.adjSpectrum_eq_sum_replicate_rank`), whose ranks
are their traces. For `K_{a,b}` with parts `X` and `Y`, the `Eᵢ` are the orthogonal projections
onto the eigenvectors `√b 𝟙_X ± √a 𝟙_Y`, with eigenvalues `±√(ab)`, and onto their orthogonal
complement, which `A` maps to `0`. For `K_{r × t}` on `n = rt` vertices, `A = J - B` with `J` the
all-ones matrix and `B` the block-diagonal matrix of the all-ones blocks of the parts; the
idempotents are `J/n`, `B/t - J/n` and `1 - B/t`, of traces `1`, `r - 1` and `r(t - 1)`.

## Main results

* `SimpleGraph.adjSpectrum_completeBipartiteGraph`: the spectrum of `K_{a,b}`.
* `SimpleGraph.adjSpectrum_completeEquipartiteGraph`: the spectrum of `K_{r × t}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.2,
  p. 8.
-/

public section

open Finset Matrix
open scoped Kronecker

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **The complete bipartite graph.** If both parts are nonempty, of sizes `a` and `b`, the
adjacency spectrum of `K_{a,b}` is `√(ab)`, `-√(ab)` and `0` with multiplicity `a + b - 2`. -/
theorem adjSpectrum_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).adjSpectrum =
      Real.sqrt (Fintype.card V * Fintype.card W) ::ₘ
        (-Real.sqrt (Fintype.card V * Fintype.card W)) ::ₘ
          Multiset.replicate (Fintype.card V + Fintype.card W - 2) 0 := by
  set a : ℝ := (Fintype.card V : ℝ) with ha_def
  set b : ℝ := (Fintype.card W : ℝ) with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  -- The eigenvectors `√b 𝟙_X + σ √a 𝟙_Y` for the signs `σ = ±1`.
  let σ : Bool → ℝ := fun i ↦ if i then 1 else -1
  have hσ (i j : Bool) : 1 + σ i * σ j = if i = j then 2 else 0 := by
    cases i <;> cases j <;> norm_num [σ]
  let u : Bool → V ⊕ W → ℝ := fun i ↦ Sum.elim (fun _ ↦ √b) (fun _ ↦ σ i * √a)
  have hdot (i j : Bool) : u i ⬝ᵥ u j = a * b * (1 + σ i * σ j) := by
    simp only [dotProduct, Fintype.sum_sum_type, u, Sum.elim_inl, Sum.elim_inr, sum_const,
      card_univ, nsmul_eq_mul]
    rw [Real.mul_self_sqrt hb.le, mul_mul_mul_comm, Real.mul_self_sqrt ha.le, ← ha_def, ← hb_def]
    ring
  let E : Bool → Matrix (V ⊕ W) (V ⊕ W) ℝ := fun i ↦ (2 * a * b)⁻¹ • vecMulVec (u i) (u i)
  have hE : OrthogonalIdempotents E := by
    refine OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ ?_
    simp only [E, smul_mul_smul_comm, vecMulVec_mul_vecMulVec, hdot, hσ]
    split_ifs with h
    · subst h
      rw [vecMulVec_smul, smul_smul]
      congr 1
      field_simp
    · simp
  have htr (i : Bool) : (E i).trace = 1 := by
    simp only [E, trace_smul, trace_vecMulVec, hdot, hσ, ite_true, smul_eq_mul]
    field_simp
  let θ : Option Bool → ℝ := fun o ↦ o.elim 0 fun i ↦ σ i * √(a * b)
  have hA : (completeBipartiteGraph V W).adjMatrix ℝ =
      ∑ o, θ o • (Option.elim · (1 - ∑ i, E i) E) o := by
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, θ, zero_smul, zero_add,
      Fintype.sum_bool]
    ext (x | x) (y | y) <;>
      simp [E, u, σ, vecMulVec_apply, adjMatrix_apply, Real.sqrt_mul ha.le] <;>
      field_simp <;> simp only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] <;> ring
  have hF := CompleteOrthogonalIdempotents.option hE
  have hr (i : Bool) : (E i).rank = 1 := by
    exact_mod_cast (hE.idem i).trace_eq_rank.symm.trans (htr i)
  have hr₀ : (1 - (E true + E false)).rank = Fintype.card V + Fintype.card W - 2 := by
    have h : IsIdempotentElem (1 - (E true + E false)) := by simpa using hF.idem none
    rw [← Nat.cast_inj (R := ℝ), ← h.trace_eq_rank, trace_sub, trace_add, htr, htr, trace_one,
      Fintype.card_sum,
      Nat.cast_sub (by linarith [Fintype.card_pos (α := V), Fintype.card_pos (α := W)])]
    push_cast
    ring
  rw [adjSpectrum_eq_sum_replicate_rank hF hA, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_bool, hr, hr₀, σ, ite_true, one_mul,
    Bool.false_eq_true, ite_false, neg_one_mul, Multiset.replicate_one]
  rw [add_comm, Multiset.singleton_add, Multiset.cons_add, Multiset.singleton_add]

/-- The two projections behind the spectrum of `K_{r × t}`: with `J` the all-ones matrix on
`Fin r × Fin t` and `B` the block-diagonal matrix of the all-ones blocks of the parts, `J / (rt)`
and `B / t` are idempotents of traces `1` and `r`, and `J / (rt)` lies below `B / t`. -/
private theorem projections_completeEquipartite {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    let J : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := (of fun _ _ ↦ 1) ⊗ₖ of fun _ _ ↦ 1
    let B : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := 1 ⊗ₖ of fun _ _ ↦ 1
    let Q := ((r : ℝ) * t)⁻¹ • J
    let P := (t : ℝ)⁻¹ • B
    IsIdempotentElem Q ∧ IsIdempotentElem P ∧ P * Q = Q ∧ Q * P = Q ∧ Q.trace = 1 ∧
      P.trace = r := by
  intro J B Q P
  have ht' : (t : ℝ) ≠ 0 := by positivity
  have hJ (m : ℕ) : (of fun _ _ ↦ (1 : ℝ) : Matrix (Fin m) (Fin m) ℝ) * of (fun _ _ ↦ 1) =
      (m : ℝ) • of fun _ _ ↦ 1 := by
    rw [of_one_mul_of_one, Fintype.card_fin]
  have htr (m : ℕ) : (of fun _ _ ↦ (1 : ℝ) : Matrix (Fin m) (Fin m) ℝ).trace = m := by
    simp [trace]
  have hJJ : J * J = ((r : ℝ) * t) • J := by
    rw [← mul_kronecker_mul, hJ, hJ, smul_kronecker, kronecker_smul, smul_smul]
  have hJB : J * B = (t : ℝ) • J := by
    rw [← mul_kronecker_mul, Matrix.mul_one, hJ, kronecker_smul]
  have hBJ : B * J = (t : ℝ) • J := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hJ, kronecker_smul]
  have hBB : B * B = (t : ℝ) • B := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hJ, kronecker_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, smul_mul_smul_comm, hJJ, smul_smul, inv_mul_cancel_right₀ (by positivity)]
  · rw [IsIdempotentElem, smul_mul_smul_comm, hBB, smul_smul, inv_mul_cancel_right₀ ht']
  · rw [smul_mul_smul_comm, hBJ, smul_smul, mul_comm, mul_inv_cancel_left₀ ht']
  · rw [smul_mul_smul_comm, hJB, smul_smul, inv_mul_cancel_right₀ ht']
  · rw [trace_smul, trace_kronecker, htr, htr, smul_eq_mul, inv_mul_cancel₀ (by positivity)]
  · rw [trace_smul, trace_kronecker, htr, trace_one, Fintype.card_fin, smul_eq_mul,
      mul_comm (r : ℝ), inv_mul_cancel_left₀ ht']

/-- **The complete equipartite graph.** For `r, t ≥ 1`, the adjacency spectrum of `K_{r × t}`
(`r` parts of size `t`) is `t(r - 1)`, `0` with multiplicity `r(t - 1)` and `-t` with
multiplicity `r - 1`. -/
theorem adjSpectrum_completeEquipartiteGraph {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (completeEquipartiteGraph r t).adjSpectrum =
      ((t : ℝ) * (r - 1)) ::ₘ Multiset.replicate (r * (t - 1)) 0 +
        Multiset.replicate (r - 1) (-(t : ℝ)) := by
  -- `J` is the all-ones matrix and `B` the block-diagonal matrix of the all-ones blocks.
  let J : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := (of fun _ _ ↦ 1) ⊗ₖ of fun _ _ ↦ 1
  let B : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := 1 ⊗ₖ of fun _ _ ↦ 1
  let Q := ((r : ℝ) * t)⁻¹ • J
  let P := (t : ℝ)⁻¹ • B
  obtain ⟨hQ, hP, hPQ, hQP, htrQ, htrP⟩ : IsIdempotentElem Q ∧ IsIdempotentElem P ∧ P * Q = Q ∧
      Q * P = Q ∧ Q.trace = 1 ∧ P.trace = r := projections_completeEquipartite hr ht
  let E : Bool → Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := fun i ↦ if i then Q else P - Q
  have hE : OrthogonalIdempotents E := by
    refine OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ ?_
    cases i <;> cases j <;>
      simp [E, mul_sub, sub_mul, hP.eq, hQ.eq, hPQ, hQP]
  have hF := CompleteOrthogonalIdempotents.option hE
  have hrQ : Q.rank = 1 := by exact_mod_cast hQ.trace_eq_rank.symm.trans htrQ
  have hrPQ : (P - Q).rank = r - 1 := by
    have h : IsIdempotentElem (P - Q) := hE.idem false
    rw [← Nat.cast_inj (R := ℝ), ← h.trace_eq_rank, trace_sub, htrP, htrQ, Nat.cast_sub hr,
      Nat.cast_one]
  have hr₀ : (1 - (Q + (P - Q))).rank = r * (t - 1) := by
    have h : IsIdempotentElem (1 - (Q + (P - Q))) := by simpa [E] using hF.idem none
    rw [← Nat.cast_inj (R := ℝ), ← h.trace_eq_rank, add_sub_cancel, trace_sub, trace_one, htrP,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub ht, Nat.cast_one]
    ring
  let θ : Option Bool → ℝ := fun o ↦ o.elim 0 fun i ↦ if i then (t : ℝ) * (r - 1) else -t
  have hA : (completeEquipartiteGraph r t).adjMatrix ℝ =
      ∑ o, θ o • (Option.elim · (1 - ∑ i, E i) E) o := by
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have ht' : (t : ℝ) ≠ 0 := by positivity
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, θ, zero_smul, zero_add,
      Fintype.sum_bool, E, ite_true, Bool.false_eq_true, ite_false]
    ext v w
    by_cases h : v.1 = w.1 <;>
      simp [adjMatrix_apply, Q, P, J, B, Matrix.one_apply, h] <;>
      field_simp <;> ring
  rw [adjSpectrum_eq_sum_replicate_rank hF hA, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_bool, E, ite_true,
    Bool.false_eq_true, ite_false, hrQ, hrPQ, hr₀, Multiset.replicate_one]
  rw [Multiset.singleton_add, Multiset.add_cons, Multiset.cons_add]

end SimpleGraph
