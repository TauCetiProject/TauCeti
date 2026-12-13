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

/-- The sign `1` or `-1` that tells the two eigenvectors `√b 𝟙_X ± √a 𝟙_Y` of `K_{a,b}` apart. -/
private def bipartiteSign (i : Bool) : ℝ := if i then 1 else -1

/-- Products of the signs: `1 + σᵢ σⱼ` is `2` if `i = j` and `0` otherwise. -/
private theorem one_add_bipartiteSign_mul (i j : Bool) :
    1 + bipartiteSign i * bipartiteSign j = if i = j then 2 else 0 := by
  cases i <;> cases j <;> norm_num [bipartiteSign]

omit [DecidableEq V] [DecidableEq W] in
/-- The eigenvector `√b 𝟙_X + σ √a 𝟙_Y` of `K_{a,b}`, where `a = |V|`, `b = |W|` and `σ = ±1`. -/
private noncomputable def bipartiteVec (i : Bool) : V ⊕ W → ℝ :=
  Sum.elim (fun _ ↦ √(Fintype.card W)) fun _ ↦ bipartiteSign i * √(Fintype.card V)

omit [DecidableEq V] [DecidableEq W] in
/-- The Gram matrix of the eigenvectors: `uᵢ ⬝ᵥ uⱼ = ab (1 + σᵢ σⱼ)`. -/
private theorem bipartiteVec_dotProduct (i j : Bool) :
    bipartiteVec (V := V) (W := W) i ⬝ᵥ bipartiteVec j =
      Fintype.card V * Fintype.card W * (1 + bipartiteSign i * bipartiteSign j) := by
  simp only [dotProduct, Fintype.sum_sum_type, bipartiteVec, Sum.elim_inl, Sum.elim_inr,
    sum_const, card_univ, nsmul_eq_mul]
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _), mul_mul_mul_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

omit [DecidableEq V] [DecidableEq W] in
/-- The orthogonal projection onto `bipartiteVec i`. -/
private noncomputable def bipartiteProj (i : Bool) : Matrix (V ⊕ W) (V ⊕ W) ℝ :=
  (2 * Fintype.card V * Fintype.card W : ℝ)⁻¹ • vecMulVec (bipartiteVec i) (bipartiteVec i)

/-- The two projections behind the spectrum of `K_{a,b}` are orthogonal idempotents of
trace `1`. -/
private theorem bipartiteProj_spec [Nonempty V] [Nonempty W] :
    OrthogonalIdempotents (bipartiteProj (V := V) (W := W)) ∧
      ∀ i, (bipartiteProj (V := V) (W := W) i).trace = 1 := by
  have ha : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hb : (Fintype.card W : ℝ) ≠ 0 := by positivity
  refine ⟨OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [bipartiteProj, smul_mul_smul_comm, vecMulVec_mul_vecMulVec,
      bipartiteVec_dotProduct, one_add_bipartiteSign_mul]
    split_ifs with h
    · subst h
      rw [vecMulVec_smul, smul_smul]
      congr 1
      field_simp
    · simp only [mul_zero, zero_smul, vecMulVec_zero, smul_zero]
  · simp only [bipartiteProj, trace_smul, trace_vecMulVec, bipartiteVec_dotProduct,
      one_add_bipartiteSign_mul, ite_true, smul_eq_mul]
    field_simp

omit [DecidableEq V] [DecidableEq W] in
/-- The adjacency matrix of `K_{a,b}` is `√(ab)` times the difference of the two projections. -/
private theorem adjMatrix_completeBipartiteGraph_eq :
    (completeBipartiteGraph V W).adjMatrix ℝ =
      √(Fintype.card V * Fintype.card W) • bipartiteProj true -
        √(Fintype.card V * Fintype.card W) • bipartiteProj false := by
  set a : ℝ := (Fintype.card V : ℝ)
  set b : ℝ := (Fintype.card W : ℝ)
  -- An off-diagonal entry has a vertex on each side, so both parts are nonempty there.
  have hab (x : V) (y : W) : (2 * a * b)⁻¹ * (√(a * b) * (√a * √b)) = 2⁻¹ := by
    have ha : 0 < a := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
    have hb : 0 < b := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y⟩)
    rw [← Real.sqrt_mul ha.le, Real.mul_self_sqrt (by positivity)]
    field_simp
  -- The diagonal blocks vanish and the off-diagonal blocks reduce to `hab`.
  ext (x | x) (y | y) <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, bipartiteProj, vecMulVec_apply,
      bipartiteVec, bipartiteSign, Sum.elim_inl, Sum.elim_inr, adjMatrix_apply,
      completeBipartiteGraph_adj, ite_true, Bool.false_eq_true, ite_false, Sum.isLeft_inl,
      Sum.isRight_inl, Sum.isLeft_inr, Sum.isRight_inr, and_false, false_and, and_self, or_false,
      false_or]
  · ring
  · linear_combination -2 * hab x y
  · linear_combination -2 * hab y x
  · ring

/-- **The complete bipartite graph.** If both parts are nonempty, of sizes `a` and `b`, the
adjacency spectrum of `K_{a,b}` is `√(ab)`, `-√(ab)` and `0` with multiplicity `a + b - 2`. -/
theorem adjSpectrum_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).adjSpectrum =
      Real.sqrt (Fintype.card V * Fintype.card W) ::ₘ
        (-Real.sqrt (Fintype.card V * Fintype.card W)) ::ₘ
          Multiset.replicate (Fintype.card V + Fintype.card W - 2) 0 := by
  obtain ⟨hE, htr⟩ := bipartiteProj_spec (V := V) (W := W)
  let θ : Option Bool → ℝ :=
    fun o ↦ o.elim 0 fun i ↦ bipartiteSign i * √(Fintype.card V * Fintype.card W)
  have hA : (completeBipartiteGraph V W).adjMatrix ℝ =
      ∑ o, θ o • (Option.elim · (1 - ∑ i, bipartiteProj i) bipartiteProj) o := by
    simp only [adjMatrix_completeBipartiteGraph_eq, Fintype.sum_option, Fintype.sum_bool,
      Option.elim_none, Option.elim_some, θ, bipartiteSign, zero_smul, zero_add, ite_true,
      Bool.false_eq_true, ite_false, one_mul, neg_one_mul, neg_smul, sub_eq_add_neg]
  have hF := CompleteOrthogonalIdempotents.option hE
  have hr (i : Bool) : (bipartiteProj (V := V) (W := W) i).rank = 1 := by
    exact_mod_cast (hE.idem i).trace_eq_rank.symm.trans (htr i)
  have hr₀ : (1 - (bipartiteProj (V := V) (W := W) true + bipartiteProj false)).rank =
      Fintype.card V + Fintype.card W - 2 := by
    have h : IsIdempotentElem (1 - (bipartiteProj (V := V) (W := W) true + bipartiteProj false)) :=
      by simpa using hF.idem none
    have h2 : 2 ≤ Fintype.card V + Fintype.card W := by
      linarith [Fintype.card_pos (α := V), Fintype.card_pos (α := W)]
    rw [← Nat.cast_inj (R := ℝ), ← h.trace_eq_rank, trace_sub, trace_add, htr, htr, trace_one]
    push_cast [Fintype.card_sum, Nat.cast_sub h2]
    ring
  rw [adjSpectrum_eq_sum_replicate_rank hF hA, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_bool, hr, hr₀, bipartiteSign,
    ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul, Multiset.replicate_one]
  rw [add_comm, Multiset.singleton_add, Multiset.cons_add, Multiset.singleton_add]

/-- The normalised all-ones matrix `J / (rt)` on `Fin r × Fin t`. -/
private noncomputable def equipartiteQ (r t : ℕ) : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ :=
  ((r : ℝ) * t)⁻¹ • ((of fun _ _ ↦ 1) ⊗ₖ of fun _ _ ↦ 1)

/-- The normalised block-diagonal matrix `B / t` on `Fin r × Fin t`, where `B` has the all-ones
blocks of the parts `{i} × Fin t` on its diagonal. -/
private noncomputable def equipartiteP (r t : ℕ) : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ :=
  (t : ℝ)⁻¹ • (1 ⊗ₖ of fun _ _ ↦ 1)

/-- Every entry of `J / (rt)` is `(rt)⁻¹`. -/
private theorem equipartiteQ_apply {r t : ℕ} (v w : Fin r × Fin t) :
    equipartiteQ r t v w = ((r : ℝ) * t)⁻¹ := by
  rw [equipartiteQ, Matrix.smul_apply, kroneckerMap_apply, of_apply, of_apply, mul_one, smul_eq_mul,
    mul_one]

/-- The entries of `B / t`: `t⁻¹` within a part, `0` across parts. -/
private theorem equipartiteP_apply {r t : ℕ} (v w : Fin r × Fin t) :
    equipartiteP r t v w = if v.1 = w.1 then (t : ℝ)⁻¹ else 0 := by
  rw [equipartiteP, Matrix.smul_apply, kroneckerMap_apply, of_apply, mul_one, Matrix.one_apply,
    smul_eq_mul]
  split_ifs <;> simp only [mul_one, mul_zero]

/-- The two projections behind the spectrum of `K_{r × t}`: `J / (rt)` and `B / t` are
idempotents of traces `1` and `r`, and `J / (rt)` lies below `B / t`. -/
private theorem projections_completeEquipartite {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    IsIdempotentElem (equipartiteQ r t) ∧ IsIdempotentElem (equipartiteP r t) ∧
      equipartiteP r t * equipartiteQ r t = equipartiteQ r t ∧
      equipartiteQ r t * equipartiteP r t = equipartiteQ r t ∧
      (equipartiteQ r t).trace = 1 ∧ (equipartiteP r t).trace = r := by
  rw [equipartiteQ, equipartiteP]
  have ht' : (t : ℝ) ≠ 0 := by positivity
  have hJ (m : ℕ) : (of fun _ _ ↦ (1 : ℝ) : Matrix (Fin m) (Fin m) ℝ) * of (fun _ _ ↦ 1) =
      (m : ℝ) • of fun _ _ ↦ 1 := by
    rw [of_one_mul_of_one, Fintype.card_fin]
  have htr (m : ℕ) : (of fun _ _ ↦ (1 : ℝ) : Matrix (Fin m) (Fin m) ℝ).trace = m := by
    simp [trace]
  set J : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := (of fun _ _ ↦ 1) ⊗ₖ of fun _ _ ↦ 1
  set B : Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := 1 ⊗ₖ of fun _ _ ↦ 1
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
  obtain ⟨hQ, hP, hPQ, hQP, htrQ, htrP⟩ := projections_completeEquipartite hr ht
  let E : Bool → Matrix (Fin r × Fin t) (Fin r × Fin t) ℝ := fun i ↦
    if i then equipartiteQ r t else equipartiteP r t - equipartiteQ r t
  have hE : OrthogonalIdempotents E := by
    refine OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ ?_
    cases i <;> cases j <;>
      simp [E, mul_sub, sub_mul, hP.eq, hQ.eq, hPQ, hQP]
  have hF := CompleteOrthogonalIdempotents.option hE
  have hrQ : (equipartiteQ r t).rank = 1 := by
    exact_mod_cast hQ.trace_eq_rank.symm.trans htrQ
  have hrPQ : (equipartiteP r t - equipartiteQ r t).rank = r - 1 := by
    have h : IsIdempotentElem (equipartiteP r t - equipartiteQ r t) := hE.idem false
    rw [← Nat.cast_inj (R := ℝ), ← h.trace_eq_rank, trace_sub, htrP, htrQ]
    push_cast [Nat.cast_sub hr]
    ring
  have hr₀ : (1 - (equipartiteQ r t + (equipartiteP r t - equipartiteQ r t))).rank =
      r * (t - 1) := by
    have h : IsIdempotentElem (1 - (equipartiteQ r t + (equipartiteP r t - equipartiteQ r t))) :=
      by simpa [E] using hF.idem none
    rw [← Nat.cast_inj (R := ℝ), ← h.trace_eq_rank, add_sub_cancel, trace_sub, trace_one, htrP]
    push_cast [Fintype.card_prod, Fintype.card_fin, Nat.cast_sub ht]
    ring
  let θ : Option Bool → ℝ := fun o ↦ o.elim 0 fun i ↦ if i then (t : ℝ) * (r - 1) else -t
  have hA : (completeEquipartiteGraph r t).adjMatrix ℝ =
      ∑ o, θ o • (Option.elim · (1 - ∑ i, E i) E) o := by
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have ht' : (t : ℝ) ≠ 0 := by positivity
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, θ, zero_smul, zero_add,
      Fintype.sum_bool, E, ite_true, Bool.false_eq_true, ite_false]
    ext v w
    simp only [adjMatrix_apply, completeEquipartiteGraph_adj, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, equipartiteQ_apply, equipartiteP_apply]
    by_cases h : v.1 = w.1
    · simp only [h, ne_eq, not_true_eq_false, ite_true, ite_false]
      field_simp
      ring
    · simp only [h, ne_eq, not_false_eq_true, ite_true, ite_false]
      field_simp
      ring
  rw [adjSpectrum_eq_sum_replicate_rank hF hA, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_bool, E, ite_true,
    Bool.false_eq_true, ite_false, hrQ, hrPQ, hr₀, Multiset.replicate_one]
  rw [Multiset.singleton_add, Multiset.add_cons, Multiset.cons_add]

end SimpleGraph
