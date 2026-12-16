/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.AllOnes
import TauCeti.LinearAlgebra.Projectivization.Projector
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

open Finset Matrix TauCeti
open scoped Kronecker

namespace SimpleGraph

/-- Recover a projection's multiplicity from its real trace. -/
private theorem rank_eq_of_isIdempotentElem_of_trace_eq {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {n : ℕ} (h : IsIdempotentElem M) (htr : M.trace = (n : ℝ)) :
    M.rank = n := by
  exact_mod_cast h.trace_eq_rank.symm.trans htr

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
/-- The eigenvector `√b 𝟙_X + √a 𝟙_Y` (for `i = true`) or `√b 𝟙_X - √a 𝟙_Y` (for `i = false`) of
`K_{a,b}`, where `a = |V|` and `b = |W|`. -/
private noncomputable def bipartiteVec (i : Bool) : V ⊕ W → ℝ :=
  Sum.elim (fun _ ↦ √(Fintype.card W)) fun _ ↦ if i then √(Fintype.card V) else -√(Fintype.card V)

omit [DecidableEq V] [DecidableEq W] in
/-- The Gram matrix of the eigenvectors: `uᵢ ⬝ᵥ uⱼ` is `2ab` if `i = j` and `0` otherwise. -/
private theorem bipartiteVec_dotProduct (i j : Bool) :
    bipartiteVec (V := V) (W := W) i ⬝ᵥ bipartiteVec j =
      if i = j then 2 * (Fintype.card V : ℝ) * Fintype.card W else 0 := by
  have hV := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have hW := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card W))
  simp only [dotProduct, Fintype.sum_sum_type, bipartiteVec, Sum.elim_inl, Sum.elim_inr,
    sum_const, card_univ, nsmul_eq_mul]
  cases i <;> cases j <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_neg,
    neg_mul, neg_neg, hV, hW] <;> ring

/-- The rank-one projectors onto the two eigenvectors of `K_{a,b}` are orthogonal idempotents of
trace `1`. -/
private theorem bipartiteProj_spec [Nonempty V] [Nonempty W] :
    OrthogonalIdempotents (fun i ↦ rankOneProjector (bipartiteVec (V := V) (W := W) i)) ∧
      ∀ i, (rankOneProjector (bipartiteVec (V := V) (W := W) i)).trace = 1 := by
  have hu (i : Bool) : bipartiteVec (V := V) (W := W) i ⬝ᵥ bipartiteVec i ≠ 0 := by
    simp only [bipartiteVec_dotProduct, ↓reduceIte]
    positivity
  refine ⟨⟨fun i ↦ isIdempotentElem_rankOneProjector _, fun i j hij ↦ ?_⟩, fun i ↦
    trace_rankOneProjector (hu i)⟩
  simp only [rankOneProjector_def, smul_mul_smul_comm, vecMulVec_mul_vecMulVec,
    bipartiteVec_dotProduct i j, hij, ↓reduceIte, zero_smul, vecMulVec_zero, smul_zero]

omit [DecidableEq V] [DecidableEq W] in
/-- The adjacency matrix of `K_{a,b}` is `√(ab)` times the difference of the two projectors. -/
private theorem adjMatrix_completeBipartiteGraph_eq :
    (completeBipartiteGraph V W).adjMatrix ℝ =
      √(Fintype.card V * Fintype.card W) • rankOneProjector (bipartiteVec true) -
        √(Fintype.card V * Fintype.card W) • rankOneProjector (bipartiteVec false) := by
  -- An off-diagonal entry has a vertex on each side, so both parts are nonempty there.
  have hab (x : V) (y : W) : √(Fintype.card V * Fintype.card W) *
      (√(Fintype.card W) * √(Fintype.card V)) / (2 * Fintype.card V * Fintype.card W) =
        (2⁻¹ : ℝ) := by
    have ha : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
    have hb : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y⟩)
    rw [mul_comm √(Fintype.card W : ℝ), ← Real.sqrt_mul ha.le, Real.mul_self_sqrt (by positivity)]
    field_simp
  -- The diagonal blocks vanish and the off-diagonal blocks reduce to `hab`.
  ext (x | x) (y | y) <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneProjector_apply,
      bipartiteVec_dotProduct, ↓reduceIte] <;>
    simp only [bipartiteVec, Sum.elim_inl, Sum.elim_inr, adjMatrix_apply,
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
  set E : Bool → Matrix (V ⊕ W) (V ⊕ W) ℝ := fun i ↦ rankOneProjector (bipartiteVec i)
  let θ : Option Bool → ℝ := fun o ↦ o.elim 0 fun i ↦
    if i then √(Fintype.card V * Fintype.card W) else -√(Fintype.card V * Fintype.card W)
  have hA : (completeBipartiteGraph V W).adjMatrix ℝ =
      ∑ o, θ o • (Option.elim · (1 - ∑ i, E i) E) o := by
    simp only [adjMatrix_completeBipartiteGraph_eq, Fintype.sum_option, Fintype.sum_bool,
      Option.elim_none, Option.elim_some, θ, E, zero_smul, zero_add, ite_true,
      Bool.false_eq_true, ite_false, neg_smul, sub_eq_add_neg]
  have hF := CompleteOrthogonalIdempotents.option hE
  have hr (i : Bool) : (E i).rank = 1 :=
    rank_eq_of_isIdempotentElem_of_trace_eq (hE.idem i) (by simpa using htr i)
  have hr₀ : (1 - (E true + E false)).rank = Fintype.card V + Fintype.card W - 2 := by
    have h : IsIdempotentElem (1 - (E true + E false)) := by simpa using hF.idem none
    have h2 : 2 ≤ Fintype.card V + Fintype.card W := by
      linarith [Fintype.card_pos (α := V), Fintype.card_pos (α := W)]
    apply rank_eq_of_isIdempotentElem_of_trace_eq h
    rw [trace_sub, trace_add, htr, htr, trace_one]
    push_cast [Fintype.card_sum, Nat.cast_sub h2]
    ring
  rw [adjSpectrum_eq_sum_replicate_rank hF hA, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_bool, hr, hr₀,
    ite_true, Bool.false_eq_true, ite_false, Multiset.replicate_one]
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
  simp [equipartiteQ]

/-- The entries of `B / t`: `t⁻¹` within a part, `0` across parts. -/
private theorem equipartiteP_apply {r t : ℕ} (v w : Fin r × Fin t) :
    equipartiteP r t v w = if v.1 = w.1 then (t : ℝ)⁻¹ else 0 := by
  simp [equipartiteP, Matrix.one_apply, mul_ite]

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
  · simp [J, trace_kronecker, htr]
    field_simp
  · simp [B, trace_kronecker, htr]
    field_simp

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
    apply rank_eq_of_isIdempotentElem_of_trace_eq hQ
    simpa using htrQ
  have hrPQ : (equipartiteP r t - equipartiteQ r t).rank = r - 1 := by
    have h : IsIdempotentElem (equipartiteP r t - equipartiteQ r t) := hE.idem false
    apply rank_eq_of_isIdempotentElem_of_trace_eq h
    rw [trace_sub, htrP, htrQ]
    push_cast [Nat.cast_sub hr]
    ring
  have hr₀ : (1 - (equipartiteQ r t + (equipartiteP r t - equipartiteQ r t))).rank =
      r * (t - 1) := by
    have h : IsIdempotentElem (1 - (equipartiteQ r t + (equipartiteP r t - equipartiteQ r t))) :=
      by simpa [E] using hF.idem none
    apply rank_eq_of_isIdempotentElem_of_trace_eq h
    rw [add_sub_cancel, trace_sub, trace_one, htrP]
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
    by_cases h : v.1 = w.1 <;> simp [h] <;> field_simp <;> ring
  rw [adjSpectrum_eq_sum_replicate_rank hF hA, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_bool, E, ite_true,
    Bool.false_eq_true, ite_false, hrQ, hrPQ, hr₀, Multiset.replicate_one]
  rw [Multiset.singleton_add, Multiset.add_cons, Multiset.cons_add]

end SimpleGraph
