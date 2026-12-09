/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.LinearAlgebra.Matrix.Kronecker.Idempotents
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The adjacency spectra of complete, complete bipartite and complete equipartite graphs

The complete graph `Kₙ` on `n ≥ 1` vertices has adjacency spectrum `n - 1, (-1)^{n-1}`; the
complete bipartite graph `K_{a,b}` with `a, b ≥ 1` has adjacency spectrum `±√(ab)`, `0^{a+b-2}`;
and the complete equipartite graph `K_{r × t}` (Mathlib's
`SimpleGraph.completeEquipartiteGraph r t`, with `r ≥ 1` parts of size `t ≥ 1`) has adjacency
spectrum `t(r - 1)`, `0^{r(t - 1)}`, `(-t)^{r-1}`. These are equalities of multisets, so they
record the multiplicities.

Each comes from a spectral decomposition `A = ∑ θᵢ Eᵢ` into complete orthogonal idempotents,
turned into a multiset by `SimpleGraph.adjSpectrum_eq_sum_replicate_rank`; the multiplicity of
`θᵢ` is the rank of `Eᵢ`, which for an idempotent matrix is its trace. The idempotents are built
from the projections `v vᵀ / (vᵀ v)` onto lines, of rank `1`:
* on a type with `n` elements, the projection `P = J / n` onto the constant vectors, with `J` the
  all-ones matrix, gives `A(Kₙ) = J - I = (n - 1) P - (I - P)`;
* for `K_{a,b}`, the projections onto `√b 𝟙_V ± √a 𝟙_W` carry the eigenvalues `±√(ab)`, and the
  adjacency matrix vanishes on their common orthogonal complement;
* the adjacency matrix of `K_{r × t}` on `Fin r × Fin t` is the Kronecker product `A(K_r) ⊗ J_t`,
  with `J_t = t P_t`, so the Kronecker products of the idempotents `P, I - P` of the two factors
  (`CompleteOrthogonalIdempotents.kronecker`) decompose it with the eigenvalues `t(r - 1)`, `0`,
  `-t` and `0`.

## Main results

* `SimpleGraph.adjSpectrum_top`: for nonempty `V`, `Kₙ` has adjacency spectrum
  `n - 1, (-1)^{n-1}`.
* `SimpleGraph.adjSpectrum_completeEquipartiteGraph`: for `r, t ≥ 1`, `K_{r × t}` has adjacency
  spectrum `t(r - 1)`, `0^{r(t - 1)}`, `(-t)^{r-1}`.
* `SimpleGraph.adjSpectrum_completeBipartiteGraph`: for nonempty `V` and `W` with `a` and `b`
  elements, `K_{a,b}` has adjacency spectrum `√(ab)`, `-√(ab)`, `0^{a+b-2}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.1,
  p. 8, and §1.4.2, p. 8.
* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Additional
  result 2j, p. 13.
-/

public section

open Matrix
open scoped Kronecker

namespace SimpleGraph

section LineProjection

variable {ι : Type*} [Fintype ι]

/-- The orthogonal projection `v vᵀ / (vᵀ v)` onto the line spanned by a real vector `v`. -/
private noncomputable def lineProj (v : ι → ℝ) : Matrix ι ι ℝ :=
  (v ⬝ᵥ v)⁻¹ • vecMulVec v v

private theorem lineProj_mul_lineProj (v w : ι → ℝ) :
    lineProj v * lineProj w = ((v ⬝ᵥ v)⁻¹ * (w ⬝ᵥ w)⁻¹ * (v ⬝ᵥ w)) • vecMulVec v w := by
  rw [lineProj, lineProj, smul_mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]

private theorem isIdempotentElem_lineProj {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) :
    IsIdempotentElem (lineProj v) := by
  rw [IsIdempotentElem, lineProj_mul_lineProj, inv_mul_cancel_right₀ hv, lineProj]

private theorem lineProj_mul_lineProj_of_dotProduct_eq_zero {v w : ι → ℝ} (h : v ⬝ᵥ w = 0) :
    lineProj v * lineProj w = 0 := by
  rw [lineProj_mul_lineProj, h, mul_zero, zero_smul]

/-- An idempotent real matrix of trace `k` has rank `k`. -/
private theorem rank_eq_of_trace_eq {X : Matrix ι ι ℝ} (hX : IsIdempotentElem X) {k : ℕ}
    (h : X.trace = k) : X.rank = k := by
  exact_mod_cast hX.trace_eq_rank.symm.trans h

private theorem trace_lineProj {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) : (lineProj v).trace = 1 := by
  rw [lineProj, trace_smul, trace_vecMulVec, smul_eq_mul, inv_mul_cancel₀ hv]

private theorem rank_lineProj {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) : (lineProj v).rank = 1 :=
  rank_eq_of_trace_eq (isIdempotentElem_lineProj hv) (by rw [trace_lineProj hv, Nat.cast_one])

/-- The rank of a Kronecker product of idempotent real matrices is the product of the ranks. -/
private theorem rank_kronecker_of_isIdempotentElem {κ : Type*} [Fintype κ] {X : Matrix ι ι ℝ}
    {Y : Matrix κ κ ℝ} (hX : IsIdempotentElem X) (hY : IsIdempotentElem Y) :
    (X ⊗ₖ Y).rank = X.rank * Y.rank := by
  classical
  refine rank_eq_of_trace_eq ?_ ?_
  · rw [IsIdempotentElem, ← mul_kronecker_mul, hX.eq, hY.eq]
  · rw [trace_kronecker, hX.trace_eq_rank, hY.trace_eq_rank, Nat.cast_mul]

/-- The averaging matrix `J / n`, the projection onto the constant vectors. -/
private noncomputable abbrev averaging (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  lineProj fun _ : ι ↦ 1

private theorem one_dotProduct_one_ne_zero [Nonempty ι] :
    (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) ≠ 0 := by
  simp [dotProduct]

private theorem averaging_apply (i j : ι) : averaging ι i j = (Fintype.card ι : ℝ)⁻¹ := by
  simp [lineProj, dotProduct, vecMulVec_apply]

private theorem rank_one_sub_averaging [DecidableEq ι] [Nonempty ι] :
    (1 - averaging ι).rank = Fintype.card ι - 1 :=
  rank_eq_of_trace_eq (isIdempotentElem_lineProj one_dotProduct_one_ne_zero).one_sub <| by
    rw [trace_sub, trace_one, trace_lineProj one_dotProduct_one_ne_zero,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- The all-ones matrix is `n` times the averaging matrix. -/
private theorem of_one_eq_smul_averaging [Nonempty ι] :
    (of fun _ _ ↦ (1 : ℝ) : Matrix ι ι ℝ) = (Fintype.card ι : ℝ) • averaging ι := by
  ext
  simp [averaging_apply]

/-- The adjacency matrix `J - I` of the complete graph is `(n - 1) P - (I - P)` for the averaging
matrix `P`. -/
private theorem adjMatrix_top_eq_averaging [DecidableEq ι] [Nonempty ι] :
    (⊤ : SimpleGraph ι).adjMatrix ℝ =
      ((Fintype.card ι : ℝ) - 1) • averaging ι + (-1 : ℝ) • (1 - averaging ι) := by
  ext i j
  by_cases h : i = j <;> simp [h, sub_mul, averaging_apply]

end LineProjection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The spectrum of the complete graph.** On a nonempty vertex type with `n` elements, `Kₙ`
has adjacency spectrum `n - 1` together with `-1` of multiplicity `n - 1`. -/
theorem adjSpectrum_top [Nonempty V] :
    (⊤ : SimpleGraph V).adjSpectrum =
      ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
  have hE := CompleteOrthogonalIdempotents.of_isIdempotentElem
    (isIdempotentElem_lineProj (one_dotProduct_one_ne_zero (ι := V)))
  rw [adjSpectrum_eq_sum_replicate_rank (θ := ![(Fintype.card V : ℝ) - 1, -1]) hE ?_,
    Fin.sum_univ_two]
  · simp [rank_lineProj one_dotProduct_one_ne_zero, rank_one_sub_averaging, Multiset.singleton_add]
  · simpa [Fin.sum_univ_two] using adjMatrix_top_eq_averaging

/-- The adjacency matrix of `K_{r × t}` is the Kronecker product of the adjacency matrix of `K_r`
and the all-ones matrix of size `t`. -/
private theorem adjMatrix_completeEquipartiteGraph (r t : ℕ) :
    (completeEquipartiteGraph r t).adjMatrix ℝ =
      (⊤ : SimpleGraph (Fin r)).adjMatrix ℝ ⊗ₖ of fun _ _ ↦ (1 : ℝ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [adjMatrix_apply]

/-- **The spectrum of the complete equipartite graph.** For `r, t ≥ 1`, the complete equipartite
graph `K_{r × t}` with `r` parts of size `t` has adjacency spectrum `t(r - 1)`, together with `0`
of multiplicity `r(t - 1)` and `-t` of multiplicity `r - 1`. -/
theorem adjSpectrum_completeEquipartiteGraph {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (completeEquipartiteGraph r t).adjSpectrum =
      ((t : ℝ) * (r - 1)) ::ₘ Multiset.replicate (r * (t - 1)) 0 +
        Multiset.replicate (r - 1) (-(t : ℝ)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hPr := isIdempotentElem_lineProj (one_dotProduct_one_ne_zero (ι := Fin r))
  have hPt := isIdempotentElem_lineProj (one_dotProduct_one_ne_zero (ι := Fin t))
  have hE := (CompleteOrthogonalIdempotents.of_isIdempotentElem hPr).kronecker
    (CompleteOrthogonalIdempotents.of_isIdempotentElem hPt)
  have hA : (completeEquipartiteGraph r t).adjMatrix ℝ =
      ∑ p : Fin 2 × Fin 2, (![(r : ℝ) - 1, -1] p.1 * ![(t : ℝ), 0] p.2) •
        (![averaging (Fin r), 1 - averaging (Fin r)] p.1 ⊗ₖ
          ![averaging (Fin t), 1 - averaging (Fin t)] p.2) := by
    rw [adjMatrix_completeEquipartiteGraph, adjMatrix_top_eq_averaging, of_one_eq_smul_averaging,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin,
      add_kronecker, smul_kronecker, kronecker_smul, mul_zero, zero_smul, add_zero]
    module
  rw [adjSpectrum_eq_sum_replicate_rank
      (θ := fun p ↦ ![(r : ℝ) - 1, -1] p.1 * ![(t : ℝ), 0] p.2) hE hA, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    rank_kronecker_of_isIdempotentElem hPr hPt, rank_kronecker_of_isIdempotentElem hPr hPt.one_sub,
    rank_kronecker_of_isIdempotentElem hPr.one_sub hPt,
    rank_kronecker_of_isIdempotentElem hPr.one_sub hPt.one_sub,
    rank_lineProj one_dotProduct_one_ne_zero, rank_one_sub_averaging, Fintype.card_fin]
  have hrt : r * (t - 1) = (t - 1) + (r - 1) * (t - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp only [Nat.add_sub_cancel]
    ring
  rw [hrt, Multiset.replicate_add]
  norm_num [Multiset.singleton_add, mul_comm]
  abel

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **The spectrum of the complete bipartite graph.** For nonempty `V` and `W` with `a` and `b`
elements, `K_{a,b}` has adjacency spectrum `√(ab)`, `-√(ab)`, and `0` with multiplicity
`a + b - 2`. -/
theorem adjSpectrum_completeBipartiteGraph [DecidableRel (completeBipartiteGraph V W).Adj]
    [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).adjSpectrum =
      √(Fintype.card V * Fintype.card W : ℝ) ::ₘ -√(Fintype.card V * Fintype.card W : ℝ) ::ₘ
        Multiset.replicate (Fintype.card V + Fintype.card W - 2) 0 := by
  have ha : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hb : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsa := Real.sq_sqrt ha.le
  have hsb := Real.sq_sqrt hb.le
  -- The eigenvectors `√b 𝟙_V ± √a 𝟙_W` for the eigenvalues `±√(ab)`.
  set u : V ⊕ W → ℝ := Sum.elim (fun _ ↦ √(Fintype.card W : ℝ)) fun _ ↦ √(Fintype.card V : ℝ)
  set w : V ⊕ W → ℝ := Sum.elim (fun _ ↦ √(Fintype.card W : ℝ)) fun _ ↦ -√(Fintype.card V : ℝ)
  have huu : u ⬝ᵥ u = 2 * Fintype.card V * Fintype.card W := by
    simp [u, dotProduct, Fintype.sum_sum_type, ← sq, hsa, hsb]
    ring
  have hww : w ⬝ᵥ w = 2 * Fintype.card V * Fintype.card W := by
    simp [w, dotProduct, Fintype.sum_sum_type, ← sq, hsa, hsb]
    ring
  have huw : u ⬝ᵥ w = 0 := by
    simp [u, w, dotProduct, Fintype.sum_sum_type]
    ring
  have hu0 : u ⬝ᵥ u ≠ 0 := by rw [huu]; positivity
  have hw0 : w ⬝ᵥ w ≠ 0 := by rw [hww]; positivity
  have hPu := (isIdempotentElem_lineProj hu0).eq
  have hPw := (isIdempotentElem_lineProj hw0).eq
  have huw' := lineProj_mul_lineProj_of_dotProduct_eq_zero huw
  have hwu' := lineProj_mul_lineProj_of_dotProduct_eq_zero (dotProduct_comm u w ▸ huw)
  have hE : CompleteOrthogonalIdempotents
      ![lineProj u, lineProj w, 1 - lineProj u - lineProj w] := by
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [mul_sub, sub_mul]
    · simp [Fin.sum_univ_three]
  have hrank : (1 - lineProj u - lineProj w).rank = Fintype.card V + Fintype.card W - 2 :=
    rank_eq_of_trace_eq (by simpa using hE.idem 2) <| by
      rw [trace_sub, trace_sub, trace_one, trace_lineProj hu0, trace_lineProj hw0,
        Fintype.card_sum, Nat.cast_sub (by grind [Fintype.card_pos]), Nat.cast_two]
      ring
  rw [adjSpectrum_eq_sum_replicate_rank
    (θ := ![√(Fintype.card V * Fintype.card W : ℝ), -√(Fintype.card V * Fintype.card W : ℝ), 0])
    hE ?_, Fin.sum_univ_three]
  · simp [rank_lineProj hu0, rank_lineProj hw0, hrank, Multiset.singleton_add]
  · rw [Real.sqrt_mul ha.le]
    ext (x | y) (x' | y') <;>
      simp [lineProj, vecMulVec_apply, huu, hww, u, w, Fin.sum_univ_three] <;>
      field_simp <;>
      rw [hsa, hsb] <;>
      ring

end SimpleGraph
