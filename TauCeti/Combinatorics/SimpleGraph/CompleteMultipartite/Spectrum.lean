/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Averaging
import TauCeti.LinearAlgebra.Matrix.Kronecker.Idempotents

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
from the projectors `v vᵀ / (vᵀ v)` onto lines (`TauCeti.rankOneProjector`), of rank `1`:
* on a type with `n` elements, the projection `P = J / n` onto the constant vectors, with `J` the
  all-ones matrix, gives `A(Kₙ) = J - I = (n - 1) P - (I - P)`;
* for `K_{a,b}`, the projections onto `√b 𝟙_V ± √a 𝟙_W` carry the eigenvalues `±√(ab)`, and the
  adjacency matrix vanishes on their common orthogonal complement;
* the adjacency matrix of `K_{r × t}` on `Fin r × Fin t` is the Kronecker product `A(K_r) ⊗ J_t`,
  with `J_t = t P_t`, so the Kronecker products of the idempotents `P, I - P` of the two factors
  (`CompleteOrthogonalIdempotents.kronecker`) decompose it with the eigenvalues `t(r - 1)`, `0`,
  `-t` and `0`.

## Main results

* `SimpleGraph.adjMatrix_top_eq_averaging`: the decomposition `A(Kₙ) = (n - 1) P - (I - P)` along
  the averaging matrix `P = J / n` (`TauCeti.Matrix.averaging`).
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

open Matrix TauCeti TauCeti.Matrix
open scoped Kronecker

namespace SimpleGraph

/-- The adjacency matrix `J - I` of the complete graph on `n` vertices is `(n - 1) P - (I - P)`,
for the averaging matrix `P = J / n`. -/
theorem adjMatrix_top_eq_averaging {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    (⊤ : SimpleGraph ι).adjMatrix K =
      ((Fintype.card ι : K) - 1) • averaging K ι + (-1 : K) • (1 - averaging K ι) := by
  have hn : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i j
  by_cases h : i = j <;> simp [h, sub_mul, hn]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The spectrum of the complete graph.** On a nonempty vertex type with `n` elements, `Kₙ`
has adjacency spectrum `n - 1` together with `-1` of multiplicity `n - 1`. -/
theorem adjSpectrum_top [Nonempty V] :
    (⊤ : SimpleGraph V).adjSpectrum =
      ((Fintype.card V : ℝ) - 1) ::ₘ Multiset.replicate (Fintype.card V - 1) (-1) := by
  have hE := CompleteOrthogonalIdempotents.of_isIdempotentElem (isIdempotentElem_averaging ℝ V)
  rw [adjSpectrum_eq_sum_replicate_rank (θ := ![(Fintype.card V : ℝ) - 1, -1]) hE ?_,
    Fin.sum_univ_two]
  · simp [rank_averaging, rank_one_sub_averaging, Multiset.singleton_add]
  · simpa [Fin.sum_univ_two] using adjMatrix_top_eq_averaging (K := ℝ) (ι := V)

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
  have hPr := isIdempotentElem_averaging ℝ (Fin r)
  have hPt := isIdempotentElem_averaging ℝ (Fin t)
  have hE := (CompleteOrthogonalIdempotents.of_isIdempotentElem hPr).kronecker
    (CompleteOrthogonalIdempotents.of_isIdempotentElem hPt)
  have hA : (completeEquipartiteGraph r t).adjMatrix ℝ =
      ∑ p : Fin 2 × Fin 2, (![(r : ℝ) - 1, -1] p.1 * ![(t : ℝ), 0] p.2) •
        (![averaging ℝ (Fin r), 1 - averaging ℝ (Fin r)] p.1 ⊗ₖ
          ![averaging ℝ (Fin t), 1 - averaging ℝ (Fin t)] p.2) := by
    rw [adjMatrix_completeEquipartiteGraph, adjMatrix_top_eq_averaging, of_one_eq_smul_averaging,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin,
      add_kronecker, smul_kronecker, kronecker_smul, mul_zero, zero_smul, add_zero]
    module
  rw [adjSpectrum_eq_sum_replicate_rank
      (θ := fun p ↦ ![(r : ℝ) - 1, -1] p.1 * ![(t : ℝ), 0] p.2) hE hA, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hPr.rank_kronecker hPt, hPr.rank_kronecker hPt.one_sub, hPr.one_sub.rank_kronecker hPt,
    hPr.one_sub.rank_kronecker hPt.one_sub, rank_averaging, rank_one_sub_averaging,
    Fintype.card_fin]
  -- Split the `r (t - 1)` zero eigenvalues as `(t - 1) + (r - 1)(t - 1)`, one block per factor.
  have hrt : r * (t - 1) = (t - 1) + (r - 1) * (t - 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hr, add_mul, one_mul]
  rw [hrt, Multiset.replicate_add, mul_comm (t : ℝ), ← Multiset.singleton_add]
  simp only [one_mul, mul_one, mul_zero, neg_mul, Multiset.replicate_one]
  ac_rfl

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
  have hPu := (isIdempotentElem_rankOneProjector u).eq
  have hPw := (isIdempotentElem_rankOneProjector w).eq
  have huw' := rankOneProjector_mul_rankOneProjector_eq_zero_of_dotProduct_eq_zero huw
  have hwu' := rankOneProjector_mul_rankOneProjector_eq_zero_of_dotProduct_eq_zero
    (dotProduct_comm u w ▸ huw)
  have hE : CompleteOrthogonalIdempotents
      ![rankOneProjector u, rankOneProjector w, 1 - rankOneProjector u - rankOneProjector w] := by
    refine CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun i j hij ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [mul_sub, sub_mul]
    · simp [Fin.sum_univ_three]
  have hrank :
      (1 - rankOneProjector u - rankOneProjector w).rank = Fintype.card V + Fintype.card W - 2 :=
    Matrix.IsIdempotentElem.rank_eq_of_trace_eq (by simpa using hE.idem 2) <| by
      rw [trace_sub, trace_sub, trace_one, trace_rankOneProjector hu0, trace_rankOneProjector hw0,
        Fintype.card_sum, Nat.cast_sub (by grind [Fintype.card_pos]), Nat.cast_two]
      ring
  rw [adjSpectrum_eq_sum_replicate_rank
    (θ := ![√(Fintype.card V * Fintype.card W : ℝ), -√(Fintype.card V * Fintype.card W : ℝ), 0])
    hE ?_, Fin.sum_univ_three]
  · simp [rank_rankOneProjector hu0, rank_rankOneProjector hw0, hrank, Multiset.singleton_add]
  · rw [Real.sqrt_mul ha.le]
    -- The diagonal blocks vanish; each off-diagonal entry is `√a √b (√a √b) / (a b) = 1`.
    ext (x | y) (x' | y') <;> simp [rankOneProjector_apply, huu, hww, u, w, Fin.sum_univ_three] <;>
      field_simp <;> nlinarith [hsa, hsb]

end SimpleGraph
