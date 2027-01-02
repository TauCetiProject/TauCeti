/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.Star
public import TauCeti.LinearAlgebra.Matrix.Averaging

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.CompleteMultipartite
import TauCeti.LinearAlgebra.Matrix.Kronecker.Idempotents
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Spectra of complete bipartite and complete equipartite graphs

The adjacency spectrum of the complete bipartite graph `K_{a,b}`, for `a, b ≥ 1`, is
`√(ab)`, `-√(ab)` and `0` with multiplicity `a + b - 2`; that of the complete equipartite graph
`K_{r × t}` (`r` parts of size `t`, Mathlib's `completeEquipartiteGraph r t`), for `r, t ≥ 1`, is
`t(r - 1)`, `0` with multiplicity `r(t - 1)` and `-t` with multiplicity `r - 1`.

Both are read off from a decomposition `A = ∑ θᵢ Eᵢ` of the adjacency matrix along a complete family
of orthogonal idempotents (`SimpleGraph.adjSpectrum_eq_sum_replicate_rank`): the multiplicity of
`θᵢ` is the rank of `Eᵢ`, which for an idempotent is its trace. For `K_{a,b}` with parts `X` and
`Y`, the `Eᵢ` are the orthogonal projections onto the eigenvectors `√b 𝟙_X ± √a 𝟙_Y`, with
eigenvalues `±√(ab)`, and onto their orthogonal complement, which `A` maps to `0`. For `K_{r × t}`
on `Fin r × Fin t`, the adjacency matrix is the Kronecker product `A(K_r) ⊗ₖ J_t`
(`TauCeti.adjMatrix_completeEquipartiteGraph`). With the averaging matrix `P = J / n`
(`TauCeti.Matrix.averaging`), `A(K_r) = (r - 1) P_r - (1 - P_r)` and `J_t = t P_t`, so the Kronecker
products of the idempotents `P, 1 - P` of the two factors
(`CompleteOrthogonalIdempotents.kronecker`) decompose `A` with the eigenvalues `t(r - 1)`, `0`, `-t`
and `0`; the rank of each product is the product of the ranks
(`Matrix.IsIdempotentElem.rank_kronecker`).

## Main results

* `SimpleGraph.adjMatrix_top_eq_averaging`: the decomposition `A(Kₙ) = (n - 1) P - (1 - P)` along
  the averaging matrix `P = J / n`.
* `SimpleGraph.adjSpectrum_completeBipartiteGraph`: the spectrum of `K_{a,b}`.
* `SimpleGraph.largestEigenvalue_completeBipartiteGraph`: the largest adjacency eigenvalue of
  `K_{a,b}` is `√(ab)`.
* `SimpleGraph.adjSpectrum_starGraph`: the spectrum of the star `K_{1,n-1}` on `n ≥ 2` vertices,
  and `SimpleGraph.adjEigenvalues_starGraph`: its sorted adjacency eigenvalues.
* `SimpleGraph.isRamanujan_completeBipartiteGraph`: `K_{q+1,q+1}` is Ramanujan for `q`.
* `SimpleGraph.adjSpectrum_completeEquipartiteGraph`: the spectrum of `K_{r × t}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.2,
  p. 8.
-/

public section

open Finset Matrix TauCeti TauCeti.Matrix
open scoped Kronecker

namespace SimpleGraph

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
  exact rankOneProjector_mul_rankOneProjector_eq_zero_of_dotProduct_eq_zero
    (by simp [bipartiteVec_dotProduct, hij])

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
    rank_rankOneProjector (by simp only [bipartiteVec_dotProduct, ↓reduceIte]; positivity)
  have hr₀ : (1 - (E true + E false)).rank = Fintype.card V + Fintype.card W - 2 := by
    have h : IsIdempotentElem (1 - (E true + E false)) := by simpa using hF.idem none
    have h2 : 2 ≤ Fintype.card V + Fintype.card W := by
      linarith [Fintype.card_pos (α := V), Fintype.card_pos (α := W)]
    apply h.rank_eq_of_trace_eq
    rw [trace_sub, trace_add, htr, htr, trace_one]
    push_cast [Fintype.card_sum, Nat.cast_sub h2]
    ring
  rw [adjSpectrum_eq_sum_replicate_rank hF hA, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_bool, hr, hr₀,
    ite_true, Bool.false_eq_true, ite_false, Multiset.replicate_one]
  rw [add_comm, Multiset.singleton_add, Multiset.cons_add, Multiset.singleton_add]

/-- The largest adjacency eigenvalue of the complete bipartite graph `K_{a,b}` (for `a, b ≥ 1`)
is `√(ab)`. -/
@[simp]
theorem largestEigenvalue_completeBipartiteGraph [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).largestEigenvalue =
      √((Fintype.card V : ℝ) * Fintype.card W) := by
  have hspec := adjSpectrum_completeBipartiteGraph (V := V) (W := W)
  have hs0 : 0 ≤ √((Fintype.card V : ℝ) * Fintype.card W) := Real.sqrt_nonneg _
  have hmem := (completeBipartiteGraph V W).largestEigenvalue_mem_adjSpectrum
  have hle := (completeBipartiteGraph V W).le_largestEigenvalue_of_mem_adjSpectrum
    (hspec ▸ Multiset.mem_cons_self _ _)
  rw [hspec] at hmem
  simp only [Multiset.mem_cons, Multiset.mem_replicate] at hmem
  rcases hmem with h | h | ⟨-, h⟩ <;> linarith

/-- **The star.** On `n ≥ 2` vertices, the adjacency spectrum of the star `K_{1,n-1}` centred
at `c` is `√(n - 1)`, `-√(n - 1)` and `0` with multiplicity `n - 2`. -/
theorem adjSpectrum_starGraph [Nontrivial V] (c : V) :
    (starGraph c).adjSpectrum =
      √((Fintype.card V : ℝ) - 1) ::ₘ -√((Fintype.card V : ℝ) - 1) ::ₘ
        Multiset.replicate (Fintype.card V - 2) 0 := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  -- Transport the spectrum of `completeBipartiteGraph Unit (Fin (n - 1))` along an isomorphism.
  obtain ⟨e⟩ := (nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph
    (W := Fin (Fintype.card V - 1)) (by rw [Fintype.card_fin]; omega)).2 ⟨c, rfl⟩
  rw [e.adjSpectrum_eq, adjSpectrum_completeBipartiteGraph, Fintype.card_unit, Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one, one_mul,
    show 1 + (Fintype.card V - 1) - 2 = Fintype.card V - 2 by omega]

/-- On `n ≥ 2` vertices, the sorted adjacency eigenvalues of the star `K_{1,n-1}` centred at `c`
are `√(n - 1)`, then `0` repeated `n - 2` times, then `-√(n - 1)`. -/
theorem ofFn_adjEigenvalues_starGraph [Nontrivial V] (c : V) :
    List.ofFn (starGraph c).adjEigenvalues =
      √((Fintype.card V : ℝ) - 1) ::
        (List.replicate (Fintype.card V - 2) 0 ++ [-√((Fintype.card V : ℝ) - 1)]) := by
  have h := Real.sqrt_nonneg ((Fintype.card V : ℝ) - 1)
  -- Both lists are nonincreasing and have the same entries, so they are equal.
  refine List.Perm.eq_of_sortedGE (starGraph c).adjEigenvalues_antitone.sortedGE_ofFn
    ?_ (Multiset.coe_eq_coe.1 ?_)
  · simp [List.sortedGE_iff_pairwise, List.pairwise_append, List.pairwise_replicate,
      List.mem_replicate, h, or_imp, forall_and]
  · rw [← Fin.univ_val_map, ← adjSpectrum_def, adjSpectrum_starGraph, ← Multiset.coe_replicate,
      Multiset.cons_coe, Multiset.cons_coe, Multiset.coe_eq_coe]
    exact .cons _ (List.perm_append_singleton _ _).symm

/-- On `n ≥ 2` vertices, the sorted adjacency eigenvalues of the star `K_{1,n-1}` centred at `c`,
index by index: `√(n - 1)` at index `0`, `-√(n - 1)` at index `n - 1` and `0` in between. -/
theorem adjEigenvalues_starGraph [Nontrivial V] (c : V) (i : Fin (Fintype.card V)) :
    (starGraph c).adjEigenvalues i =
      if (i : ℕ) = 0 then √((Fintype.card V : ℝ) - 1)
      else if (i : ℕ) = Fintype.card V - 1 then -√((Fintype.card V : ℝ) - 1) else 0 := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  obtain ⟨k, hk⟩ := i
  rw [← List.getElem_ofFn (f := (starGraph c).adjEigenvalues) (by simpa using hk)]
  simp only [ofFn_adjEigenvalues_starGraph]
  rcases k with _ | j
  · simp
  · simp only [List.getElem_cons_succ, List.getElem_append, List.length_replicate,
      List.getElem_replicate, List.getElem_singleton, Nat.add_one_ne_zero, ite_false]
    by_cases hj : j < Fintype.card V - 2
    · rw [dite_eq_left hj, ite_eq_right (by omega)]
    · rw [dite_eq_right hj, ite_eq_left (by omega)]

/-- `K_{q+1,q+1}` is a Ramanujan graph for the parameter `q`: its adjacency eigenvalues are
`±(q + 1)` and `0`. -/
theorem isRamanujan_completeBipartiteGraph {q : ℕ} (hV : Fintype.card V = q + 1)
    (hW : Fintype.card W = q + 1) : (completeBipartiteGraph V W).IsRamanujan q := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  have habs : |(q : ℝ) + 1| = q + 1 := abs_of_nonneg (by positivity)
  rw [isRamanujan_iff_adjSpectrum, adjSpectrum_completeBipartiteGraph, hV, hW,
    Real.sqrt_mul_self (by positivity)]
  intro θ hθ hne
  simp only [Multiset.mem_cons, Multiset.mem_replicate, Nat.cast_add, Nat.cast_one] at hθ
  rcases hθ with rfl | rfl | ⟨-, rfl⟩
  · exact absurd habs hne
  · exact absurd (by rw [abs_neg, habs]) hne
  · simp

/-- The adjacency matrix `J - I` of the complete graph on `n` vertices is `(n - 1) P - (I - P)`,
for the averaging matrix `P = J / n`. -/
theorem adjMatrix_top_eq_averaging {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] :
    (⊤ : SimpleGraph ι).adjMatrix K =
      ((Fintype.card ι : K) - 1) • averaging K ι + (-1 : K) • (1 - averaging K ι) := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  have hn : (Fintype.card ι : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i j
  by_cases h : i = j <;> simp [h, sub_mul, hn]

/-- **The complete equipartite graph.** For `r, t ≥ 1`, the adjacency spectrum of `K_{r × t}`
(`r` parts of size `t`) is `t(r - 1)`, `0` with multiplicity `r(t - 1)` and `-t` with
multiplicity `r - 1`. -/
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
    rw [adjMatrix_completeEquipartiteGraph ℝ, adjMatrix_top_eq_averaging, of_one_eq_smul_averaging,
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

end SimpleGraph
