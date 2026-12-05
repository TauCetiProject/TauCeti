/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Distinct eigenvalues and the diameter

A connected graph of diameter `d` has at least `d + 1` distinct eigenvalues of its adjacency
matrix `A`, of its Laplacian `L` and of its signless Laplacian `Q`. The three matrices are real
symmetric with off-diagonal entries `a = 1`, `-1`, `1` on the edges and `0` elsewhere. For such a
matrix `M` and vertices `x`, `y` at distance `h`, the entry of `Mʰ` at `(x, y)` is `aʰ` times the
number of shortest walks, which is not `0`, while the entries of the lower powers vanish; hence
`1, M, …, M^d` are linearly independent. A real symmetric matrix is annihilated by `∏ (X - t)`
over its distinct eigenvalues `t`, so there are more than `d` of them.

A real symmetric matrix with one distinct eigenvalue is scalar, so `L` or `Q` has exactly one
distinct eigenvalue if and only if the graph has no edges, on a nonempty vertex type. A connected
graph with two distinct eigenvalues of `A`, `L` or `Q` has diameter `1` and is complete.

## Main results

* `SimpleGraph.diam_lt_natDegree_of_aeval_eq_zero`: a monic polynomial annihilating a matrix
  with the off-diagonal pattern of `G` has degree greater than `diam G`.
* `SimpleGraph.diam_add_one_le_card_roots_toFinset_charpoly`: such a real matrix has at
  least `diam G + 1` distinct eigenvalues; `SimpleGraph.diam_add_one_le_card_adjSpectrum_toFinset`
  and its analogues for `L` and `Q`, on a nonempty vertex type.
* `SimpleGraph.diam_add_one_le_card_adjSpectrum`: the diameter bound for connected graphs, for
  `A`, `L` and `Q`.
* `SimpleGraph.card_lapSpectrum_toFinset_eq_one_iff`: one distinct eigenvalue of `L` or of `Q`.
* `SimpleGraph.Connected.eq_top_of_card_adjSpectrum_toFinset_eq_two`: two distinct eigenvalues.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Propositions 1.3.2 and 1.3.3, p. 5, and the introduction to Chapter 15, p. 221.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer Universitext (2014), Corollary 2.7,
  p. 10.

The proofs are adapted from B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
file `ASGT/GraphSpectra/Index.lean` (`diam_add_one_le_card_adjSpectrum`,
`card_adjSpectrum_toFinset_eq_one_iff`, `Connected.eq_top_of_card_adjSpectrum_toFinset_eq_two`
and their helpers), with the connectivity hypotheses of the helpers removed.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- There is no walk of length `k` from `x` to `y` when `k < dist x y`, so the entry of `Aᵏ` at
`(x, y)` vanishes. -/
theorem adjMatrix_pow_apply_eq_zero_of_lt_dist {α : Type*} [Semiring α] {x y : V} {k : ℕ}
    (hk : k < G.dist x y) : (G.adjMatrix α ^ k) x y = 0 := by
  rw [G.adjMatrix_pow_apply_eq_card_walk, G.card_set_walk_length_eq]
  have he : G.finsetWalkLength k x y = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have hl := G.mem_finsetWalkLength_iff.mp hw
    have hd := G.dist_le w
    omega
  simp [he]

/-- Let `M` be a matrix whose off-diagonal entries are `a` on the edges of `G` and `0` elsewhere.
For `k ≤ dist x y`, the entry of `Mᵏ` at `(x, y)` is `aᵏ` times the number of walks of length `k`
from `x` to `y`, the entry of `Aᵏ`: no walk that shorter can pause at a vertex, so the diagonal
entries of `M` do not contribute. -/
theorem pow_apply_eq_pow_mul_adjMatrix_pow_apply_of_le_dist {R : Type*} [CommSemiring R]
    {M : Matrix V V R} {a : R} (hoff : ∀ x y, x ≠ y → M x y = if G.Adj x y then a else 0)
    (k : ℕ) {x y : V} (hk : k ≤ G.dist x y) :
    (M ^ k) x y = a ^ k * (G.adjMatrix R ^ k) x y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' (G.adjMatrix R), Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hxz : x = z
    · subst z
      rw [ih (by omega), G.adjMatrix_pow_apply_eq_zero_of_lt_dist (by omega : k < G.dist x y)]
      simp
    · by_cases he : G.Adj x z
      · obtain ⟨p, hp⟩ := (he.reachable.symm.trans
          (Reachable.of_dist_ne_zero (by omega : G.dist x y ≠ 0))).exists_walk_length_eq_dist
        have hdist := G.dist_le (Walk.cons he p)
        rw [Walk.length_cons, hp] at hdist
        rw [hoff x z hxz, ite_eq_left he, ih (by omega), adjMatrix_apply, ite_eq_left he, one_mul,
          pow_succ]
        ring
      · simp [hoff x z hxz, he, adjMatrix_apply]

/-- Let `M` be a matrix over a domain of characteristic zero whose off-diagonal entries are
`a ≠ 0` on the edges of `G` and `0` elsewhere, on a nonempty vertex type. Every monic polynomial
that annihilates `M` has degree greater than the diameter of `G`: the matrices
`1, M, …, M^d` are linearly independent, `d = diam G`. -/
theorem diam_lt_natDegree_of_aeval_eq_zero [Nonempty V] {R : Type*} [CommSemiring R] [IsDomain R]
    [CharZero R] {M : Matrix V V R} {a : R} (ha : a ≠ 0)
    (hoff : ∀ x y, x ≠ y → M x y = if G.Adj x y then a else 0) {p : R[X]} (hp : p.Monic)
    (hM : aeval M p = 0) : G.diam < p.natDegree := by
  by_contra! h
  rcases eq_or_ne G.diam 0 with h0 | h0
  · rw [hp.natDegree_eq_zero.mp (by omega), map_one] at hM
    exact one_ne_zero hM
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  set q := X ^ (G.diam - p.natDegree) * p with hq_def
  have hq : q.Monic := (monic_X_pow _).mul hp
  have hqdeg : q.natDegree = G.diam := by
    rw [hq_def, natDegree_X_pow_mul _ hp.ne_zero]
    omega
  have hq0 : aeval M q = 0 := by rw [hq_def, map_mul, hM, mul_zero]
  have hentry : (aeval M q) x y = (M ^ G.diam) x y := by
    rw [aeval_eq_sum_range M, hqdeg, Finset.sum_range_succ]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      hqdeg ▸ hq.coeff_natDegree, one_smul]
    rw [Finset.sum_eq_zero fun i hi => ?_, zero_add]
    have hi : i < G.dist x y := hxy ▸ Finset.mem_range.mp hi
    rw [G.pow_apply_eq_pow_mul_adjMatrix_pow_apply_of_le_dist hoff i hi.le,
      G.adjMatrix_pow_apply_eq_zero_of_lt_dist hi, mul_zero, smul_zero]
  have hne : (M ^ G.diam) x y ≠ 0 := by
    rw [G.pow_apply_eq_pow_mul_adjMatrix_pow_apply_of_le_dist hoff _ hxy.ge,
      G.adjMatrix_pow_apply_eq_card_walk, G.card_set_walk_length_eq]
    obtain ⟨w, hw⟩ := G.exists_walk_of_dist_ne_zero (by omega : G.dist x y ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ ha) (Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr ⟨w, G.mem_finsetWalkLength_iff.mpr (hw.trans hxy)⟩).ne')
  exact hne (hentry ▸ hq0 ▸ rfl)

end SimpleGraph

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real symmetric matrix is annihilated by `∏ (X - t)` over its distinct eigenvalues `t`, the
distinct roots of its characteristic polynomial. -/
theorem aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero {M : Matrix n n ℝ}
    (hM : M.IsHermitian) : aeval M (∏ t ∈ M.charpoly.roots.toFinset, (X - C t)) = 0 := by
  set P := ∏ t ∈ M.charpoly.roots.toFinset, (X - C t) with hP
  have hz : aeval hM.eigenvalues P = 0 := by
    funext i
    rw [aeval_pi_apply₂, coe_aeval_eq_eval, hP, eval_prod]
    refine Finset.prod_eq_zero (i := hM.eigenvalues i) (Multiset.mem_toFinset.mpr ?_) (by simp)
    exact (mem_roots (charpoly_monic M).ne_zero).2
      (mem_spectrum_iff_isRoot_charpoly.1 (hM.eigenvalues_mem_spectrum_real i))
  have hM' : M = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary
      (diagonalAlgHom ℝ hM.eigenvalues) := by
    simpa only [diagonalAlgHom_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hM.spectral_theorem
  clear_value P
  rw [hM', aeval_algHom_apply, aeval_algHom_apply, hz, map_zero, map_zero]

end Matrix.IsHermitian

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A real matrix whose off-diagonal entries are `a ≠ 0` on the edges of `G` and `0` elsewhere,
on a nonempty vertex type, has at least `diam G + 1` distinct eigenvalues; such a matrix is
symmetric, whatever its diagonal. -/
theorem diam_add_one_le_card_roots_toFinset_charpoly [Nonempty V] {M : Matrix V V ℝ} {a : ℝ}
    (ha : a ≠ 0) (hoff : ∀ x y, x ≠ y → M x y = if G.Adj x y then a else 0) :
    G.diam + 1 ≤ M.charpoly.roots.toFinset.card := by
  -- the off-diagonal pattern is symmetric, so `M` is symmetric
  have hM : M.IsHermitian := by
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simp [hoff x y hxy, hoff y x hxy.symm, G.adj_comm]
  have h := G.diam_lt_natDegree_of_aeval_eq_zero ha hoff
    (monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t)
    hM.aeval_prod_X_sub_C_roots_toFinset_charpoly_eq_zero
  rw [natDegree_prod_of_monic _ _ fun t _ => monic_X_sub_C t] at h
  simpa only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.lt_iff_add_one_le]
    using h


/-- On a nonempty vertex type, the adjacency matrix has at least `diam G + 1` distinct
eigenvalues. For a disconnected graph `diam G = 0`. -/
theorem diam_add_one_le_card_adjSpectrum_toFinset [Nonempty V] :
    G.diam + 1 ≤ G.adjSpectrum.toFinset.card := by
  rw [adjSpectrum_eq_roots_charpoly]
  exact G.diam_add_one_le_card_roots_toFinset_charpoly one_ne_zero
    fun x y _ => adjMatrix_apply G x y

/-- On a nonempty vertex type, the Laplacian has at least `diam G + 1` distinct eigenvalues. -/
theorem diam_add_one_le_card_lapSpectrum_toFinset [Nonempty V] :
    G.diam + 1 ≤ G.lapSpectrum.toFinset.card := by
  rw [lapSpectrum_eq_roots_charpoly]
  exact G.diam_add_one_le_card_roots_toFinset_charpoly (neg_ne_zero.mpr one_ne_zero)
    fun x y hxy => by by_cases h : G.Adj x y <;> simp [lapMatrix, degMatrix, hxy, h]

/-- On a nonempty vertex type, the signless Laplacian has at least `diam G + 1` distinct
eigenvalues. -/
theorem diam_add_one_le_card_signlessLapSpectrum_toFinset [Nonempty V] :
    G.diam + 1 ≤ G.signlessLapSpectrum.toFinset.card := by
  rw [signlessLapSpectrum_eq_roots_charpoly]
  exact G.diam_add_one_le_card_roots_toFinset_charpoly one_ne_zero
    fun x y hxy => by rw [G.signlessLapMatrix_apply_of_ne hxy, adjMatrix_apply]

/-- **Diameter bound** (Brouwer–Haemers, Proposition 1.3.3): a connected graph of diameter `d`
has at least `d + 1` distinct eigenvalues of `A`, of `L` and of `Q`. -/
theorem diam_add_one_le_card_adjSpectrum (hG : G.Connected) :
    G.diam + 1 ≤ G.adjSpectrum.toFinset.card ∧ G.diam + 1 ≤ G.lapSpectrum.toFinset.card ∧
      G.diam + 1 ≤ G.signlessLapSpectrum.toFinset.card :=
  have := hG.nonempty
  ⟨G.diam_add_one_le_card_adjSpectrum_toFinset, G.diam_add_one_le_card_lapSpectrum_toFinset,
    G.diam_add_one_le_card_signlessLapSpectrum_toFinset⟩

omit [DecidableRel G.Adj] in
/-- A real symmetric matrix with a single distinct eigenvalue is scalar, so a graph `G` whose
edges all carry nonzero entries of such a matrix has no edges. -/
theorem eq_bot_of_card_roots_toFinset_charpoly_eq_one {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hoff : ∀ x y, G.Adj x y → M x y ≠ 0) (hcard : M.charpoly.roots.toFinset.card = 1) :
    G = ⊥ := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hscal : M = c • (1 : Matrix V V ℝ) := hM.eq_smul_one_of_eigenvalues_eq fun i => by
    have hi : hM.eigenvalues i ∈ M.charpoly.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots (charpoly_monic M).ne_zero).2
        (mem_spectrum_iff_isRoot_charpoly.1 (hM.eigenvalues_mem_spectrum_real i)))
    rwa [hc, Finset.mem_singleton] at hi
  refine eq_bot_iff_forall_not_adj.mpr fun x y hxy => hoff x y hxy ?_
  rw [hscal, Matrix.smul_apply, Matrix.one_apply_ne hxy.ne, smul_zero]

/-- **One distinct eigenvalue** (Brouwer–Haemers, Proposition 1.3.2): on a nonempty vertex type,
the Laplacian, respectively the signless Laplacian, has exactly one distinct eigenvalue if and
only if `G` has no edges. -/
theorem card_lapSpectrum_toFinset_eq_one_iff [Nonempty V] :
    (G.lapSpectrum.toFinset.card = 1 ↔ G = ⊥) ∧
      (G.signlessLapSpectrum.toFinset.card = 1 ↔ G = ⊥) := by
  have h0 (M : Matrix V V ℝ) (hM : M = 0) : M.charpoly.roots.toFinset.card = 1 := by
    rw [hM, charpoly_zero, roots_X_pow, Multiset.nsmul_singleton, Multiset.toFinset_replicate,
      ite_eq_right Fintype.card_ne_zero, Finset.card_singleton]
  rw [lapSpectrum_eq_roots_charpoly, signlessLapSpectrum_eq_roots_charpoly]
  refine ⟨⟨G.eq_bot_of_card_roots_toFinset_charpoly_eq_one (G.isHermitian_lapMatrix ℝ)
      fun x y h => by simp [lapMatrix, degMatrix, h.ne, h], fun h => h0 _ ?_⟩,
    ⟨G.eq_bot_of_card_roots_toFinset_charpoly_eq_one (G.isHermitian_signlessLapMatrix ℝ)
      fun x y h => by simp [G.signlessLapMatrix_apply_of_ne h.ne, h], fun h => h0 _ ?_⟩⟩
  all_goals
    subst h
    ext x y
    simp [lapMatrix, signlessLapMatrix_def, degMatrix, adjMatrix_apply]

/-- **Two distinct eigenvalues** (Brouwer–Haemers, introduction to Chapter 15): a connected graph
with exactly two distinct eigenvalues of `A`, of `L` or of `Q` is complete, since its diameter is
at most `1`. -/
theorem Connected.eq_top_of_card_adjSpectrum_toFinset_eq_two (hG : G.Connected) :
    (G.adjSpectrum.toFinset.card = 2 → G = ⊤) ∧ (G.lapSpectrum.toFinset.card = 2 → G = ⊤) ∧
      (G.signlessLapSpectrum.toFinset.card = 2 → G = ⊤) := by
  have : Nonempty V := hG.nonempty
  have htop (hd : G.diam ≤ 1) : G = ⊤ := by
    refine G.eq_top_iff_forall_ne_adj.mpr fun x y hxy => ?_
    have hpos := hG.pos_dist_of_ne hxy
    have hle : G.dist x y ≤ G.diam := G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hG)
    exact G.dist_eq_one_iff_adj.mp (by omega)
  obtain ⟨hA, hL, hQ⟩ := G.diam_add_one_le_card_adjSpectrum hG
  exact ⟨fun h => htop (by omega), fun h => htop (by omega), fun h => htop (by omega)⟩

end SimpleGraph
