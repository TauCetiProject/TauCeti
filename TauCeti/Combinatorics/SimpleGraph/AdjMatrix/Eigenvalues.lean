/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.ScalarSquare
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# The adjacency spectrum of a finite simple graph

`SimpleGraph.adjEigenvalues` lists the eigenvalues of the real adjacency matrix in nonincreasing
order, with multiplicity. On a nonempty vertex type, `SimpleGraph.largestEigenvalue` and
`SimpleGraph.smallestEigenvalue` are the endpoints of this list. The nontrivial part of the
spectrum is everything after the first entry: `SimpleGraph.secondAdjEigenvalue` is its largest
entry `θ₂`, and `SimpleGraph.nontrivialSpectralRadius` its largest absolute value, which is
`max |θ₂| |θₙ|` (`SimpleGraph.nontrivialSpectralRadius_eq_max`). For a `k`-regular graph, `k - θ₂`
is the spectral gap.

Each eigenvalue is integral over `ℤ` (`SimpleGraph.isIntegral_adjEigenvalues`), and the product
of their absolute values is the absolute value of the determinant of the adjacency matrix
(`SimpleGraph.abs_det_adjMatrix`).
The eigenvalues sum to zero, their squares sum to twice the number of edges, and their cubes sum to
six times the number of triangles (`SimpleGraph.sum_adjEigenvalues_pow_three`). Consequently the
spectrum vanishes exactly for the edgeless graph, and any edge forces both a positive and a negative
eigenvalue. The extreme eigenvalues bound the adjacency quadratic form, with equality
characterizing membership in the corresponding eigenspace. The Rayleigh bound at the all-ones
vector bounds the average degree, and hence the minimum degree, by
`SimpleGraph.largestEigenvalue`, with equality in the first bound exactly for regular graphs, so
that bound is strict for a graph that is not regular
(`SimpleGraph.two_mul_card_edgeFinset_lt_card_mul_largestEigenvalue`). The complete graph on `n`
vertices has the sorted spectrum `n - 1, -1, …, -1` (`SimpleGraph.largestEigenvalue_top`,
`SimpleGraph.adjEigenvalues_top_of_ne_zero`), so for `n ≥ 2` its nontrivial spectral radius is `1`
(`SimpleGraph.nontrivialSpectralRadius_top`), and by monotonicity every graph on `n` vertices has
largest eigenvalue at most `n - 1` (`SimpleGraph.largestEigenvalue_le_card_sub_one`). A cycle on
at least three vertices has largest eigenvalue `2` (`SimpleGraph.largestEigenvalue_cycleGraph`).
The maximum degree bounds the spectral norm of the adjacency matrix
(`SimpleGraph.l2_opNorm_adjMatrix_le_maxDegree`) and hence the absolute value of each eigenvalue
(`SimpleGraph.abs_adjEigenvalues_le_maxDegree`). The two Rayleigh bounds together give
`‖A x‖² ≤ θ₁² ‖x‖²` (`SimpleGraph.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le`); at the
all-ones vector this is Hofmeister's bound `θ₁ ≥ √(∑ d(x)² / n)`
(`SimpleGraph.sqrt_sum_sq_degree_le_largestEigenvalue`).
The upper Rayleigh bound applied to the entrywise absolute value of an eigenvector yields
`SimpleGraph.abs_adjEigenvalues_le`, hence `-θ₁ ≤ θₙ`
(`SimpleGraph.neg_largestEigenvalue_le_smallestEigenvalue`), and monotonicity under graph inclusion
(`SimpleGraph.largestEigenvalue_mono`).
For a `d`-regular graph, every eigenvalue after the first entry of the sorted list has an
eigenvector of coordinate sum zero
(`SimpleGraph.IsRegularOfDegree.exists_sum_eq_zero_mulVec_eq_adjEigenvalues_smul`), and
`SimpleGraph.card_adjEigenvalues_eq_degree` counts the occurrences of `d` by matching them with
the zero entries of the Laplacian spectrum. The lower Rayleigh bound improves on the constants:
`λₙ ‖x‖² + (d - λₙ) (∑ v, x v)² / n ≤ xᵀ A x`
(`SimpleGraph.IsRegularOfDegree.le_dotProduct_mulVec_adjMatrix`).
For a real `c`, the matrix `c I - A`
is positive definite exactly when the largest eigenvalue is below `c`, and positive semidefinite
exactly when it is at most `c`; it is positive semidefinite and singular exactly when the largest
eigenvalue equals `c`. Dually, `A - c I` is positive semidefinite exactly when every
eigenvalue is at least `c`. The spectrum of an induced subgraph interlaces the full spectrum
by Cauchy interlacing for principal submatrices; in particular an induced subgraph has largest
eigenvalue at most that of the ambient graph.
`SimpleGraph.IsRamanujan` is the Ramanujan property: `|λ| ≤ 2 √q` unless `|λ| = q + 1`.
The vertices with `|λ_v| ≠ q + 1`, on which it constrains the spectrum, number `n - κ - β`, where
`κ` and `β` count the vertices with `λ_v = q + 1` and `λ_v = -(q + 1)`
(`SimpleGraph.card_abs_eigenvalues_ne`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Propositions 1.3.1, 1.3.2 and 3.2.1, and Proposition 3.1.2 for the use of Rayleigh bounds.
* D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*, LMS
  Student Texts 75, Cambridge University Press, 2010, Theorem 8.1.25, p. 240 (Hofmeister's bound).
* Z. Stanić, *Inequalities for Graph Eigenvalues*, LMS Lecture Note Series 423, Cambridge
  University Press, 2015, (2.4), pp. 31-32 (Hofmeister's bound).
* A. Terras, *A Stroll Through the Garden of Graph Zeta Functions*, draft of 29 December 2009,
  Definition 4 (p. 10): Ramanujan graphs.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The eigenvalues of the real adjacency matrix, listed in nonincreasing order with
multiplicity. -/
noncomputable def adjEigenvalues : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀

/-- The sorted adjacency spectrum is the sorted spectrum of the real adjacency matrix. -/
theorem adjEigenvalues_def :
    G.adjEigenvalues = (G.isHermitian_adjMatrix ℝ).eigenvalues₀ := (rfl)

/-- Every entry in the sorted adjacency eigenvalue list belongs to the real spectrum. -/
theorem adjEigenvalues_mem_spectrum (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  rw [G.adjEigenvalues_def]
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀_mem_spectrum_real i

/-- Each adjacency eigenvalue has a real unit eigenvector. -/
theorem exists_dotProduct_self_eq_one_and_mulVec_eq_adjEigenvalues_smul (i : Fin (Fintype.card V)) :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ G.adjMatrix ℝ *ᵥ x = G.adjEigenvalues i • x := by
  obtain ⟨u, hu⟩ := (G.isHermitian_adjMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  rw [G.adjEigenvalues_def]
  refine ⟨(u i).ofLp, ?_, hu i⟩
  simpa only [dotProduct, pow_two, u.norm_eq_one, one_mul] using
    (EuclideanSpace.real_norm_sq_eq (u i)).symm

/-- The adjacency eigenvalues are listed in nonincreasing order. -/
theorem adjEigenvalues_antitone : Antitone G.adjEigenvalues :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone

/-- The largest adjacency eigenvalue of a simple graph on a nonempty vertex type, at index
`0`. -/
noncomputable def largestEigenvalue [Nonempty V] : ℝ :=
  G.adjEigenvalues ⟨0, Fintype.card_pos⟩

/-- The largest adjacency eigenvalue is the first entry in the sorted list. -/
theorem largestEigenvalue_def [Nonempty V] :
    G.largestEigenvalue = G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := (rfl)

/-- The smallest adjacency eigenvalue of a simple graph on a nonempty vertex type, at index
`Fintype.card V - 1`. -/
noncomputable def smallestEigenvalue [Nonempty V] : ℝ :=
  G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- The smallest adjacency eigenvalue is the last entry in the sorted list. -/
theorem smallestEigenvalue_def [Nonempty V] :
    G.smallestEigenvalue =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := (rfl)

/-- Every adjacency eigenvalue is at most the largest one. -/
theorem adjEigenvalues_le_largestEigenvalue [Nonempty V] (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ G.largestEigenvalue :=
  G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.zero_le i))

/-- Every adjacency eigenvalue is at least the smallest one. -/
theorem smallestEigenvalue_le_adjEigenvalues [Nonempty V] (i : Fin (Fintype.card V)) :
    G.smallestEigenvalue ≤ G.adjEigenvalues i :=
  G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))

/-! ### Spectral moments and signs -/

/-- The sum of the adjacency eigenvalues is zero. -/
@[simp]
theorem sum_adjEigenvalues : ∑ i, G.adjEigenvalues i = 0 := by
  rw [G.adjEigenvalues_def, (G.isHermitian_adjMatrix ℝ).sum_eigenvalues₀_eq_re_trace]
  simp

/-- The sum of squared adjacency eigenvalues is twice the number of edges. -/
theorem sum_adjEigenvalues_sq : ∑ i, G.adjEigenvalues i ^ 2 = 2 * (#G.edgeFinset : ℝ) := by
  have htrace : (G.adjMatrix ℝ ^ 2).trace = 2 * (#G.edgeFinset : ℝ) := by
    simp only [pow_two, Matrix.trace, Matrix.diag_apply, G.adjMatrix_mul_self_apply_self,
      ← Nat.cast_sum]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [G.adjEigenvalues_def, (G.isHermitian_adjMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow]
  simpa using htrace

/-- The sum of the cubed adjacency eigenvalues is six times the number of triangles. -/
theorem sum_adjEigenvalues_pow_three :
    ∑ i, G.adjEigenvalues i ^ 3 = 6 * (#(G.cliqueFinset 3) : ℝ) := by
  rw [G.adjEigenvalues_def, (G.isHermitian_adjMatrix ℝ).sum_eigenvalues₀_pow_eq_re_trace_pow,
    G.trace_adjMatrix_pow_three]
  simp

/-- The absolute value of the determinant of the adjacency matrix is the product of the absolute
values of the adjacency eigenvalues. -/
theorem abs_det_adjMatrix : |(G.adjMatrix ℝ).det| = ∏ i, |G.adjEigenvalues i| := by
  rw [(G.isHermitian_adjMatrix ℝ).det_eq_prod_eigenvalues₀, abs_prod, adjEigenvalues_def]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Every adjacency eigenvalue is integral over `ℤ`: it is a root of the monic integer
characteristic polynomial of the adjacency matrix. -/
theorem isIntegral_adjEigenvalues (i : Fin (Fintype.card V)) :
    IsIntegral ℤ (G.adjEigenvalues i) := by
  refine ⟨(G.adjMatrix ℤ).charpoly, (G.adjMatrix ℤ).charpoly_monic, ?_⟩
  rw [eval₂_eq_eval_map, ← charpoly_map, adjMatrix_map,
    (G.isHermitian_adjMatrix ℝ).charpoly_eq_prod_eigenvalues₀, eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp [adjEigenvalues_def])

/-- All adjacency eigenvalues vanish exactly when the graph has no edges. -/
@[simp]
theorem adjEigenvalues_eq_zero_iff : G.adjEigenvalues = 0 ↔ G = ⊥ := by
  rw [G.adjEigenvalues_def, (G.isHermitian_adjMatrix ℝ).eigenvalues₀_eq_zero_iff]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simpa using hij
  · rintro rfl
    ext i j
    simp

/-- The adjacency spectrum of the edgeless graph is zero. -/
@[simp]
theorem adjEigenvalues_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).adjEigenvalues = 0 :=
  (adjEigenvalues_eq_zero_iff _).mpr rfl

/-- The largest adjacency eigenvalue of an edgeless graph is zero. -/
@[simp]
theorem largestEigenvalue_bot [Nonempty V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).largestEigenvalue = 0 := by
  simp [largestEigenvalue_def]

/-- The smallest adjacency eigenvalue of an edgeless graph is zero. -/
@[simp]
theorem smallestEigenvalue_bot [Nonempty V] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).smallestEigenvalue = 0 := by
  simp [smallestEigenvalue_def]

private theorem exists_adjEigenvalues_ne_zero_of_ne_bot (h : G ≠ ⊥) :
    ∃ i ∈ (univ : Finset (Fin (Fintype.card V))), G.adjEigenvalues i ≠ 0 := by
  simpa [funext_iff] using mt G.adjEigenvalues_eq_zero_iff.mp h

/-- The largest adjacency eigenvalue is positive exactly when the graph has an edge. -/
theorem largestEigenvalue_pos_iff [Nonempty V] : 0 < G.largestEigenvalue ↔ G ≠ ⊥ := by
  constructor
  · rintro h rfl
    simp at h
  · intro h
    obtain ⟨i, -, hi⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ G.sum_adjEigenvalues
      (G.exists_adjEigenvalues_ne_zero_of_ne_bot h)
    exact hi.trans_le (G.adjEigenvalues_le_largestEigenvalue i)

/-- The smallest adjacency eigenvalue is negative exactly when the graph has an edge. -/
theorem smallestEigenvalue_neg_iff [Nonempty V] : G.smallestEigenvalue < 0 ↔ G ≠ ⊥ := by
  constructor
  · rintro h rfl
    simp at h
  · intro h
    obtain ⟨i, -, hi⟩ := exists_neg_of_sum_zero_of_exists_nonzero _ G.sum_adjEigenvalues
      (G.exists_adjEigenvalues_ne_zero_of_ne_bot h)
    exact (G.smallestEigenvalue_le_adjEigenvalues i).trans_lt hi

/-- The largest adjacency eigenvalue is nonnegative. -/
theorem largestEigenvalue_nonneg [Nonempty V] : 0 ≤ G.largestEigenvalue := by
  rcases eq_or_ne G ⊥ with rfl | h
  · simp
  · exact (G.largestEigenvalue_pos_iff.mpr h).le

/-- The smallest adjacency eigenvalue is nonpositive. -/
theorem smallestEigenvalue_nonpos [Nonempty V] : G.smallestEigenvalue ≤ 0 := by
  rcases eq_or_ne G ⊥ with rfl | h
  · simp
  · exact (G.smallestEigenvalue_neg_iff.mpr h).le

/-! ### The nontrivial spectrum -/

/-- The second-largest adjacency eigenvalue `θ₂`, at index `1` of the sorted list (so counted
with multiplicity), and `0` on fewer than two vertices. For a `k`-regular graph, `k - θ₂` is the
spectral gap. -/
noncomputable def secondAdjEigenvalue : ℝ :=
  if h : 2 ≤ Fintype.card V then G.adjEigenvalues ⟨1, h⟩ else 0

/-- On at least two vertices, `θ₂` is the entry of index `1` of the sorted adjacency spectrum. -/
theorem secondAdjEigenvalue_eq (h : 2 ≤ Fintype.card V) :
    G.secondAdjEigenvalue = G.adjEigenvalues ⟨1, h⟩ := by
  simp [secondAdjEigenvalue, h]

/-- On fewer than two vertices, `θ₂` takes the junk value `0`. -/
theorem secondAdjEigenvalue_of_card_lt_two (h : Fintype.card V < 2) :
    G.secondAdjEigenvalue = 0 := by
  rw [secondAdjEigenvalue, dite_eq_right (by omega)]

/-- Every adjacency eigenvalue other than the first entry of the sorted list is at most `θ₂`. -/
theorem adjEigenvalues_le_secondAdjEigenvalue {i : Fin (Fintype.card V)} (hi : (i : ℕ) ≠ 0) :
    G.adjEigenvalues i ≤ G.secondAdjEigenvalue := by
  have h : 2 ≤ Fintype.card V := by have := i.isLt; omega
  rw [G.secondAdjEigenvalue_eq h]
  exact G.adjEigenvalues_antitone (Fin.le_def.2 (by simp only; omega))

/-- `θ₂` is at most the largest adjacency eigenvalue. -/
theorem secondAdjEigenvalue_le_largestEigenvalue [Nonempty V] :
    G.secondAdjEigenvalue ≤ G.largestEigenvalue := by
  by_cases h : 2 ≤ Fintype.card V
  · rw [G.secondAdjEigenvalue_eq h]
    exact G.adjEigenvalues_le_largestEigenvalue _
  · rw [G.secondAdjEigenvalue_of_card_lt_two (by omega)]
    exact G.largestEigenvalue_nonneg

/-- `θ₂` is at least the smallest adjacency eigenvalue. -/
theorem smallestEigenvalue_le_secondAdjEigenvalue [Nonempty V] :
    G.smallestEigenvalue ≤ G.secondAdjEigenvalue := by
  by_cases h : 2 ≤ Fintype.card V
  · rw [G.secondAdjEigenvalue_eq h]
    exact G.smallestEigenvalue_le_adjEigenvalues _
  · rw [G.secondAdjEigenvalue_of_card_lt_two (by omega)]
    exact G.smallestEigenvalue_nonpos

/-- The edgeless graph has `θ₂ = 0`. -/
@[simp]
theorem secondAdjEigenvalue_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).secondAdjEigenvalue = 0 := by
  simp [secondAdjEigenvalue]

/-- The nontrivial spectral radius `max_{i ≥ 2} |θᵢ|`: the largest absolute value of an
adjacency eigenvalue other than the first entry `θ₁` of the sorted list, and `0` on at most one
vertex. -/
noncomputable def nontrivialSpectralRadius : ℝ :=
  ⨆ i : {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0}, |G.adjEigenvalues i|

/-- The nontrivial spectral radius is the supremum of `|θᵢ|` over the indices `i ≠ 0` of the
sorted adjacency spectrum. -/
theorem nontrivialSpectralRadius_def :
    G.nontrivialSpectralRadius =
      ⨆ i : {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0}, |G.adjEigenvalues i| := (rfl)

/-- Every adjacency eigenvalue other than the first entry of the sorted list is bounded in
absolute value by the nontrivial spectral radius. -/
theorem abs_adjEigenvalues_le_nontrivialSpectralRadius {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) ≠ 0) : |G.adjEigenvalues i| ≤ G.nontrivialSpectralRadius := by
  rw [nontrivialSpectralRadius_def]
  exact le_ciSup (f := fun j : {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0} ↦ |G.adjEigenvalues j|)
    (Finite.bddAbove_range _) ⟨i, hi⟩

/-- The nontrivial spectral radius is nonnegative. -/
theorem nontrivialSpectralRadius_nonneg : 0 ≤ G.nontrivialSpectralRadius :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- A nonnegative real bounds the nontrivial spectral radius exactly when it bounds the absolute
value of every adjacency eigenvalue other than the first entry of the sorted list. -/
theorem nontrivialSpectralRadius_le_iff {c : ℝ} (hc : 0 ≤ c) :
    G.nontrivialSpectralRadius ≤ c ↔
      ∀ i : Fin (Fintype.card V), (i : ℕ) ≠ 0 → |G.adjEigenvalues i| ≤ c :=
  ⟨fun h _ hi ↦ (G.abs_adjEigenvalues_le_nontrivialSpectralRadius hi).trans h,
    fun h ↦ Real.iSup_le (fun i ↦ h i i.property) hc⟩

/-- On at most one vertex, the nontrivial spectral radius takes the junk value `0`. -/
theorem nontrivialSpectralRadius_of_card_le_one (h : Fintype.card V ≤ 1) :
    G.nontrivialSpectralRadius = 0 :=
  have : IsEmpty {i : Fin (Fintype.card V) // (i : ℕ) ≠ 0} :=
    ⟨fun i ↦ i.property (by have := i.val.isLt; omega)⟩
  Real.iSup_of_isEmpty _

/-- The edgeless graph has nontrivial spectral radius `0`. -/
@[simp]
theorem nontrivialSpectralRadius_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).nontrivialSpectralRadius = 0 :=
  le_antisymm (((⊥ : SimpleGraph V).nontrivialSpectralRadius_le_iff le_rfl).2 fun _ _ ↦ by simp)
    (nontrivialSpectralRadius_nonneg _)

/-- `|θ₂|` is at most the nontrivial spectral radius. -/
theorem abs_secondAdjEigenvalue_le_nontrivialSpectralRadius :
    |G.secondAdjEigenvalue| ≤ G.nontrivialSpectralRadius := by
  by_cases h : 2 ≤ Fintype.card V
  · rw [G.secondAdjEigenvalue_eq h]
    exact G.abs_adjEigenvalues_le_nontrivialSpectralRadius one_ne_zero
  · rw [G.secondAdjEigenvalue_of_card_lt_two (by omega), abs_zero]
    exact G.nontrivialSpectralRadius_nonneg

/-- The nontrivial spectral radius is the larger of `|θ₂|` and `|θₙ|`, the absolute values of the
second-largest and the smallest adjacency eigenvalue. -/
theorem nontrivialSpectralRadius_eq_max [Nonempty V] :
    G.nontrivialSpectralRadius = max |G.secondAdjEigenvalue| |G.smallestEigenvalue| := by
  by_cases h : 2 ≤ Fintype.card V
  · refine le_antisymm ((G.nontrivialSpectralRadius_le_iff (by positivity)).2 fun i hi ↦ ?_)
      (max_le G.abs_secondAdjEigenvalue_le_nontrivialSpectralRadius ?_)
    · rw [max_comm]
      exact abs_le_max_abs_abs (G.smallestEigenvalue_le_adjEigenvalues i)
        (G.adjEigenvalues_le_secondAdjEigenvalue hi)
    · rw [smallestEigenvalue_def]
      exact G.abs_adjEigenvalues_le_nontrivialSpectralRadius (by simp only; omega)
  · -- On one vertex the graph is edgeless, and all three quantities vanish.
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    obtain rfl : G = ⊥ := by
      ext a b
      simp [Subsingleton.elim a b]
    simp

/-! ### Rayleigh bounds -/

/-- The adjacency quadratic form is bounded above by the largest eigenvalue times the squared
Euclidean norm. -/
theorem dotProduct_mulVec_adjMatrix_le [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ G.largestEigenvalue * (x ⬝ᵥ x) := by
  simpa only [G.largestEigenvalue_def, G.adjEigenvalues_def, star_trivial, RCLike.re_to_real]
    using ((G.isHermitian_adjMatrix ℝ).re_star_dotProduct_mulVec_mem_Icc x).2

/-- Some unit vector `x` attains the upper Rayleigh bound: the adjacency quadratic form at `x`
equals the largest eigenvalue. -/
theorem exists_dotProduct_self_eq_one_and_dotProduct_mulVec_eq_largestEigenvalue [Nonempty V] :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.largestEigenvalue := by
  obtain ⟨x, hx1, hx⟩ :=
    G.exists_dotProduct_self_eq_one_and_mulVec_eq_adjEigenvalues_smul ⟨0, Fintype.card_pos⟩
  exact ⟨x, hx1, by rw [hx, dotProduct_smul, hx1, smul_eq_mul, mul_one, largestEigenvalue_def]⟩

/-- If `G ≤ H` on a nonempty finite vertex type, the absolute value of each adjacency eigenvalue
of `G` is bounded by the largest adjacency eigenvalue of `H`. -/
theorem abs_adjEigenvalues_le_of_le [Nonempty V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : G ≤ H) (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ H.largestEigenvalue := by
  obtain ⟨x, hunit, hxmul⟩ := G.exists_dotProduct_self_eq_one_and_mulVec_eq_adjEigenvalues_smul i
  let y : V → ℝ := fun v ↦ |x v|
  have hnorm : y ⬝ᵥ y = x ⬝ᵥ x := by
    simp only [dotProduct, y, abs_mul_abs_self]
  have hentry (v w : V) : |G.adjMatrix ℝ v w| ≤ H.adjMatrix ℝ v w := by
    rw [abs_of_nonneg (G.adjMatrix_apply_nonneg v w)]
    by_cases hvw : G.Adj v w
    · simp only [adjMatrix_apply, ite_eq_left hvw, ite_eq_left (h hvw), le_rfl]
    · simpa only [adjMatrix_apply, ite_eq_right hvw] using H.adjMatrix_apply_nonneg v w
  have hform : |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| ≤ y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y) :=
    (G.adjMatrix ℝ).abs_dotProduct_mulVec_le_of_abs_le
      (R := ℝ) (B := H.adjMatrix ℝ) hentry x x
  have hupper : y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y) ≤ H.largestEigenvalue := by
    simpa only [hnorm, hunit, mul_one] using H.dotProduct_mulVec_adjMatrix_le y
  simpa only [hxmul, dotProduct_smul, smul_eq_mul, hunit, mul_one] using hform.trans hupper

/-- On a nonempty finite vertex type, the largest adjacency eigenvalue bounds the absolute value
of each adjacency eigenvalue (Brouwer–Haemers, Proposition 3.1.1). -/
theorem abs_adjEigenvalues_le [Nonempty V] (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ G.largestEigenvalue :=
  G.abs_adjEigenvalues_le_of_le le_rfl i

/-- The smallest adjacency eigenvalue is at least the negative of the largest one, `-θ₁ ≤ θₙ`. -/
theorem neg_largestEigenvalue_le_smallestEigenvalue [Nonempty V] :
    -G.largestEigenvalue ≤ G.smallestEigenvalue := by
  rw [smallestEigenvalue_def]
  exact neg_le_of_abs_le (G.abs_adjEigenvalues_le _)

variable {G} in
/-- On a nonempty finite vertex type, the largest adjacency eigenvalue is monotone under graph
inclusion (Brouwer–Haemers, Proposition 3.1.1). -/
theorem largestEigenvalue_mono [Nonempty V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : G ≤ H) : G.largestEigenvalue ≤ H.largestEigenvalue := by
  rw [G.largestEigenvalue_def, H.largestEigenvalue_def]
  exact (le_abs_self _).trans (G.abs_adjEigenvalues_le_of_le h _)

/-- The adjacency quadratic form is bounded below by the smallest eigenvalue times the squared
Euclidean norm. -/
theorem le_dotProduct_mulVec_adjMatrix [Nonempty V] (x : V → ℝ) :
    G.smallestEigenvalue * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  simpa only [G.smallestEigenvalue_def, G.adjEigenvalues_def, star_trivial, RCLike.re_to_real]
    using ((G.isHermitian_adjMatrix ℝ).re_star_dotProduct_mulVec_mem_Icc x).1

/-- Equality in the upper Rayleigh bound is equivalent to membership in the largest
adjacency eigenspace. -/
theorem dotProduct_mulVec_adjMatrix_eq_largestEigenvalue_mul_iff [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.largestEigenvalue * (x ⬝ᵥ x) ↔
      G.adjMatrix ℝ *ᵥ x = G.largestEigenvalue • x := by
  simpa only [star_trivial, RCLike.re_to_real] using
    (G.isHermitian_adjMatrix ℝ).re_star_dotProduct_mulVec_eq_mul_iff_of_forall_le
      (by simpa only [star_trivial, RCLike.re_to_real] using G.dotProduct_mulVec_adjMatrix_le) x

/-- Equality in the lower Rayleigh bound is equivalent to membership in the smallest
adjacency eigenspace. -/
theorem dotProduct_mulVec_adjMatrix_eq_smallestEigenvalue_mul_iff [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.smallestEigenvalue * (x ⬝ᵥ x) ↔
      G.adjMatrix ℝ *ᵥ x = G.smallestEigenvalue • x := by
  simpa only [star_trivial, RCLike.re_to_real] using
    (G.isHermitian_adjMatrix ℝ).re_star_dotProduct_mulVec_eq_mul_iff_of_forall_ge
      (by simpa only [star_trivial, RCLike.re_to_real] using G.le_dotProduct_mulVec_adjMatrix) x

/-- The adjacency matrix stretches the Euclidean norm by at most the largest eigenvalue:
`‖A x‖² ≤ θ₁² ‖x‖²`. -/
theorem adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le [Nonempty V] (x : V → ℝ) :
    (G.adjMatrix ℝ *ᵥ x) ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ G.largestEigenvalue ^ 2 * (x ⬝ᵥ x) := by
  set θ := G.largestEigenvalue
  set y := G.adjMatrix ℝ *ᵥ x
  have hsymm : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = y ⬝ᵥ y :=
    (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm
  -- The upper Rayleigh bound at `t x + y` and the lower one at `t x - y`, with `-θ₁ ≤ θₙ`.
  have key (t : ℝ) : (2 * t - θ) * (y ⬝ᵥ y) ≤ θ * t ^ 2 * (x ⬝ᵥ x) := by
    have h₁ := G.dotProduct_mulVec_adjMatrix_le (t • x + y)
    have h₂ := G.le_dotProduct_mulVec_adjMatrix (t • x - y)
    have hw : 0 ≤ (t • x - y) ⬝ᵥ (t • x - y) := by
      simpa only [star_trivial] using dotProduct_star_self_nonneg (t • x - y)
    have h₃ := mul_le_mul_of_nonneg_right G.neg_largestEigenvalue_le_smallestEigenvalue hw
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hsymm, dotProduct_comm y x] at h₁ h₂ h₃
    linear_combination (h₁ + h₂ + h₃) / 2
  have hθ : 0 ≤ θ := G.largestEigenvalue_nonneg
  rcases hθ.eq_or_lt with h | h
  · -- For `θ₁ = 0`, the case `t = 1` reads `2 ‖y‖² ≤ 0`.
    rw [← h] at key ⊢
    linear_combination key 1 / 2
  · -- For `θ₁ > 0`, the case `t = θ₁` reads `θ₁ ‖y‖² ≤ θ₁ (θ₁² ‖x‖²)`.
    exact le_of_mul_le_mul_left (by linear_combination key θ) h

/-! ### Degree bounds -/

/-- Twice the edge count is at most the vertex count times the largest adjacency eigenvalue. -/
theorem two_mul_card_edgeFinset_le_card_mul_largestEigenvalue [Nonempty V] :
    2 * (#G.edgeFinset : ℝ) ≤ Fintype.card V * G.largestEigenvalue := by
  have h : (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ 1) ≤
      G.largestEigenvalue * ((1 : V → ℝ) ⬝ᵥ 1) :=
    G.dotProduct_mulVec_adjMatrix_le 1
  rw [G.one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset,
    one_dotProduct_one, mul_comm G.largestEigenvalue] at h
  exact h

/-- The minimum degree is at most the largest adjacency eigenvalue: it is at most the average
degree, which is at most the largest eigenvalue. -/
theorem minDegree_le_largestEigenvalue [Nonempty V] : (G.minDegree : ℝ) ≤ G.largestEigenvalue := by
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Fintype.card_pos (α := V)))
  calc (Fintype.card V : ℝ) * G.minDegree = ∑ _v : V, (G.minDegree : ℝ) := by simp
    _ ≤ ∑ v, (G.degree v : ℝ) := by gcongr with v; exact G.minDegree_le_degree v
    _ = 2 * #G.edgeFinset := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
    _ ≤ Fintype.card V * G.largestEigenvalue :=
      G.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue

/-- **Hofmeister's bound.** A graph on `n` vertices with degrees `d(x)` has largest adjacency
eigenvalue `θ₁ ≥ √(∑ d(x)² / n)`. -/
theorem sqrt_sum_sq_degree_le_largestEigenvalue [Nonempty V] :
    √((∑ x, (G.degree x : ℝ) ^ 2) / Fintype.card V) ≤ largestEigenvalue G := by
  -- The bound `‖A x‖² ≤ θ₁² ‖x‖²` at the all-ones vector, whose image is the degree vector.
  have h := G.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le 1
  have hA : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = fun v ↦ (G.degree v : ℝ) := by
    ext v
    rw [← Function.const_one, adjMatrix_mulVec_const_apply, mul_one]
  rw [hA, one_dotProduct_one] at h
  simp only [dotProduct, ← sq] at h
  rw [Real.sqrt_le_left G.largestEigenvalue_nonneg, div_le_iff₀ (by positivity)]
  exact h

open scoped Matrix.Norms.L2Operator in
/-- The spectral norm of the adjacency matrix is at most the maximum vertex degree. -/
theorem l2_opNorm_adjMatrix_le_maxDegree (𝕜 : Type*) [RCLike 𝕜] :
    ‖G.adjMatrix 𝕜‖ ≤ G.maxDegree := by
  classical
  refine IsHermitian.l2_opNorm_le_of_card_row_support_le
    (isHermitian_adjMatrix _ _) (fun i j ↦ ?_) fun i ↦ ?_
  · rw [adjMatrix_apply]
    split_ifs <;> simp
  · simp only [adjMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree i

open scoped Matrix.Norms.L2Operator in
/-- The absolute value of each adjacency eigenvalue is at most the maximum vertex degree. -/
theorem abs_adjEigenvalues_le_maxDegree (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ G.maxDegree :=
  (spectrum.norm_le_norm_of_mem (G.adjEigenvalues_mem_spectrum i)).trans
    (G.l2_opNorm_adjMatrix_le_maxDegree ℝ)

variable {G} in
/-- Every entry of the sorted adjacency spectrum of a `d`-regular graph has absolute value at
most `d`. -/
theorem abs_adjEigenvalues_le_of_isRegularOfDegree {d : ℕ} (hG : G.IsRegularOfDegree d)
    (i : Fin (Fintype.card V)) : |G.adjEigenvalues i| ≤ d :=
  (G.abs_adjEigenvalues_le_maxDegree i).trans
    (by exact_mod_cast G.maxDegree_le_of_forall_degree_le d fun v ↦ (hG v).le)

variable {G} in
/-- Every adjacency eigenvalue of a `d`-regular graph has absolute value at most `d`. -/
theorem abs_eigenvalues_le_of_isRegularOfDegree {d : ℕ} (hG : G.IsRegularOfDegree d) (v : V) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≤ d := by
  rw [← IsHermitian.eigenvalues₀_equivOfCardEq_symm, ← G.adjEigenvalues_def]
  exact abs_adjEigenvalues_le_of_isRegularOfDegree hG _

variable {G} in
/-- Every adjacency eigenvalue of a `1`-regular graph has absolute value `1`. -/
theorem abs_eigenvalues_eq_one_of_isRegularOfDegree_one (hG : G.IsRegularOfDegree 1) (v : V) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues v| = 1 := by
  -- the unique neighbour `z` of `x` has `x` as its unique neighbour, so `A * A = 1`
  have hsq : G.adjMatrix ℝ * G.adjMatrix ℝ = (1 : ℝ) • 1 := by
    ext x y
    obtain ⟨z, hz⟩ := card_eq_one.1 ((G.card_neighborFinset_eq_degree x).trans (hG x))
    have hxz : G.Adj x z := by rw [← mem_neighborFinset, hz]; exact mem_singleton_self z
    rw [adjMatrix_mul_apply, hz, sum_singleton, one_smul, adjMatrix_apply, Matrix.one_apply]
    refine if_congr ⟨fun hzy ↦ ?_, fun hxy ↦ by subst hxy; exact hxz.symm⟩ rfl rfl
    exact ((degree_eq_one_iff_existsUnique_adj.1 (hG z)).unique hzy hxz.symm).symm
  rw [← Real.sqrt_sq_eq_abs, ← IsHermitian.eigenvalues₀_equivOfCardEq_symm,
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀_sq_eq_of_mul_self_eq_smul_one hsq, Real.sqrt_one]

/-- **The Ramanujan property** for the parameter `q` (Terras, Definition 4): every adjacency
eigenvalue `λ` with `|λ| ≠ q + 1` (so both `±(q + 1)` are exempt) satisfies `|λ| ≤ 2 √q`. Only the
spectral bound is required: a Ramanujan graph is moreover connected and `(q + 1)`-regular. -/
def IsRamanujan (q : ℕ) : Prop :=
  ∀ v, |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1 →
    |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≤ 2 * √q

/-- Unfolding lemma for `SimpleGraph.IsRamanujan`. -/
theorem isRamanujan_def (q : ℕ) : G.IsRamanujan q ↔ ∀ v,
    |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1 →
      |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≤ 2 * √q := (Iff.rfl)

/-- The Ramanujan property read on the sorted adjacency spectrum: every entry `θᵢ` with
`|θᵢ| ≠ q + 1` satisfies `|θᵢ| ≤ 2 √q`. -/
theorem isRamanujan_iff_adjEigenvalues (q : ℕ) : G.IsRamanujan q ↔ ∀ i,
    |G.adjEigenvalues i| ≠ q + 1 → |G.adjEigenvalues i| ≤ 2 * √q := by
  rw [isRamanujan_def, adjEigenvalues_def]
  refine ⟨fun h i ↦ ?_, fun h v ↦ ?_⟩
  · rw [← (G.isHermitian_adjMatrix ℝ).eigenvalues_apply_equivOfCardEq]
    exact h _
  · rw [← (G.isHermitian_adjMatrix ℝ).eigenvalues₀_equivOfCardEq_symm]
    exact h _

/-- A sum over the vertices splits according to whether the adjacency eigenvalue `λ_v` is
`q + 1`, is `-(q + 1)`, or has `|λ_v| ≠ q + 1`. -/
theorem sum_eq_sum_eigenvalues_eq_add_sum_eigenvalues_eq_neg_add_sum (q : ℕ) (f : V → ℝ) :
    ∑ v, f v = ∑ v with (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1, f v +
      ∑ v with (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1), f v +
      ∑ v with |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1, f v := by
  have hq : (0 : ℝ) < q + 1 := by positivity
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [ne_eq, abs_eq hq.le]
  split_ifs <;> first | (exfalso; linarith) | (exfalso; tauto) | ring

/-- The number of vertices whose adjacency eigenvalue `λ_v` has `|λ_v| ≠ q + 1` is `n - κ - β`,
where `n` is the number of vertices and `κ`, `β` count the vertices with `λ_v = q + 1`,
`λ_v = -(q + 1)`. -/
theorem card_abs_eigenvalues_ne (q : ℕ) :
    (#{v | |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1} : ℝ) =
      Fintype.card V - #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = q + 1} -
        #{v | (G.isHermitian_adjMatrix ℝ).eigenvalues v = -(q + 1)} := by
  have h := G.sum_eq_sum_eigenvalues_eq_add_sum_eigenvalues_eq_neg_add_sum q fun _ ↦ (1 : ℝ)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  linarith

variable {G} in
/-- A `1`-regular graph is Ramanujan for the parameter `0`. -/
theorem isRamanujan_zero_of_isRegularOfDegree_one (hG : G.IsRegularOfDegree 1) :
    G.IsRamanujan 0 :=
  (G.isRamanujan_def 0).2 fun v hv ↦
    absurd (abs_eigenvalues_eq_one_of_isRegularOfDegree_one hG v) (by simpa using hv)

/-- The largest adjacency eigenvalue is at most the maximum vertex degree. -/
theorem largestEigenvalue_le_maxDegree [Nonempty V] : G.largestEigenvalue ≤ G.maxDegree := by
  rw [G.largestEigenvalue_def]
  exact (le_abs_self _).trans (G.abs_adjEigenvalues_le_maxDegree _)

/-- Equality in the average-degree bound holds exactly when all vertices have the same degree. -/
@[simp]
theorem card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff [Nonempty V] :
    Fintype.card V * G.largestEigenvalue = 2 * (#G.edgeFinset : ℝ) ↔
      ∃ d : ℕ, G.IsRegularOfDegree d := by
  constructor
  · intro h
    have heig : G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = G.largestEigenvalue • (1 : V → ℝ) := by
      apply (G.dotProduct_mulVec_adjMatrix_eq_largestEigenvalue_mul_iff (1 : V → ℝ)).mp
      rw [G.one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset,
        one_dotProduct_one, mul_comm G.largestEigenvalue, h]
    have hdeg (v : V) : (G.degree v : ℝ) = G.largestEigenvalue := by
      simpa using congrFun heig v
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨G.degree v, fun w ↦ Nat.cast_injective (R := ℝ) ((hdeg w).trans (hdeg v).symm)⟩
  · rintro ⟨d, hd⟩
    have hsum : (Fintype.card V : ℝ) * d = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast hd.two_mul_card_edgeFinset.symm
    have hle : G.largestEigenvalue ≤ (d : ℝ) := hd.maxDegree_eq ▸ G.largestEigenvalue_le_maxDegree
    exact le_antisymm (hsum ▸ mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
      G.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue

variable {G} in
/-- A graph on a nonempty vertex type that is not regular has average degree strictly below its
largest adjacency eigenvalue: `2 e < n θ₁` for `n` vertices and `e` edges. -/
theorem two_mul_card_edgeFinset_lt_card_mul_largestEigenvalue [Nonempty V]
    (h : ¬ ∃ d : ℕ, G.IsRegularOfDegree d) :
    2 * (#G.edgeFinset : ℝ) < Fintype.card V * G.largestEigenvalue :=
  G.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue.lt_of_ne
    fun heq ↦ h (G.card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff.1 heq.symm)

variable {G} in
/-- A `k`-regular graph on a nonempty vertex type has largest adjacency eigenvalue `k`. -/
theorem IsRegularOfDegree.largestEigenvalue_eq [Nonempty V] {k : ℕ} (hG : G.IsRegularOfDegree k) :
    G.largestEigenvalue = k := by
  have hsum : (Fintype.card V : ℝ) * k = 2 * #G.edgeFinset := by
    exact_mod_cast hG.two_mul_card_edgeFinset.symm
  have h := G.card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff.2 ⟨k, hG⟩
  rw [← hsum] at h
  exact mul_left_cancel₀ (Nat.cast_pos.2 Fintype.card_pos).ne' h

variable {G} in
/-- In a `d`-regular graph, every adjacency eigenvalue after the first entry of the sorted list has
an eigenvector of coordinate sum zero. This lets the nontrivial spectral radius of a regular
graph be computed from the adjacency form on vectors orthogonal to the constants. -/
theorem IsRegularOfDegree.exists_sum_eq_zero_mulVec_eq_adjEigenvalues_smul {d : ℕ}
    (hd : G.IsRegularOfDegree d) {i : Fin (Fintype.card V)} (hi : (i : ℕ) ≠ 0) :
    ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v, y v = 0 ∧ G.adjMatrix ℝ *ᵥ y = G.adjEigenvalues i • y := by
  -- Take an orthonormal eigenbasis `u₀, …, uₙ₋₁` ordered as the sorted eigenvalues. Either `uᵢ`
  -- has coordinate sum zero, or its eigenvalue is the degree `d = θ₁`, and then the combination
  -- `s(uᵢ) u₀ - s(u₀) uᵢ` of coordinate sums `s` is such an eigenvector.
  have : Nonempty V := Fintype.card_pos_iff.1 i.pos
  obtain ⟨u, hu'⟩ :=
    (G.isHermitian_adjMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  have hu (j : Fin (Fintype.card V)) :
      G.adjMatrix ℝ *ᵥ (u j).ofLp = G.adjEigenvalues j • (u j).ofLp := by
    simpa [adjEigenvalues_def] using hu' j
  have hinner (j k : Fin (Fintype.card V)) :
      (u j).ofLp ⬝ᵥ (u k).ofLp = if j = k then 1 else 0 := by
    rw [← orthonormal_iff_ite.1 u.orthonormal j k, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
  by_cases hs : ∑ v, (u i).ofLp v = 0
  · refine ⟨(u i).ofLp, fun h0 ↦ ?_, hs, hu i⟩
    simpa [h0] using hinner i i
  -- Otherwise `uᵢ` is not orthogonal to the constants, so its eigenvalue is the degree.
  have hθ : G.adjEigenvalues i = d := by
    have h₁ : 1 ⬝ᵥ (G.adjMatrix ℝ *ᵥ (u i).ofLp) = G.adjEigenvalues i * ∑ v, (u i).ofLp v := by
      rw [hu i, dotProduct_smul, smul_eq_mul, one_dotProduct]
    rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hd.adjMatrix_mulVec_one,
      dotProduct_smul, smul_eq_mul, dotProduct_one] at h₁
    exact (mul_right_cancel₀ hs h₁).symm
  set i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hθ₀ : G.adjEigenvalues i₀ = d := by
    rw [← largestEigenvalue_def, hd.largestEigenvalue_eq]
  have hi₀ : i ≠ i₀ := fun h ↦ hi (by rw [h])
  set y := (∑ v, (u i).ofLp v) • (u i₀).ofLp - (∑ v, (u i₀).ofLp v) • (u i).ofLp
  have hy : y ⬝ᵥ (u i₀).ofLp = ∑ v, (u i).ofLp v := by
    simp [y, sub_dotProduct, smul_dotProduct, hinner, hi₀]
  refine ⟨y, fun h0 ↦ hs (by rw [← hy, h0, zero_dotProduct]), ?_, ?_⟩
  · simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  · simp only [y, mulVec_sub, mulVec_smul, hu, hθ, hθ₀]
    module

variable {G} in
/-- **Lower Rayleigh bound for a regular graph.** In a `d`-regular graph on `n` vertices with
smallest adjacency eigenvalue `λₙ`, the adjacency quadratic form satisfies
`λₙ ‖x‖² + (d - λₙ) (∑ v, x v)² / n ≤ xᵀ A x`. On the constant vectors the form is `d ‖x‖²`, and on
the vectors of coordinate sum zero it is at least `λₙ ‖x‖²`; equivalently, the matrix
`A - λₙ I - ((d - λₙ) / n) J` is positive semidefinite, `J` the all-ones matrix. -/
theorem IsRegularOfDegree.le_dotProduct_mulVec_adjMatrix [Nonempty V] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (x : V → ℝ) :
    G.smallestEigenvalue * (x ⬝ᵥ x) +
        (d - G.smallestEigenvalue) * (∑ v, x v) ^ 2 / Fintype.card V ≤
      x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  -- Apply the lower Rayleigh bound to the projection `z = x - c 𝟙` of `x` onto the vectors of
  -- coordinate sum zero, where `c = S / n` is the mean of the coordinates `S = ∑ v, x v`.
  set S := ∑ v, x v
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hR := G.le_dotProduct_mulVec_adjMatrix (x - (S / n) • 1)
  have h1A : 1 ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = d * S := by
    rw [one_dotProduct, hd.sum_adjMatrix_mulVec]
  have hz : ∑ v, (x - (S / n) • 1) v = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [S, n]
    ring
  simp only [mulVec_sub, mulVec_smul, hd.adjMatrix_mulVec_one, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, h1A, dotProduct_one, one_dotProduct, smul_eq_mul, hz] at hR
  have hS : (d - G.smallestEigenvalue) * S ^ 2 / n =
      S / n * (d * S) - G.smallestEigenvalue * (S / n * S) := by ring
  linarith

/-- **A cycle has index `2`.** The cycle graph on `n ≥ 3` vertices is `2`-regular, so its largest
adjacency eigenvalue is `2`. -/
theorem largestEigenvalue_cycleGraph {n : ℕ} (hn : 3 ≤ n) [Nonempty (Fin n)] :
    (cycleGraph n).largestEigenvalue = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  exact hreg.largestEigenvalue_eq

/-- The complete graph on a nonempty vertex type has largest adjacency eigenvalue `n - 1`. -/
@[simp]
theorem largestEigenvalue_top [Nonempty V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).largestEigenvalue = Fintype.card V - 1 := by
  rw [IsRegularOfDegree.largestEigenvalue_eq (k := Fintype.card V - 1) fun v ↦ by simp,
    Nat.cast_pred Fintype.card_pos]

/-- The index of a graph on `n` vertices is at most `n - 1`. -/
theorem largestEigenvalue_le_card_sub_one [Nonempty V] :
    G.largestEigenvalue ≤ Fintype.card V - 1 :=
  (largestEigenvalue_mono le_top).trans_eq largestEigenvalue_top

/-- Every adjacency eigenvalue of the complete graph other than the first entry of the sorted list
is `-1`. -/
theorem adjEigenvalues_top_of_ne_zero [DecidableRel (⊤ : SimpleGraph V).Adj]
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) ≠ 0) :
    (⊤ : SimpleGraph V).adjEigenvalues i = -1 := by
  have : Nonempty V := Fintype.card_pos_iff.1 i.pos
  -- the squares `(θⱼ + 1) ^ 2` sum to `n ^ 2`, which is already the term at index `0`
  have hsum : ∑ j, ((⊤ : SimpleGraph V).adjEigenvalues j + 1) ^ 2 = (Fintype.card V : ℝ) ^ 2 := by
    have h := (⊤ : SimpleGraph V).card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff.2
      ⟨Fintype.card V - 1, fun v ↦ by simp⟩
    simp [add_sq, sum_add_distrib, ← mul_sum, sum_adjEigenvalues, sum_adjEigenvalues_sq, ← h]
    ring
  rw [← add_sum_erase _ _ (mem_univ ⟨0, Fintype.card_pos⟩), ← largestEigenvalue_def,
    largestEigenvalue_top] at hsum
  have h0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 (by linear_combination hsum) i
    (mem_erase.2 ⟨Fin.ne_of_val_ne hi, mem_univ _⟩)
  simpa [add_eq_zero_iff_eq_neg] using h0

/-- The complete graph on at least two vertices has nontrivial spectral radius `1`: every adjacency
eigenvalue after the first entry of the sorted list is `-1`. -/
@[simp]
theorem nontrivialSpectralRadius_top [Nontrivial V] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).nontrivialSpectralRadius = 1 := by
  refine le_antisymm (((⊤ : SimpleGraph V).nontrivialSpectralRadius_le_iff zero_le_one).2
    fun i hi ↦ by rw [adjEigenvalues_top_of_ne_zero hi, abs_neg, abs_one]) ?_
  have := (⊤ : SimpleGraph V).abs_adjEigenvalues_le_nontrivialSpectralRadius
    (i := ⟨1, Fintype.one_lt_card⟩) one_ne_zero
  rwa [adjEigenvalues_top_of_ne_zero one_ne_zero, abs_neg, abs_one] at this

/-- In a `d`-regular graph, the multiplicity of `d` in `SimpleGraph.adjEigenvalues` equals
    the number of connected components; see Brouwer and Haemers, Proposition 1.3.8. -/
theorem card_adjEigenvalues_eq_degree {d : ℕ} (hd : G.IsRegularOfDegree d) :
    #{i | G.adjEigenvalues i = (d : ℝ)} = Nat.card G.ConnectedComponent := by
  have hL : G.lapMatrix ℝ = -(G.adjMatrix ℝ) + (d : ℝ) • (1 : Matrix V V ℝ) := by
    rw [neg_add_eq_sub, ← Algebra.algebraMap_eq_smul_one, map_natCast, hd.lapMatrix_eq ℝ]
  have hShift : (-(G.adjMatrix ℝ) + (d : ℝ) • (1 : Matrix V V ℝ)).IsHermitian :=
    hL ▸ G.isHermitian_lapMatrix ℝ
  have hSpectrum (i : Fin (Fintype.card V)) :
      G.lapEigenvalues i = (d : ℝ) - G.adjEigenvalues i.rev := by
    rw [lapEigenvalues_def, adjEigenvalues_def,
      IsHermitian.eigenvalues₀_congr hL (G.isHermitian_lapMatrix ℝ) hShift]
    exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀_neg_add_smul_one (d : ℝ) hShift i
  rw [Nat.card_eq_fintype_card, ← G.card_lapEigenvalues_eq_zero]
  apply Finset.card_bijective Fin.revPerm Fin.revPerm.bijective
  intro i
  simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, hSpectrum, Fin.rev_rev,
    sub_eq_zero]
  exact eq_comm

/-! ### Shifted positive definiteness -/

/-- The largest adjacency eigenvalue is less than `c` exactly when `c I - A` is positive
definite. -/
theorem largestEigenvalue_lt_iff_posDef [Nonempty V] (c : ℝ) :
    G.largestEigenvalue < c ↔ (c • 1 - G.adjMatrix ℝ).PosDef := by
  rw [(G.isHermitian_adjMatrix ℝ).posDef_smul_one_sub_iff, ← adjEigenvalues_def]
  exact ⟨fun h i ↦ (G.adjEigenvalues_le_largestEigenvalue i).trans_lt h, fun h ↦ h _⟩

/-- The largest adjacency eigenvalue is at most `c` exactly when `c I - A` is positive
semidefinite. -/
theorem largestEigenvalue_le_iff_posSemidef [Nonempty V] (c : ℝ) :
    G.largestEigenvalue ≤ c ↔ (c • 1 - G.adjMatrix ℝ).PosSemidef := by
  rw [(G.isHermitian_adjMatrix ℝ).posSemidef_smul_one_sub_iff, ← adjEigenvalues_def]
  exact ⟨fun h i ↦ (G.adjEigenvalues_le_largestEigenvalue i).trans h, fun h ↦ h _⟩

/-- The largest adjacency eigenvalue equals `c` exactly when `c I - A` is positive semidefinite
and singular. -/
theorem largestEigenvalue_eq_iff_posSemidef_and_det_eq_zero [Nonempty V] (c : ℝ) :
    G.largestEigenvalue = c ↔
      (c • 1 - G.adjMatrix ℝ).PosSemidef ∧ (c • 1 - G.adjMatrix ℝ).det = 0 := by
  rw [eq_iff_le_not_lt, largestEigenvalue_le_iff_posSemidef, largestEigenvalue_lt_iff_posDef]
  exact and_congr_right fun h ↦ by rw [h.posDef_iff_det_ne_zero, not_not]

/-- Every adjacency eigenvalue is at least `c` exactly when `A - c I` is positive
semidefinite. -/
theorem forall_le_adjEigenvalues_iff_posSemidef (c : ℝ) :
    (∀ i, c ≤ G.adjEigenvalues i) ↔ (G.adjMatrix ℝ - c • 1).PosSemidef := by
  have hB : (G.adjMatrix ℝ + (-c) • (1 : Matrix V V ℝ)).IsHermitian :=
    (G.isHermitian_adjMatrix ℝ).add (isHermitian_one.smul (IsSelfAdjoint.all _))
  rw [sub_eq_add_neg, ← neg_smul, hB.posSemidef_iff_eigenvalues₀_nonneg,
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀_add_smul_one (-c) hB, ← adjEigenvalues_def]
  simp only [Pi.add_apply, ← sub_eq_add_neg, sub_nonneg]

/-- A nonnegative nonzero test vector bounds the largest eigenvalue from below. If `0 ≤ g`,
`g ≠ 0` and `μ g ≤ A g` entrywise, then `μ` is at most the largest eigenvalue. -/
theorem le_largestEigenvalue_of_smul_le_mulVec [Nonempty V] {g : V → ℝ} {μ : ℝ}
    (hg : 0 ≤ g) (hg0 : g ≠ 0) (hAg : ∀ v, μ * g v ≤ (G.adjMatrix ℝ *ᵥ g) v) :
    μ ≤ G.largestEigenvalue := by
  have hgg : 0 < g ⬝ᵥ g :=
    (Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (g x)).lt_of_ne
      (Ne.symm (mt dotProduct_self_eq_zero.mp hg0))
  have hlow : μ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) := by
    simp only [dotProduct, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    calc μ * (g x * g x) = g x * (μ * g x) := by ring
      _ ≤ g x * (G.adjMatrix ℝ *ᵥ g) x := mul_le_mul_of_nonneg_left (hAg x) (hg x)
  exact le_of_mul_le_mul_right (hlow.trans (G.dotProduct_mulVec_adjMatrix_le g)) hgg

/-- A nonnegative test vector bounds the largest eigenvalue strictly from below once one of its
inequalities is strict. If `0 ≤ g` and `μ g ≤ A g` entrywise, with strict inequality at some
vertex, then `μ` is less than the largest eigenvalue. -/
theorem lt_largestEigenvalue_of_smul_le_mulVec [Nonempty V] {g : V → ℝ} {μ : ℝ}
    (hg : 0 ≤ g) (hAg : ∀ v, μ * g v ≤ (G.adjMatrix ℝ *ᵥ g) v)
    (hlt : ∃ v, μ * g v < (G.adjMatrix ℝ *ᵥ g) v) : μ < G.largestEigenvalue := by
  obtain ⟨x, hx⟩ := hlt
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hx
  refine (G.le_largestEigenvalue_of_smul_le_mulVec hg hg0 hAg).lt_of_ne fun hμ ↦ ?_
  subst hμ
  -- For `μ = θ₁` the test vector attains the upper Rayleigh bound, so `A g = θ₁ g`.
  have hlow : G.largestEigenvalue * (g ⬝ᵥ g) ≤ g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) := by
    simpa [dotProduct_smul] using dotProduct_le_dotProduct_of_nonneg_left
      (u := G.largestEigenvalue • g) hAg hg
  have heig := (G.dotProduct_mulVec_adjMatrix_eq_largestEigenvalue_mul_iff g).1
    ((G.dotProduct_mulVec_adjMatrix_le g).antisymm hlow)
  exact hx.ne (by simpa using (congrFun heig x).symm)

/-- A nonnegative test vector bounds the largest eigenvalue of an induced subgraph from below.
If `f ≥ 0` on `s`, `f` vanishes outside `s`, is positive at some vertex of `s` and satisfies
`μ f ≤ A f` at every vertex of `s`, then `μ` is at most the largest eigenvalue of the graph
induced on `s`. -/
theorem le_largestEigenvalue_induce_of_smul_le_mulVec (s : Set V)
    [DecidablePred (· ∈ s)] [Nonempty s] {f : V → ℝ} {μ : ℝ} (hf : ∀ v ∈ s, 0 ≤ f v)
    (hfout : ∀ v ∉ s, f v = 0) {c : V} (hfc : 0 < f c)
    (hAf : ∀ v ∈ s, μ * f v ≤ (G.adjMatrix ℝ *ᵥ f) v) :
    μ ≤ (G.induce s).largestEigenvalue := by
  have hc : c ∈ s := by
    by_contra h
    exact hfc.ne' (hfout c h)
  let g : s → ℝ := fun x ↦ f x
  have hext : Function.extend Subtype.val g 0 = f := by
    funext v
    by_cases hv : v ∈ s
    · exact Subtype.val_injective.extend_apply g 0 ⟨v, hv⟩
    · rw [Function.extend_val_apply' hv, Pi.zero_apply, hfout v hv]
  -- On `s`, the adjacency matrix of `G[s]` acts on `g` as that of `G` acts on `f`.
  have hAg (x : s) : ((G.induce s).adjMatrix ℝ *ᵥ g) x = (G.adjMatrix ℝ *ᵥ f) x := by
    rw [← submatrix_adjMatrix_induce, submatrix_mulVec_apply,
      ← mulVec_extend_zero Subtype.val_injective, hext]
  refine (G.induce s).le_largestEigenvalue_of_smul_le_mulVec (g := g) (fun x ↦ ?_) ?_ fun x ↦ ?_
  · exact hf x x.property
  · intro h0
    have := congrFun h0 ⟨c, hc⟩
    simp only [Pi.zero_apply] at this
    exact hfc.ne' this
  · rw [hAg x]
    exact hAf x x.property

/-! ### Interlacing for induced subgraphs -/

variable {G} {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

omit [Fintype V] [DecidableEq V] in
/-- A graph embedding identifies the smaller adjacency spectrum with the spectrum of the
corresponding principal submatrix of the ambient adjacency matrix. -/
theorem Embedding.adjEigenvalues_eq_eigenvalues₀_submatrix (f : H ↪g G) :
    H.adjEigenvalues = ((G.isHermitian_adjMatrix ℝ).submatrix f.toEmbedding).eigenvalues₀ := by
  rw [H.adjEigenvalues_def]
  exact (IsHermitian.eigenvalues₀_congr (f.submatrix_adjMatrix ℝ)
    ((G.isHermitian_adjMatrix ℝ).submatrix f.toEmbedding) (H.isHermitian_adjMatrix ℝ)).symm

/-- The `i`-th largest adjacency eigenvalue of an induced subgraph is at most the `i`-th
largest adjacency eigenvalue of the ambient graph. -/
theorem Embedding.adjEigenvalues_le (f : H ↪g G) (i : Fin (Fintype.card W)) :
    H.adjEigenvalues i ≤
      G.adjEigenvalues (Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) i) := by
  rw [f.adjEigenvalues_eq_eigenvalues₀_submatrix, G.adjEigenvalues_def]
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀_submatrix_le f.toEmbedding i

/-- The largest adjacency eigenvalue of an induced subgraph is at most the largest adjacency
eigenvalue of the ambient graph. -/
theorem Embedding.largestEigenvalue_le [Nonempty V] [Nonempty W] (f : H ↪g G) :
    H.largestEigenvalue ≤ G.largestEigenvalue := by
  rw [H.largestEigenvalue_def, G.largestEigenvalue_def]
  exact f.adjEigenvalues_le ⟨0, Fintype.card_pos⟩

/-- The `i`-th largest adjacency eigenvalue of an induced subgraph is at least the eigenvalue
of index `i + (|V| - |W|)` in the ambient graph's decreasing list. -/
theorem Embedding.le_adjEigenvalues (f : H ↪g G) (i : Fin (Fintype.card W)) :
    G.adjEigenvalues (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f.toEmbedding))
        (i.addNat (Fintype.card V - Fintype.card W))) ≤ H.adjEigenvalues i := by
  rw [f.adjEigenvalues_eq_eigenvalues₀_submatrix, G.adjEigenvalues_def]
  exact (G.isHermitian_adjMatrix ℝ).eigenvalues₀_le_eigenvalues₀_submatrix f.toEmbedding i

end SimpleGraph
