/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedGraph.Cut
public import TauCeti.LinearAlgebra.Matrix.DetailedBalance
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
import TauCeti.Probability.Kernel.Matrix.Spectral

/-!
# The random walk of a weighted graph and its spectral expansion

The random walk of a weighted graph `W` steps from `i` to `j` with probability `Wᵢⱼ / dᵢ`, where
`dᵢ` is the degree of `i`. Its transition matrix is `P = D⁻¹ W`, and it is reversible for the law
`π = d / vol V`. When every degree is positive, `P` has eigenfunctions `ψⱼ`, orthonormal for the
weights `π`, with real eigenvalues `λⱼ ∈ [-1, 1]`, and `P x z = ∑ⱼ λⱼ ψⱼ(x) π(z) ψⱼ(z)`.

## Main definitions

* `TauCeti.WeightedGraph.transitionMatrix W = D⁻¹ W`, with the convention `0⁻¹ = 0`, so a vertex
  of degree `0` gives a zero row.
* `TauCeti.WeightedGraph.stationary W`, the law `i ↦ dᵢ / vol V`.

## Main results

* `TauCeti.WeightedGraph.randomWalkLaplacian_eq_one_sub_transitionMatrix`: the random-walk
  Laplacian is `1 - P` when no degree is zero.
* `TauCeti.WeightedGraph.transitionMatrix_mem_rowStochastic`: with nonnegative weights and
  positive degrees, `P` is row-stochastic.
* `TauCeti.WeightedGraph.hasDetailedBalance_transitionMatrix`: `πᵢ Pᵢⱼ = πⱼ Pⱼᵢ`.
* `TauCeti.WeightedGraph.stationary_vecMul_transitionMatrix`: `π P = π`.
* `TauCeti.WeightedGraph.exists_eigenbasis_transitionMatrix`: the eigenfunctions and the
  expansion of `P`.

## Implementation notes

The network `TauCeti.ElectricalNetwork` with conductances `W` has a random walk that is a Markov
kernel, `TauCeti.ElectricalNetwork.walk`. At a vertex of positive degree its transition
probabilities are the entries of `P`; at a vertex of degree `0` the walk stays put, whereas the
row of `P` is zero. The eigenfunctions of `P` are those that
`ProbabilityTheory.Kernel.exists_orthonormal_eigenbasis` gives for this kernel.

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, §1.5.
* B. Nadler, S. Lafon, R. R. Coifman and I. G. Kevrekidis, *Diffusion maps, spectral clustering
  and eigenfunctions of Fokker–Planck operators*, Advances in Neural Information Processing
  Systems 18, 2005, arXiv:math/0506090, §2.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V]

section Stationary

/-- The law `π = d / vol V`, which gives each vertex a mass proportional to its degree. It is `0`
when the total volume is `0`. -/
noncomputable def stationary (W : Matrix V V ℝ) (i : V) : ℝ := degree W i / graphVolume W univ

/-- The defining formula of the stationary law. -/
theorem stationary_def (W : Matrix V V ℝ) (i : V) :
    stationary W i = degree W i / graphVolume W univ := (rfl)

/-- The stationary law of the zero matrix is zero. -/
@[simp] theorem stationary_zero : stationary (0 : Matrix V V ℝ) = 0 := by
  ext i
  simp [stationary_def]

/-- With nonnegative degrees, the stationary law is nonnegative. -/
theorem stationary_nonneg {W : Matrix V V ℝ} (hdeg : ∀ i, 0 ≤ degree W i) (i : V) :
    0 ≤ stationary W i :=
  div_nonneg (hdeg i) (graphVolume_def W univ ▸ sum_nonneg fun j _ ↦ hdeg j)

/-- With positive degrees, the stationary law charges every vertex. -/
theorem stationary_pos {W : Matrix V V ℝ} (hdeg : ∀ i, 0 < degree W i) (i : V) :
    0 < stationary W i :=
  div_pos (hdeg i) (graphVolume_def W univ ▸ sum_pos (fun j _ ↦ hdeg j) ⟨i, mem_univ i⟩)

/-- The masses of the stationary law add to `1` when the total volume is not `0`. -/
theorem sum_stationary {W : Matrix V V ℝ} (h : graphVolume W univ ≠ 0) :
    ∑ i, stationary W i = 1 := by
  simp only [stationary_def, ← sum_div]
  rw [← graphVolume_def, div_self h]

end Stationary

variable [DecidableEq V]

/-- The transition matrix `P = D⁻¹ W` of the random walk, with the convention `0⁻¹ = 0`: a vertex
of degree `0` gives a zero row. -/
noncomputable def transitionMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  diagonal (fun i ↦ (degree W i)⁻¹) * W

/-- The defining formula of the transition matrix. -/
theorem transitionMatrix_def (W : Matrix V V ℝ) :
    transitionMatrix W = diagonal (fun i ↦ (degree W i)⁻¹) * W := (rfl)

/-- The entries of the transition matrix: `Pᵢⱼ = Wᵢⱼ / dᵢ`. -/
theorem transitionMatrix_apply (W : Matrix V V ℝ) (i j : V) :
    transitionMatrix W i j = W i j / degree W i := by
  rw [transitionMatrix_def, diagonal_mul, div_eq_inv_mul]

/-- The transition matrix of the zero matrix is zero. -/
@[simp] theorem transitionMatrix_zero : transitionMatrix (0 : Matrix V V ℝ) = 0 := by
  simp [transitionMatrix_def]

/-- A vertex of degree `0` gives a zero row of the transition matrix. -/
@[simp] theorem transitionMatrix_apply_of_degree_eq_zero {W : Matrix V V ℝ} {i : V}
    (h : degree W i = 0) (j : V) : transitionMatrix W i j = 0 := by
  simp [transitionMatrix_apply, h]

/-- When no degree is zero, the random-walk Laplacian is `1 - P`. -/
theorem randomWalkLaplacian_eq_one_sub_transitionMatrix {W : Matrix V V ℝ}
    (h : ∀ i, degree W i ≠ 0) : randomWalkLaplacian W = 1 - transitionMatrix W :=
  randomWalkLaplacian_eq_one_sub h

/-- If the weights `W i k` at the vertex `i` are nonnegative, so are the transition probabilities
from `i`. -/
theorem transitionMatrix_nonneg {W : Matrix V V ℝ} {i : V} (hW : ∀ k, 0 ≤ W i k) (j : V) :
    0 ≤ transitionMatrix W i j := by
  rw [transitionMatrix_apply]
  exact div_nonneg (hW j) (degree_nonneg hW)

/-- The row of the transition matrix at a vertex of nonzero degree sums to `1`. -/
theorem sum_transitionMatrix {W : Matrix V V ℝ} {i : V} (h : degree W i ≠ 0) :
    ∑ j, transitionMatrix W i j = 1 := by
  simp only [transitionMatrix_apply, ← sum_div]
  rw [← degree_def, div_self h]

/-- With nonnegative weights and positive degrees, the transition matrix is row-stochastic. -/
theorem transitionMatrix_mem_rowStochastic {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (hdeg : ∀ i, 0 < degree W i) : transitionMatrix W ∈ rowStochastic ℝ V :=
  mem_rowStochastic_iff_sum.2
    ⟨fun i ↦ transitionMatrix_nonneg (hW i), fun i ↦ sum_transitionMatrix (hdeg i).ne'⟩

/-- **Detailed balance**: in a weighted graph the flow `πᵢ Pᵢⱼ` equals the flow `πⱼ Pⱼᵢ`. Vertices
of degree `0` are allowed. -/
theorem hasDetailedBalance_transitionMatrix {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    (transitionMatrix W).HasDetailedBalance (stationary W) := by
  have key (i j : V) : stationary W i * transitionMatrix W i j = W i j / graphVolume W univ := by
    rw [stationary_def, transitionMatrix_apply]
    rcases eq_or_ne (degree W i) 0 with h | h
    · simp [h, apply_eq_zero_of_degree_eq_zero (hW.nonneg i) h]
    · field_simp
  exact hasDetailedBalance_iff.2 fun i j ↦ by rw [key, key, hW.apply_comm]

/-- The stationary law of a weighted graph is invariant under the walk: `π P = π`. Vertices of
degree `0` are allowed. -/
theorem stationary_vecMul_transitionMatrix {W : Matrix V V ℝ} (hW : IsWeightedGraph W) :
    stationary W ᵥ* transitionMatrix W = stationary W := by
  ext j
  simp only [vecMul, dotProduct,
    hasDetailedBalance_iff.1 (hasDetailedBalance_transitionMatrix hW) _ j, ← mul_sum]
  rcases eq_or_ne (degree W j) 0 with h | h
  · simp [stationary_def, h]
  · rw [sum_transitionMatrix h, mul_one]

/-- **Spectral expansion of the random walk.** The transition matrix `P` of a weighted graph with
positive degrees has eigenfunctions `ψⱼ`, indexed by the vertices and orthonormal for the weights
`π`, whose eigenvalues `λⱼ` lie in `[-1, 1]`, and `P x z = ∑ⱼ λⱼ ψⱼ(x) π(z) ψⱼ(z)`. -/
theorem exists_eigenbasis_transitionMatrix {W : Matrix V V ℝ} (hW : IsWeightedGraph W)
    (hdeg : ∀ i, 0 < degree W i) :
    ∃ (lam : V → ℝ) (ψ : V → V → ℝ),
      (∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j) ∧
      (∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0) ∧
      (∀ j, |lam j| ≤ 1) ∧
      (∀ x z, transitionMatrix W x z = ∑ j, lam j * ψ j x * (stationary W z * ψ j z)) := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact ⟨0, 0, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  let _ : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  let N : ElectricalNetwork V := ⟨W, hW.apply_comm, hW.nonneg⟩
  have hw (x : V) : N.weight x = degree W x := (N.weight_eq_sum x).trans (degree_def W x).symm
  have ht : N.totalWeight = graphVolume W univ := by
    rw [N.totalWeight_def, graphVolume_def]
    exact sum_congr rfl fun x _ ↦ hw x
  have hpos : 0 < graphVolume W univ :=
    graphVolume_def W univ ▸ sum_pos (fun j _ ↦ hdeg j) univ_nonempty
  have := N.isProbabilityMeasure_stationaryMeasure (ht ▸ hpos)
  have hπ (x : V) : N.stationaryMeasure.real {x} = stationary W x := by
    rw [MeasureTheory.measureReal_def, N.stationaryMeasure_singleton, hw, ht, ← stationary_def,
      ENNReal.toReal_ofReal (stationary_nonneg (fun i ↦ (hdeg i).le) x)]
  have hP (x y : V) : (N.walk x).real {y} = transitionMatrix W x y := by
    rw [MeasureTheory.measureReal_def, N.toReal_walk_apply_singleton (hw x ▸ hdeg x), hw,
      transitionMatrix_apply]
  have hP' : N.walk.transitionMatrix = transitionMatrix W := by
    ext x y
    rw [ProbabilityTheory.Kernel.transitionMatrix_apply, hP]
  obtain ⟨lam, ψ, hlam, horth, heig, hexp, -⟩ :=
    ProbabilityTheory.Kernel.exists_orthonormal_eigenbasis N.walk N.stationaryMeasure
      N.isReversible_walk fun x ↦ by
        rw [N.stationaryMeasure_singleton, hw, ht, ← stationary_def]
        exact ENNReal.ofReal_pos.2 (stationary_pos hdeg x)
  refine ⟨lam, ψ, fun j ↦ hP' ▸ heig j, fun j l ↦ ?_, fun j ↦ abs_le.2 (hlam j), fun x z ↦ ?_⟩
  · rw [← horth j l]
    exact sum_congr rfl fun z _ ↦ by rw [hπ]; ring
  · have h := hexp 1 x z
    rw [pow_one, hP, hπ, mul_sum] at h
    rw [h]
    exact sum_congr rfl fun j _ ↦ by rw [pow_one]; ring

end TauCeti.WeightedGraph
