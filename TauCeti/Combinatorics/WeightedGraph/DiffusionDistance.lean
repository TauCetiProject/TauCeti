/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Combinatorics.WeightedGraph.RandomWalk
import TauCeti.LinearAlgebra.Matrix.Biorthogonal

/-!
# Diffusion distances and diffusion maps

Let `P` be the transition matrix of the random walk on a weighted graph and `π = d / vol V` its
stationary law. The squared diffusion distance at time `t` compares the laws of the walk started
at two vertices, `D_t(x, y)² = ∑_z (Pᵗ x z - Pᵗ y z)² / π(z)`. For eigenfunctions `ψⱼ` of `P`,
as many as there are vertices and orthonormal for the weights `π`, with eigenvalues `λⱼ`, it is
`∑ⱼ λⱼ^{2t} (ψⱼ(x) - ψⱼ(y))²`. So the diffusion map `x ↦ (λⱼᵗ ψⱼ(x))ⱼ` carries the diffusion
distance to the Euclidean distance.

## Main definitions

* `TauCeti.WeightedGraph.diffusionDistSq W t x y`: the squared diffusion distance.
* `TauCeti.WeightedGraph.diffusionMap lam ψ t`: the diffusion map of a family of functions `ψ`
  with weights `lam`.

## Main results

* `TauCeti.WeightedGraph.diffusionDistSq_time_zero`: at time `0` the squared distance between
  distinct vertices is `1 / π(x) + 1 / π(y)`.
* `TauCeti.WeightedGraph.transitionMatrix_pow_apply_eq_sum`: the expansion of `Pᵗ` in an
  orthonormal family of eigenfunctions.
* `TauCeti.WeightedGraph.diffusionDistSq_eq_sum`: the squared diffusion distance in terms of the
  eigenfunctions, for every such family.
* `TauCeti.WeightedGraph.dist_diffusionMap_sq`: the Euclidean distance of the diffusion map is the
  diffusion distance.
* `TauCeti.WeightedGraph.diffusionDistSq_eq`: for a weighted graph with positive degrees, a family
  of eigenfunctions exists and the formula holds for each one.

## Implementation notes

The formula needs neither symmetric weights nor positive degrees. A family of functions that is
orthonormal for the weights `π` and has as many members as there are vertices exists only if `π`
vanishes nowhere, and it is then complete, which is all that the proof uses. Symmetry and positive
degrees give the existence of the family.

## References

* R. R. Coifman and S. Lafon, *Diffusion maps*, Applied and Computational Harmonic Analysis 21
  (2006), 5–30.
* B. Nadler, S. Lafon, R. R. Coifman and I. G. Kevrekidis, *Diffusion maps, spectral clustering
  and eigenfunctions of Fokker–Planck operators*, Advances in Neural Information Processing
  Systems 18, 2005, arXiv:math/0506090, §2.
* J. Wang, *Geometric Structure of High-Dimensional Data and Dimensionality Reduction*, Springer,
  2012, Definition 14.3 and Lemma 14.1.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}

/-! ### The diffusion distance -/

/-- The squared diffusion distance at time `t`: the squared distance between the laws of the walk
at time `t` started at `x` and at `y`, in `L²(1 / π)`. A vertex of mass `0` does not contribute. -/
noncomputable def diffusionDistSq (W : Matrix V V ℝ) (t : ℕ) (x y : V) : ℝ :=
  ∑ z, ((transitionMatrix W ^ t) x z - (transitionMatrix W ^ t) y z) ^ 2 / stationary W z

/-- The defining formula of the squared diffusion distance. -/
theorem diffusionDistSq_def (W : Matrix V V ℝ) (t : ℕ) (x y : V) :
    diffusionDistSq W t x y =
      ∑ z, ((transitionMatrix W ^ t) x z - (transitionMatrix W ^ t) y z) ^ 2 / stationary W z :=
  (rfl)

/-- The squared diffusion distance from a vertex to itself is `0`. -/
@[simp] theorem diffusionDistSq_self (W : Matrix V V ℝ) (t : ℕ) (x : V) :
    diffusionDistSq W t x x = 0 := by
  simp [diffusionDistSq_def]

/-- The squared diffusion distance is symmetric. -/
theorem diffusionDistSq_comm (W : Matrix V V ℝ) (t : ℕ) (x y : V) :
    diffusionDistSq W t x y = diffusionDistSq W t y x := by
  simp only [diffusionDistSq_def]
  exact sum_congr rfl fun z _ ↦ by rw [sub_sq_comm]

/-- With nonnegative degrees, the squared diffusion distance is nonnegative. -/
theorem diffusionDistSq_nonneg (hdeg : ∀ i, 0 ≤ degree W i) (t : ℕ) (x y : V) :
    0 ≤ diffusionDistSq W t x y :=
  sum_nonneg fun z _ ↦ div_nonneg (sq_nonneg _) (stationary_nonneg hdeg z)

/-- At time `0` the squared diffusion distance between distinct vertices is
`1 / π(x) + 1 / π(y)`. -/
theorem diffusionDistSq_time_zero (W : Matrix V V ℝ) {x y : V} (hxy : x ≠ y) :
    diffusionDistSq W 0 x y = (stationary W x)⁻¹ + (stationary W y)⁻¹ := by
  rw [diffusionDistSq_def, ← sum_subset (subset_univ {x, y}), sum_pair hxy]
  · simp [hxy, hxy.symm]
  · intro z _ hz
    simp only [mem_insert, mem_singleton, not_or] at hz
    simp [one_apply_ne (Ne.symm hz.1), one_apply_ne (Ne.symm hz.2)]

/-! ### Expansion in eigenfunctions -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {lam : ι → ℝ} {ψ : ι → V → ℝ}

/-- A family of functions with as many members as there are vertices that is orthonormal for the
stationary law is complete. -/
private theorem sum_mul_stationary_mul_eq_ite (hι : Fintype.card ι = Fintype.card V)
    (horth : ∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0) (w z : V) :
    ∑ j, ψ j w * (stationary W z * ψ j z) = if w = z then 1 else 0 :=
  (sum_mul_eq_ite_iff_of_card_eq hι (φ := ψ) (ψ := fun j z ↦ stationary W z * ψ j z)).1
    (fun j l ↦ by
      rw [← horth j l]
      exact sum_congr rfl fun z _ ↦ by ring) w z

/-- **Expansion of the walk at time `t`.** Let `ψⱼ` be eigenfunctions of the transition matrix `P`,
as many as there are vertices and orthonormal for the weights `π`, with eigenvalues `λⱼ`. Then
`Pᵗ x z = ∑ⱼ λⱼᵗ ψⱼ(x) π(z) ψⱼ(z)`. -/
theorem transitionMatrix_pow_apply_eq_sum (hι : Fintype.card ι = Fintype.card V)
    (heig : ∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j)
    (horth : ∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0)
    (t : ℕ) (x z : V) :
    (transitionMatrix W ^ t) x z = ∑ j, lam j ^ t * ψ j x * (stationary W z * ψ j z) :=
  pow_apply_eq_sum_of_mulVec_eq_smul heig (sum_mul_stationary_mul_eq_ite hι horth) t x z

/-- **The diffusion distance in eigenfunctions.** For every family `ψⱼ` of eigenfunctions of the
transition matrix, as many as there are vertices and orthonormal for the weights `π`, with
eigenvalues `λⱼ`, the squared diffusion distance is `∑ⱼ λⱼ^{2t} (ψⱼ(x) - ψⱼ(y))²`. -/
theorem diffusionDistSq_eq_sum (hι : Fintype.card ι = Fintype.card V)
    (heig : ∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j)
    (horth : ∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0)
    (t : ℕ) (x y : V) :
    diffusionDistSq W t x y = ∑ j, lam j ^ (2 * t) * (ψ j x - ψ j y) ^ 2 := by
  set c : ι → ℝ := fun j ↦ lam j ^ t * (ψ j x - ψ j y) with hc
  have hπ (z : V) : stationary W z ≠ 0 := fun h ↦ by
    simpa [h] using sum_mul_stationary_mul_eq_ite hι horth z z
  have hdiff (z : V) : (transitionMatrix W ^ t) x z - (transitionMatrix W ^ t) y z =
      stationary W z * ∑ j, c j * ψ j z := by
    rw [transitionMatrix_pow_apply_eq_sum hι heig horth,
      transitionMatrix_pow_apply_eq_sum hι heig horth, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [hc]; ring
  calc diffusionDistSq W t x y
      = ∑ z, stationary W z * ((∑ j, c j * ψ j z) * ∑ l, c l * ψ l z) := by
        rw [diffusionDistSq_def]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [hdiff]
        field_simp [hπ z]
    _ = ∑ j, ∑ l, c j * c l * ∑ z, stationary W z * ψ j z * ψ l z := by
        simp only [sum_mul_sum]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun l _ ↦ sum_congr rfl fun z _ ↦ by ring
    _ = _ := by
        simp only [horth, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
        exact sum_congr rfl fun j _ ↦ by rw [hc]; ring

/-! ### The diffusion map -/

/-- The diffusion map `x ↦ (λⱼᵗ ψⱼ(x))ⱼ` at time `t` of the functions `ψⱼ` with weights `λⱼ`. The
family may be any part of the eigenfunctions, which gives a truncated diffusion map. -/
noncomputable def diffusionMap (lam : ι → ℝ) (ψ : ι → V → ℝ) (t : ℕ) (x : V) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦ lam j ^ t * ψ j x

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
/-- The coordinates of the diffusion map are `λⱼᵗ ψⱼ(x)`. -/
@[simp] theorem diffusionMap_apply (lam : ι → ℝ) (ψ : ι → V → ℝ) (t : ℕ) (x : V) (j : ι) :
    diffusionMap lam ψ t x j = lam j ^ t * ψ j x := (rfl)

/-- **The diffusion map carries the diffusion distance to the Euclidean distance**, for every
orthonormal family of eigenfunctions of the transition matrix with as many members as there are
vertices. -/
theorem dist_diffusionMap_sq (hι : Fintype.card ι = Fintype.card V)
    (heig : ∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j)
    (horth : ∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0)
    (t : ℕ) (x y : V) :
    dist (diffusionMap lam ψ t x) (diffusionMap lam ψ t y) ^ 2 = diffusionDistSq W t x y := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
    diffusionDistSq_eq_sum hι heig horth]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.dist_eq, sq_abs, diffusionMap_apply, diffusionMap_apply]
  ring

/-- **Spectral form of the diffusion distance.** The transition matrix of a weighted graph with
positive degrees has eigenfunctions, indexed by the vertices and orthonormal for the weights `π`,
with eigenvalues in `[-1, 1]` and the corresponding spectral expansion; and for every such family
the squared diffusion distance is `∑ⱼ λⱼ^{2t} (ψⱼ(x) - ψⱼ(y))²`. -/
theorem diffusionDistSq_eq (hW : IsWeightedGraph W) (hdeg : ∀ i, 0 < degree W i) :
    (∃ (lam : V → ℝ) (ψ : V → V → ℝ),
      (∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j) ∧
      (∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0) ∧
      (∀ j, |lam j| ≤ 1) ∧
      (∀ x z, transitionMatrix W x z = ∑ j, lam j * ψ j x * (stationary W z * ψ j z))) ∧
    (∀ (lam : V → ℝ) (ψ : V → V → ℝ),
      (∀ j, transitionMatrix W *ᵥ ψ j = lam j • ψ j) →
      (∀ j l, ∑ z, stationary W z * ψ j z * ψ l z = if j = l then 1 else 0) →
      ∀ (t : ℕ) (x y : V),
        diffusionDistSq W t x y = ∑ j, lam j ^ (2 * t) * (ψ j x - ψ j y) ^ 2) :=
  ⟨exists_eigenbasis_transitionMatrix hW hdeg, fun _ _ ↦ diffusionDistSq_eq_sum rfl⟩

end TauCeti.WeightedGraph
