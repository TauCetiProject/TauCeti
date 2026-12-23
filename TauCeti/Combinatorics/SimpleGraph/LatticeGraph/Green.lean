/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Pi.Interval
public import TauCeti.Analysis.Fourier.LatticeGreen
public import TauCeti.Combinatorics.SimpleGraph.DirichletGreen
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Dirichlet Green functions of the lattice `ℤ^d` converge

Let `d ≥ 1` and `m ≥ 0`. For a finite set `S ⊆ ℤ^d`, the Dirichlet Green function `G_S(x, y)`
(`SimpleGraph.dirichletGreen` for the nearest-neighbour graph) is the inverse matrix of
`m - Δ_S`, where `-Δ_S = 2d - A_S` is the Dirichlet Laplacian of `S` and `A_S` the adjacency matrix
of `S`. It is non-decreasing in `S`. This file shows that for `m > 0`, or `m = 0` and `d ≥ 3`, it
converges as `S` increases to `ℤ^d` to the Green function of the lattice Laplacian,

`G_m (x - y) = (2π)^{-d} ∫_{[-π,π]^d} e^{i p·(x - y)} / (E p + m) dp`

(`TauCeti.latticeGreen`). In particular it converges along the boxes `[-R, R]^d`.

The limit is identified by uniqueness, not by an expansion: `x ↦ G_m (x - y)` tends to `0` at
infinity and solves `(m - Δ) G = δ_y`, which by the minimum principle has one decaying solution.

## Main declarations

* `TauCeti.eq_latticeGreen_of_tendsto_cofinite`: `G_m` is the only decaying solution of
  `(m - Δ) H = δ₀`.
* `TauCeti.dirichletGreen_latticeGraph_le`: `G_S(x, y) ≤ G_m (x - y)`.
* `TauCeti.tendsto_dirichletGreen_latticeGraph` and
  `TauCeti.tendsto_dirichletGreen_latticeGraph_box`: convergence along all finite sets, and along
  boxes.

## References

* J. Fröhlich, *On the triviality of λφ⁴_d theories and the approach to the critical point in
  d ≥ 4 dimensions*, Nucl. Phys. B 200 (1982), the free lattice field.
-/

public section

open Filter Topology Finset SimpleGraph

namespace TauCeti

variable {d : ℕ} {m : ℝ}

/-- The equation of the lattice Green function `x ↦ G_m (x - y)`, in terms of the nearest-neighbour
graph. -/
private theorem latticeGreen_sub_eq (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d) (x y : Fin d → ℤ) :
    ((latticeGraph d).degree x + m) * latticeGreen m (x - y) -
      ∑ z ∈ (latticeGraph d).neighborFinset x, latticeGreen m (z - y) =
        if x = y then 1 else 0 := by
  have := latticeGreen_eq hm h (x - y)
  rw [sum_neighborFinset_latticeGraph, latticeGraph_degree]
  simpa [add_sub_right_comm, sub_right_comm, sub_eq_zero] using this

private theorem tendsto_latticeGreen_sub_cofinite (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d)
    (y : Fin d → ℤ) : Tendsto (fun x ↦ latticeGreen m (x - y)) cofinite (𝓝 0) :=
  (tendsto_latticeGreen_cofinite hm h).comp (sub_left_injective (b := y)).tendsto_cofinite

variable [NeZero d]

/-- **Uniqueness of the lattice Green function.** For `m > 0`, or `m = 0` and `d ≥ 3`, a
function `H` on `ℤ^d` that tends to `0` at infinity and satisfies `(m - Δ) H = δ₀` is `G_m`. -/
theorem eq_latticeGreen_of_tendsto_cofinite (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d)
    {H : (Fin d → ℤ) → ℝ} (hlim : Tendsto H cofinite (𝓝 0))
    (hH : ∀ x, (2 * d + m) * H x - ∑ i, (H (x + Pi.single i 1) + H (x - Pi.single i 1)) =
      if x = 0 then 1 else 0) : H = latticeGreen m :=
  eq_of_sum_neighborFinset_eq (connected_latticeGraph (d := d)) hm hlim
    (tendsto_latticeGreen_cofinite hm h) fun x ↦ by
      simpa [sum_neighborFinset_latticeGraph] using (hH x).trans (latticeGreen_eq hm h x).symm

/-- The lattice Green function is nonnegative. -/
theorem latticeGreen_nonneg (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d) (x : Fin d → ℤ) :
    0 ≤ latticeGreen m x := by
  refine nonneg_of_sum_neighborFinset_le (connected_latticeGraph (d := d)) hm (S := Set.univ)
    (tendsto_latticeGreen_cofinite hm h) (fun z _ ↦ ?_) (by simp) x
  have h₁ := latticeGreen_sub_eq hm h z 0
  have h₂ : (0 : ℝ) ≤ if z = 0 then 1 else 0 := by split_ifs <;> simp
  simp only [sub_zero] at h₁
  linarith

/-- The Dirichlet Green function of a finite subset of `ℤ^d` is at most the lattice Green
function. -/
theorem dirichletGreen_latticeGraph_le (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d)
    (S : Finset (Fin d → ℤ)) (x y : Fin d → ℤ) :
    (latticeGraph d).dirichletGreen S m x y ≤ latticeGreen m (x - y) :=
  dirichletGreen_le_of_le connected_latticeGraph hm (H := fun x ↦ latticeGreen m (x - y))
    (fun _ ↦ latticeGreen_nonneg hm h _) (tendsto_latticeGreen_sub_cofinite hm h y)
    (fun z _ ↦ (latticeGreen_sub_eq hm h z y).ge) x

/-- **Convergence of the Dirichlet Green functions of `ℤ^d`.** For `m > 0`, or `m = 0` and `d ≥ 3`,
`G_S(x, y)` converges to `G_m (x - y)` as the finite set `S` increases to `ℤ^d`. -/
theorem tendsto_dirichletGreen_latticeGraph (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d)
    (x y : Fin d → ℤ) : Tendsto (fun S ↦ (latticeGraph d).dirichletGreen S m x y) atTop
      (𝓝 (latticeGreen m (x - y))) :=
  tendsto_dirichletGreen connected_latticeGraph hm (H := fun x ↦ latticeGreen m (x - y))
    (tendsto_latticeGreen_sub_cofinite hm h y) (fun z ↦ latticeGreen_sub_eq hm h z y) x

omit [NeZero d] in
/-- The boxes `[-R, R]^d` increase to `ℤ^d`. -/
theorem tendsto_Icc_neg_natCast_atTop :
    Tendsto (fun R : ℕ ↦ Icc (-(R : Fin d → ℤ)) R) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun R T hRT ↦ ?_) fun x ↦
    ⟨∑ j, (x j).natAbs, mem_Icc.2 ?_⟩
  · have h : (R : Fin d → ℤ) ≤ T := fun j ↦ by simpa using hRT
    exact Icc_subset_Icc (neg_le_neg h) h
  · have hj (j : Fin d) : |x j| ≤ ((∑ i, (x i).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast single_le_sum (f := fun i ↦ (x i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ j)
    exact ⟨fun j ↦ (abs_le.1 (hj j)).1, fun j ↦ (abs_le.1 (hj j)).2⟩

/-- **Convergence along boxes.** For `m > 0`, or `m = 0` and `d ≥ 3`, the Dirichlet Green functions
of the boxes `[-R, R]^d` converge to `G_m (x - y)`. -/
theorem tendsto_dirichletGreen_latticeGraph_box (hm : 0 ≤ m) (h : 0 < m ∨ 3 ≤ d)
    (x y : Fin d → ℤ) :
    Tendsto (fun R : ℕ ↦ (latticeGraph d).dirichletGreen (Icc (-(R : Fin d → ℤ)) R) m x y) atTop
      (𝓝 (latticeGreen m (x - y))) :=
  (tendsto_dirichletGreen_latticeGraph hm h x y).comp tendsto_Icc_neg_natCast_atTop

end TauCeti
