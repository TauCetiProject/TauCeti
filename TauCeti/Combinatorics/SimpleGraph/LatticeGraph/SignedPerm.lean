/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import TauCeti.Data.Pi.Interval
public import TauCeti.LinearAlgebra.Monomial

/-!
# Signed permutations of the hypercubic lattice

A signed permutation of the coordinates of `ℤ^d` is the monomial equivalence
`TauCeti.monomialEquiv ε σ` attached to signs `ε : Fin d → ℤˣ` and a permutation `σ` of the
coordinates. It permutes the absolute values of the coordinates, so it preserves the boxes
`[-R, R]^d` and the nearest-neighbour graph.

## Main results

* `TauCeti.abs_monomialEquiv_apply`: the absolute values of the coordinates are permuted.
* `TauCeti.monomialEquiv_mem_Icc_neg_natCast_iff`: signed permutations preserve the boxes
  `[-R, R]^d`.
* `TauCeti.latticeGraph_adj_monomialEquiv_iff`: signed permutations are automorphisms of the
  lattice `ℤ^d`.
-/

public section

open Finset

namespace TauCeti

variable {ι κ : Type*}

/-- A signed relabelling of integer coordinates relabels their absolute values. -/
theorem abs_monomialEquiv_apply (ε : ι → ℤˣ) (σ : ι ≃ κ) (x : ι → ℤ) (j : κ) :
    |monomialEquiv ε σ x j| = |x (σ.symm j)| := by
  rw [monomialEquiv_apply, abs_mul, Int.isUnit_iff_abs_eq.mp (ε _).isUnit, one_mul]

/-- A signed relabelling of integer coordinates preserves the boxes `[-R, R]^ι`. -/
theorem monomialEquiv_mem_Icc_neg_natCast_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (ε : ι → ℤˣ) (σ : ι ≃ κ) (R : ℕ) (x : ι → ℤ) :
    monomialEquiv ε σ x ∈ Icc (-(R : κ → ℤ)) R ↔ x ∈ Icc (-(R : ι → ℤ)) R := by
  simp only [mem_Icc_neg_iff_forall_abs_le, Pi.natCast_apply, abs_monomialEquiv_apply]
  exact σ.symm.forall_congr_right (q := fun i ↦ |x i| ≤ R)

/-- A signed permutation of the coordinates preserves adjacency in the lattice `ℤ^d`. -/
theorem latticeGraph_adj_monomialEquiv_iff {d : ℕ} (ε : Fin d → ℤˣ) (σ : Equiv.Perm (Fin d))
    (x y : Fin d → ℤ) :
    (latticeGraph d).Adj (monomialEquiv ε σ x) (monomialEquiv ε σ y) ↔
      (latticeGraph d).Adj x y := by
  simp only [latticeGraph_adj, ← Pi.sub_apply, ← map_sub, abs_monomialEquiv_apply]
  rw [Equiv.sum_comp σ.symm fun i ↦ |(x - y) i|]

end TauCeti
