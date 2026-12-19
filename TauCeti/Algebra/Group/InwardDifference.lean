/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import TauCeti.Algebra.Group.BackwardDiff

/-!
# Inward mixed differences of lattice functions

For a function `a` on the lattice `ℤⁿ`, the inward difference in the coordinate `i` at `k` is
`a k - a (k - sgn(kᵢ) eᵢ)`: it compares the value at `k` with the value at the neighbour one step
closer to the coordinate hyperplane `kᵢ = 0`, and it vanishes when `kᵢ = 0`. The inward
differences in distinct coordinates commute; their composition over a set `A` of coordinates is
the mixed inward difference `inwardDifference a A k`, given by inclusion–exclusion over the
points `inwardPoint k J`, `J ⊆ A`, obtained by moving the coordinates in `J` one step toward zero.

Mixed inward differences, weighted by `|k|^|A|`, are the discrete analogue of the weighted mixed
derivatives `|ξ|^|A| ∂ᴬm(ξ)` in the Marcinkiewicz and Mihlin multiplier conditions: they are the
conditions on periodic Fourier multipliers that transfer to Euclidean ones through tensor hat
extensions.

## Main definitions

* `TauCeti.inwardPoint k J`: the lattice point `k` with its coordinates in `J` moved one step
  toward zero.
* `TauCeti.inwardDifference a A k`: the mixed inward difference of `a` in the coordinates of `A`.

## Main results

* `TauCeti.inwardDifference_insert`: adding a coordinate composes with one more inward
  difference.
* `TauCeti.inwardDifference_singleton`: in one coordinate it is the backward difference with
  step `sgn(kᵢ) eᵢ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.7.11.
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ} {E : Type*} [AddCommGroup E]

/-- The lattice point `k` with each coordinate in `J` moved one step toward zero. A zero
coordinate stays in place. -/
def inwardPoint (k : Fin n → ℤ) (J : Finset (Fin n)) : Fin n → ℤ :=
  fun i ↦ if i ∈ J then k i - (k i).sign else k i

@[simp]
theorem inwardPoint_apply (k : Fin n → ℤ) (J : Finset (Fin n)) (i : Fin n) :
    inwardPoint k J i = if i ∈ J then k i - (k i).sign else k i :=
  (rfl)

@[simp]
theorem inwardPoint_empty (k : Fin n → ℤ) : inwardPoint k ∅ = k := by
  funext i
  simp

theorem inwardPoint_singleton (k : Fin n → ℤ) (i : Fin n) :
    inwardPoint k {i} = k - Pi.single i (k i).sign := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- For `i ∉ J`, moving the coordinates in `insert i J` toward zero moves `i` first and then
the coordinates in `J`. -/
theorem inwardPoint_insert (k : Fin n → ℤ) {i : Fin n} {J : Finset (Fin n)} (hi : i ∉ J) :
    inwardPoint k (insert i J) = inwardPoint (inwardPoint k {i}) J := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [hj]

/-- The mixed inward difference `Δᴬa(k)` of a lattice function in the coordinates of `A`: the
composition over `i ∈ A` of the inward differences `a k - a (k - sgn(kᵢ) eᵢ)`, written by
inclusion–exclusion. -/
def inwardDifference (a : (Fin n → ℤ) → E) (A : Finset (Fin n)) (k : Fin n → ℤ) : E :=
  ∑ J ∈ A.powerset, (-1 : ℤ) ^ #J • a (inwardPoint k J)

theorem inwardDifference_def (a : (Fin n → ℤ) → E) (A : Finset (Fin n)) (k : Fin n → ℤ) :
    inwardDifference a A k = ∑ J ∈ A.powerset, (-1 : ℤ) ^ #J • a (inwardPoint k J) :=
  (rfl)

@[simp]
theorem inwardDifference_empty (a : (Fin n → ℤ) → E) (k : Fin n → ℤ) :
    inwardDifference a ∅ k = a k := by
  simp [inwardDifference_def]

/-- Adding a coordinate `i ∉ A` composes the mixed inward difference with the inward difference
in the coordinate `i`. -/
theorem inwardDifference_insert (a : (Fin n → ℤ) → E) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) (k : Fin n → ℤ) :
    inwardDifference a (insert i A) k =
      inwardDifference a A k - inwardDifference a A (inwardPoint k {i}) := by
  rw [inwardDifference_def, sum_powerset_insert hi, inwardDifference_def, inwardDifference_def,
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun J hJ ↦ ?_
  have hiJ : i ∉ J := fun h ↦ hi (mem_powerset.mp hJ h)
  rw [inwardPoint_insert k hiJ, card_insert_of_notMem hiJ, pow_succ, mul_neg_one, neg_smul]

/-- In a single coordinate `i`, the inward difference is the backward difference with step
`sgn(kᵢ) eᵢ`. -/
theorem inwardDifference_singleton (a : (Fin n → ℤ) → E) (i : Fin n) (k : Fin n → ℤ) :
    inwardDifference a {i} k = bwdDiff (Pi.single i (k i).sign) a k := by
  rw [← insert_empty, inwardDifference_insert a (notMem_empty i), inwardDifference_empty,
    inwardDifference_empty, inwardPoint_singleton, bwdDiff_apply]

end TauCeti
