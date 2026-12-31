/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.LinearAlgebra.Projectivization.AffineChart

/-!
# The first standard chart containing a projective point

Every point of `ℙ K (Fin n → K)`, for a division ring `K`, lies in a standard affine open
`Projectivization.affineOpen i`. The least such `i` is the index of the first nonzero homogeneous
coordinate of the point. Taking it as the index of a preferred chart singles out one standard chart
at every point without a choice.

## Main definitions

* `Projectivization.chartIndex p`: the least `i` such that `p` lies in the standard affine open
  of `i`.

## Main statements

* `Projectivization.mem_affineOpen_chartIndex`: a point lies in the affine open of its chart index.
* `Projectivization.chartIndex_le`: the chart index is at most every `i` whose affine open contains
  the point.
* `Projectivization.chartIndex_eq_iff`: the characterization of the chart index.
* `Projectivization.chartIndex_mk_eq_iff`: the chart index of `[v]` is `i` exactly when `v i` is the
  first nonzero entry of `v`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K : Type*} [DivisionRing K] {n : ℕ}

open scoped Classical in
/-- The chart index of a point of projective space: the first index `i` such that the point lies in
the standard affine open `Projectivization.affineOpen i`. -/
noncomputable def chartIndex (p : ℙ K (Fin n → K)) : Fin n :=
  Fin.find (fun i ↦ p ∈ affineOpen i) (exists_mem_affineOpen p)

open scoped Classical in
/-- The defining equation of `chartIndex` as a finite search. -/
theorem chartIndex_def (p : ℙ K (Fin n → K)) :
    p.chartIndex = Fin.find (fun i ↦ p ∈ affineOpen i) (exists_mem_affineOpen p) :=
  (rfl)

/-- The chart index of `p` is `i` exactly when `p` lies in the standard affine open of `i` and in
none of those with smaller index. -/
theorem chartIndex_eq_iff {p : ℙ K (Fin n → K)} {i : Fin n} :
    chartIndex p = i ↔ p ∈ affineOpen i ∧ ∀ j < i, p ∉ affineOpen j := by
  classical
  rw [chartIndex_def, Fin.find_eq_iff]

/-- A point lies in the standard affine open of its chart index. -/
@[simp]
theorem mem_affineOpen_chartIndex (p : ℙ K (Fin n → K)) : p ∈ affineOpen (chartIndex p) :=
  (chartIndex_eq_iff.mp rfl).1

/-- The chart index of a point is at most every index whose standard affine open contains it. -/
theorem chartIndex_le {p : ℙ K (Fin n → K)} {i : Fin n} (hi : p ∈ affineOpen i) :
    chartIndex p ≤ i :=
  not_lt.mp fun h ↦ (chartIndex_eq_iff.mp rfl).2 i h hi

/-- The chart index of `[v]` is `i` exactly when `v i` is the first nonzero entry of `v`. -/
theorem chartIndex_mk_eq_iff {v : Fin n → K} (hv : v ≠ 0) {i : Fin n} :
    chartIndex (mk K v hv) = i ↔ v i ≠ 0 ∧ ∀ j < i, v j = 0 := by
  simp [chartIndex_eq_iff]

end Projectivization
