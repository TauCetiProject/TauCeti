/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.BeckFiala
public import TauCeti.Combinatorics.Discrepancy.Hereditary

/-!
# Restrictions of a family of sets and hereditary discrepancy

Restricting the columns of the incidence matrix of a family `S : ι → Finset V` to a finite set `J`
of points gives the incidence matrix of the family of the intersections `S i ∩ J`. So the
hereditary discrepancy of the incidence matrix is the supremum of the discrepancies of these
restricted families.

A point of `J` lies in as many of the sets `S i ∩ J` as of the sets `S i`, so a bound for the
discrepancy that depends only on the degrees of the points holds for every restriction. For the
Beck–Fiala theorem this gives the bound `2t - 1` for the hereditary discrepancy of a finite family
in which every point lies in at most `t ≥ 1` sets.

## Main results

* `TauCeti.discrepancy_submatrix_incidenceMatrix`: a column submatrix of the incidence matrix has
  the discrepancy of the restricted family.
* `TauCeti.hereditaryDiscrepancy_incidenceMatrix`: the hereditary discrepancy of the incidence
  matrix is `⨆ J, setSystemDisc fun i ↦ S i ∩ J`.
* `TauCeti.hereditaryDiscrepancy_incidenceMatrix_le_two_mul_sub_one`: the Beck–Fiala theorem for
  hereditary discrepancy.

## References

* J. Beck and T. Fiala, *"Integer-making" theorems*, Discrete Appl. Math. 3 (1981), 1–8.
* L. Lovász, J. Spencer and K. Vesztergombi, *Discrepancy of set-systems and matrices*,
  European J. Combin. 7 (1986), 151–160.
* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), Theorem 2.2.
-/

public section

namespace TauCeti

open Finset

variable {ι V : Type*} [DecidableEq V]

/-- The columns of the incidence matrix of a family of sets at the points of `J` form a matrix whose
discrepancy is that of the restricted family `S i ∩ J`. -/
theorem discrepancy_submatrix_incidenceMatrix (S : ι → Finset V) (J : Finset V) :
    ((incidenceMatrix S).submatrix id ((↑) : J → V)).discrepancy =
      setSystemDisc fun i ↦ S i ∩ J := by
  rw [← setSystemDisc_subtype, setSystemDisc_eq_discrepancy]
  congr 1
  ext i v
  simp

/-- The hereditary discrepancy of the incidence matrix of a family of sets is the supremum, over the
finite sets `J` of points, of the discrepancy of the restricted family `S i ∩ J`. -/
theorem hereditaryDiscrepancy_incidenceMatrix (S : ι → Finset V) :
    (incidenceMatrix S).hereditaryDiscrepancy =
      ⨆ J : Finset V, setSystemDisc fun i ↦ S i ∩ J := by
  simp only [Matrix.hereditaryDiscrepancy_def, discrepancy_submatrix_incidenceMatrix]

/-- For a family of sets on finitely many points, the discrepancy of every restriction `S i ∩ J` is
at most the hereditary discrepancy of the incidence matrix. -/
theorem setSystemDisc_inter_le_hereditaryDiscrepancy_incidenceMatrix [Finite V]
    (S : ι → Finset V) (J : Finset V) :
    setSystemDisc (fun i ↦ S i ∩ J) ≤ (incidenceMatrix S).hereditaryDiscrepancy := by
  rw [← discrepancy_submatrix_incidenceMatrix]
  exact (incidenceMatrix S).discrepancy_submatrix_le_hereditaryDiscrepancy J

/-- **The Beck–Fiala theorem for hereditary discrepancy**: if every point lies in at most `t ≥ 1`
sets of a finite family, then the hereditary discrepancy of the incidence matrix of the family is at
most `2t - 1`. The type of points may be infinite. -/
theorem hereditaryDiscrepancy_incidenceMatrix_le_two_mul_sub_one [Finite ι] (S : ι → Finset V)
    (t : ℕ) (ht : 1 ≤ t) (hdeg : ∀ v, Nat.card {i // v ∈ S i} ≤ t) :
    (incidenceMatrix S).hereditaryDiscrepancy ≤ 2 * t - 1 := by
  have ht' : (1 : ℝ) ≤ t := mod_cast ht
  rw [hereditaryDiscrepancy_incidenceMatrix]
  refine Real.iSup_le (fun J ↦ ?_) (by linarith)
  rw [← setSystemDisc_subtype]
  exact setSystemDisc_le_two_mul_sub_one _ t ht fun v ↦ by
    simpa only [mem_subtype] using hdeg v

end TauCeti
