/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Basic

import TauCeti.Analysis.Complex.RiemannSurface.Branch.FiberCount
import TauCeti.Data.Set.Card

/-!
# Marked-fibre counting for analytic Belyi pairs

Counts the points of `P.X` over `{0, 1, ∞}` in terms of the degree, the ramification degree,
and the three individual fibres over `0`, `1` and `∞`.

## Main results

* `TauCeti.AnalyticBelyiPair.ncard_preimage_marked_add_ramificationDegree_β`:
  `(P.β ⁻¹' marked).ncard + ramificationDegree P.β = 3 * degree P.β`.
* `TauCeti.AnalyticBelyiPair.ncard_preimage_marked`: splits `(P.β ⁻¹' marked).ncard` into the
  fibres over `0`, `1` and `∞`.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, LMSST 79, Cambridge University Press, 2012, §§2.7 and 4.3.
-/

public section

namespace TauCeti.AnalyticBelyiPair

open OnePoint RiemannSurface ThricePuncturedSphere

universe u

/-- Over `marked`, `(P.β ⁻¹' marked).ncard + ramificationDegree P.β = 3 * degree P.β`. -/
theorem ncard_preimage_marked_add_ramificationDegree_β (P : AnalyticBelyiPair.{u}) :
    (P.β ⁻¹' marked).ncard + ramificationDegree P.β = 3 * degree P.β := by
  rw [P.β.ncard_preimage_add_ramificationDegree finite_marked P.branchValues_subset,
    ncard_marked, mul_comm]

/-- The preimage of `marked` splits into the three disjoint fibres over `0`, `1` and `∞`. -/
theorem ncard_preimage_marked (P : AnalyticBelyiPair.{u}) :
    (P.β ⁻¹' marked).ncard = (P.β ⁻¹' {((0 : ℂ) : OnePoint ℂ)}).ncard +
      (P.β ⁻¹' {((1 : ℂ) : OnePoint ℂ)}).ncard + (P.β ⁻¹' {(∞ : OnePoint ℂ)}).ncard := by
  classical
  have hfin : finite_marked.toFinset =
      {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} := by
    ext
    simp [mem_marked]
  rw [Set.ncard_preimage_eq_sum_ncard_preimage_singleton P.β finite_marked
      fun y _ ↦ P.β.finite_fiber y,
    hfin, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    add_assoc]

end TauCeti.AnalyticBelyiPair
