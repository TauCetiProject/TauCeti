/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.BranchedCover

import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Set.Restrict

/-!
# Fibre counts for branched covers of surfaces

At an unmarked value, the weighted fibre count is the number of points in the corresponding
fibre of the covering. Over a finite set of values with common weighted fibre count `d`, the
number of preimages plus the sum of their local degree defects is `d` times the number of values.

The finite-set formula adapts the
[weighted fibre calculation for holomorphic maps](https://github.com/TauCetiProject/TauCeti/blob/6b499472c3d0a85cfd01265ba898e62e04b82f77/TauCeti/Analysis/Complex/RiemannSurface/Ramification.lean#L246-L274)
(Apache 2.0) to topological exponents and integer subtraction. Forster's *Lectures on Riemann
Surfaces*, §17, and Miranda's *Algebraic Curves and Riemann Surfaces*, Chapter II §4, give
the classical Riemann–Hurwitz formula.
-/

public section

open Set

namespace TauCeti.IsBranchedCover

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {p : X → Y} {B : Finset Y} {e : X → ℕ} {d : ℕ}

/-- The fibre of the covering at an unmarked value `y` has `d` points when the weighted fibre
count at `y` is `d`. -/
theorem natCard_fiber_covering_off_branch (hp : IsBranchedCover p B e) (y : ↥(B : Set Y)ᶜ)
    (hd : ∑ x ∈ (hp.finite_fibers y.val).toFinset, e x = d) :
    Nat.card ↥(((B : Set Y)ᶜ).restrictPreimage p ⁻¹' {y}) = d := by
  rw [Nat.card_coe_set_eq, ncard_preimage_restrictPreimage, image_singleton,
    ← hp.sum_eq_ncard y.property, hd]

/-- If the weighted fibre count is `d` at every point of a finite set of values, the number
of points over that set plus the sum of their local degree defects is `d` times the number of
values. -/
theorem ncard_preimage_add_finsum_localDegree_sub_one (hp : IsBranchedCover p B e)
    {S : Set Y} (hS : S.Finite) (hd : ∀ y ∈ S, ∑ x ∈ (hp.finite_fibers y).toFinset, e x = d) :
    ((p ⁻¹' S).ncard : ℤ) + ∑ᶠ x ∈ p ⁻¹' S, ((e x : ℤ) - 1) = (d : ℤ) * S.ncard := by
  have hpre : (p ⁻¹' S).Finite := hS.preimage' fun y _ ↦ hp.finite_fibers y
  have hsum (y : Y) (hy : y ∈ S) : ∑ᶠ x ∈ p ⁻¹' {y}, (e x : ℤ) = d := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hp.finite_fibers y), ← Nat.cast_sum, hd y hy]
  rw [finsum_mem_sub_distrib _ _ hpre, ← finsum_mem_fiberwise p S _ (hpre.inter_of_left _)]
  rw [finsum_mem_congr (g := fun _ ↦ (d : ℤ)) rfl hsum]
  simp_rw [finsum_mem_const, nsmul_eq_mul, mul_one]
  rw [add_comm ((p ⁻¹' S).ncard : ℤ), sub_add_cancel, mul_comm]

end TauCeti.IsBranchedCover
