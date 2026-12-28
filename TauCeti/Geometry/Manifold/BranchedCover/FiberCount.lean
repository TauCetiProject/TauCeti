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

The preimage of the marked values lies in the interior of the source. If the weighted fibre
count is constant, it is the number of sheets of the covering off the marked values. Over a
finite set of values, the sum of the local degree defects gives the difference between the
weighted and ordinary counts.

The finite-set formula adapts the
[weighted fibre calculation for holomorphic maps](https://github.com/TauCetiProject/TauCeti/blob/6b499472c3d0a85cfd01265ba898e62e04b82f77/TauCeti/Analysis/Complex/RiemannSurface/Ramification.lean#L246-L274)
(Apache 2.0) to topological exponents and integer subtraction. Forster's *Lectures on Riemann
Surfaces*, §17, and Miranda's *Algebraic Curves and Riemann Surfaces*, Chapter II §4, give
the classical Riemann–Hurwitz formula.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.IsBranchedCover

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {p : X → Y} {B : Finset Y} {e : X → ℕ} {d : ℕ}

/-- The preimage of the marked values lies in the interior of the source surface. -/
theorem preimage_subset_interior (hp : IsBranchedCover p B e) :
    p ⁻¹' (B : Set Y) ⊆ (𝓡∂ 2).interior X := by
  have h := preimage_mono (f := p) hp.branch_values_interior
  rwa [← ModelWithCorners.compl_boundary, preimage_compl, hp.preimage_boundary,
    ModelWithCorners.compl_boundary] at h

/-- If the weighted fibre count is constant with value `d`, each fibre of the covering off the
marked values has `d` points. -/
theorem natCard_fiber_covering_off_branch (hp : IsBranchedCover p B e)
    (hd : ∀ y, ∑ x ∈ (hp.finite_fibers y).toFinset, e x = d) (y : ↥(B : Set Y)ᶜ) :
    Nat.card ↥(((B : Set Y)ᶜ).restrictPreimage p ⁻¹' {y}) = d := by
  rw [Nat.card_coe_set_eq, ncard_preimage_restrictPreimage, image_singleton,
    ← hp.sum_eq_ncard y.property, hd]

/-- If the weighted fibre count is constant with value `d`, the number of points over a finite
set of values plus the sum of their local degree defects is `d` times the number of values. -/
theorem ncard_preimage_add_finsum_localDegree_sub_one (hp : IsBranchedCover p B e)
    (hd : ∀ y, ∑ x ∈ (hp.finite_fibers y).toFinset, e x = d) {S : Set Y} (hS : S.Finite) :
    ((p ⁻¹' S).ncard : ℤ) + ∑ᶠ x ∈ p ⁻¹' S, ((e x : ℤ) - 1) = (d : ℤ) * S.ncard := by
  have hpre : (p ⁻¹' S).Finite := hS.preimage' fun y _ ↦ hp.finite_fibers y
  have hsum (y : Y) : ∑ᶠ x ∈ p ⁻¹' {y}, (e x : ℤ) = d := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hp.finite_fibers y), ← Nat.cast_sum, hd]
  rw [finsum_mem_sub_distrib _ _ hpre, ← finsum_mem_fiberwise p S _ (hpre.inter_of_left _)]
  simp_rw [hsum, finsum_mem_const, nsmul_eq_mul, mul_one]
  rw [add_comm ((p ⁻¹' S).ncard : ℤ), sub_add_cancel, mul_comm]

end TauCeti.IsBranchedCover
